"use strict";
// node verify.js — no dependencies. All subsets are bit masks.
const assert = require("node:assert/strict");
const bits = n => { const a=[]; for (;n;n &= n-1) a.push(n & -n); return a; };
const subset = (a,b) => !(a & ~b);
const stats = {clutters:0, connected:0, pairs:0, chains:{}, residuals:0, sampled:0, growth:0};

// For disjoint terminal sets, enumerate all shortest chains by BFS from R.
// In random tests it suffices to check a single shortest chain per instance.
function paths(E,L,R,all) {
  const d=E.map(e => e&R ? 1 : Infinity);
  for(let i=1;d.includes(i);i++)
    for(let j=0;j<E.length;j++) if(d[j]===i)
      for(let h=0;h<E.length;h++) if((E[j]&E[h]) && d[h]>i+1) d[h]=i+1;
  const k=Math.min(...E.map((e,j)=>e&L?d[j]:Infinity));
  if(!Number.isFinite(k)) return;
  stats.pairs++;
  const P=[];
  function visit(prev,s) {
    if(!s) { check(P,E,L,R); return; }
    for(let j=0;j<E.length;j++) if((prev&E[j]) && d[j]===s) {
      P.push(E[j]); visit(E[j],s-1); P.pop();
      if(!all) return;
    }
  }
  visit(L,k);
}
function check(P,E,L,R) {
  const k=P.length;
  stats.chains[k]=(stats.chains[k]||0)+1;
  const layers=[L&P[0]];
  let W=layers[0];
  for(const e of P) { layers.push(e&~W); W|=e; }
  if(k%3===0) {
    layers[k]&=~R;
    layers.push(R&W);
  }
  const colors=[0,0,0];
  layers.forEach((v,i)=>{ colors[i%3]|=v; });
  assert.equal(colors[0]|colors[1]|colors[2],W);
  assert.equal(colors[0]&R,0);
  assert.equal((colors[1]|colors[2])&L,0);
  for(const e of E) if(subset(e,W)) {
    assert(!colors.some(c=>subset(e,c)));
    const indices=layers.map((m,i)=>m&e?i:-1).filter(i=>i>=0);
    assert(indices.at(-1)-indices[0]<=2);
  }
}
function connected(E,V) {
  let S=V&-V, old;
  do { old=S; for(const e of E) if(e&S) S|=e; } while(old!==S);
  return S===V;
}
function residual(E,A,C) {
  const traces=E.filter(e=>(e&A)&&(e&C)&&subset(e,A|C)).map(e=>e&C);
  for(const Y of traces) if((Y&(Y-1)) && !traces.some(Z=>Z!==Y&&subset(Z,Y))) {
    stats.residuals++;
    const x=Y&-Y;
    for(const f of E) assert(!subset(f,Y));
    for(const Z of traces) assert(!subset(Z,x) && !subset(Z,Y^x));
  }
}
function exhaustive(n) {
  const V=(1<<n)-1;
  const edges=Array.from({length:V},(_,i)=>i+1).filter(e=>e&(e-1));
  function visit(E,options) {
    stats.clutters++;
    for(let A=1;A<V;A++) residual(E,A,V^A);
    if(connected(E,V)) {
      stats.connected++;
      for(let L=1;L<V;L++) for(let R=V^L;R;R=(R-1)&(V^L)) paths(E,L,R,true);
    }
    for(let i=0;i<options.length;i++) {
      const e=options[i];
      visit(E.concat(e),options.slice(i+1).filter(f=>!subset(e,f)&&!subset(f,e)));
    }
  }
  visit([],edges);
}
let state=0x5eed1234;
function rand(max) {
  state^=state<<13; state^=state>>>17; state^=state<<5;
  return (state>>>0)%max;
}
function growth(E,V,F,G) {
  // Start at one vertex. If the last edge introduces a missing label and
  // is not universal for the other family, a disjoint pair must exist.
  let S=1;
  while(S!==V) {
    const e=E.find(f=>(f&S)&&(f&~S));
    assert(e);
    const T=S|e;
    if(F.every(a=>a&T)&&G.every(b=>b&T)) {
      for(const [X,Y] of [[F,G],[G,F]]) {
        const x=X.find(a=>!(a&S)), y=Y.find(b=>!(b&e));
        if(x&&y) { assert.equal(x&y&T,0); paths(E.filter(f=>subset(f,T)),x&T,y&T,false); }
      }
      stats.growth++;
      return;
    }
    S=T;
  }
}
for(let n=1;n<=5;n++) exhaustive(n);
console.log("Exhaustive through 5 vertices",JSON.stringify(stats));
for(let i=0;i<12000;i++) {
  const n=6+rand(11), V=(1<<n)-1;
  const E=[];
  for(let j=0;j<2*n;j++) {
    let e=0;
    const r=2+rand(4);
    while(bits(e).length<r) e|=1<<rand(n);
    if(!E.some(f=>subset(e,f)||subset(f,e))) E.push(e);
  }
  if(!connected(E,V)) continue;
  stats.sampled++;
  let L=0,R=0;
  for(const v of bits(V)) { const r=rand(5); if(!r)L|=v; if(r===1)R|=v; }
  paths(E,L||1,(R||V)&~(L||1),false);
  const family=()=>Array.from({length:2+rand(5)},()=>1+rand(V));
  growth(E,V,family(),family());
}
for(let k=2;k<=15;k++) {
  const E=Array.from({length:k},(_,i)=>3<<i);
  paths(E,1,1<<k,true);
}
console.log("Including seeded trials and long paths",JSON.stringify(stats));
