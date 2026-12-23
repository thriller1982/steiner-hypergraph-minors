"use strict";
const solve=require("./solve");
const assert=require("node:assert/strict");
const stats={ordinary:0,weighted:0,minor:0};
const mask=a=>a.reduce((s,v)=>s|(1<<v),0);
function audit(n,t,E,weights) {
  const edges=E.map(e=>Array.from({length:n},(_,i)=>i).filter(v=>e&(1<<v)));
  const result=solve({n,t,edges,weights});
  const valid=X=>X.every(v=>Number.isInteger(v)&&v>=0&&v<n)&&new Set(X).size===X.length;
  const independent=X=>valid(X)&&E.every(e=>e&~mask(X));
  if(result.minor) {
    stats.minor++;
    const sets=result.minor;
    assert.equal(sets.length,t+1);
    assert(valid(sets.flat()));
    for(const A of sets) {
      assert(A.length);
      const S=mask(A);
      // Verify connectivity by cut enumeration on small sets and closure otherwise.
      const sub=E.filter(e=>!(e&~S));
      if(A.length<=10) {
        for(let D=(S-1)&S;D;D=(D-1)&S) assert(sub.some(e=>(e&D)&&(e&~D)));
      } else {
        let R=S&-S;
        for(let i=0;i<A.length;i++) for(const e of sub) if(e&R) R|=e;
        assert.equal(R,S);
      }
      for(const B of sets) if(B!==A) {
        const T=mask(B);
        assert(E.some(e=>!(e&~(S|T))&&(e&S)&&(e&T)));
      }
    }
  } else if(weights) {
    stats.weighted++;
    const w=X=>X.reduce((s,v)=>s+BigInt(weights[v]),0n);
    const total=weights.reduce((s,x)=>s+BigInt(x),0n);
    assert(result.slots.length<=t&&result.slots.every(independent));
    assert(w(result.slots.flat())*3n>=total);
    assert(independent(result.independent));
    assert.equal(w(result.independent),BigInt(result.weight));
    assert(3n*BigInt(t)*BigInt(result.weight)>=total);
  } else {
    stats.ordinary++;
    const a=result.colors;
    assert.equal(a.length,n);
    assert(a.every(c=>Number.isInteger(c)&&c>=0&&c<4*t-2));
    for(const e of edges) assert(new Set(e.map(v=>a[v])).size>1);
  }
}
function enumerate(n) {
  const V=(1<<n)-1;
  const opts=Array.from({length:V},(_,i)=>i+1).filter(x=>x&(x-1));
  function generate(E,rest) {
    for(let t=1;t<=n;t++) {
      audit(n,t,E);
      audit(n,t,E,Array(n).fill(1));
      audit(n,t,E,Array.from({length:n},(_,i)=>i*i));
    }
    rest.forEach((e,i)=>generate(E.concat(e),rest.slice(i+1).filter(f=>(e&f)!==f&&(e&f)!==e)));
  }
  generate([],opts);
}
for(let n=1;n<=5;n++) enumerate(n);
console.log("Through n=5",JSON.stringify(stats));
let seed=1234567;
function rand(n) { seed=(Math.imul(seed,1664525)+1013904223)>>>0; return (seed>>>6)%n; }
for(let i=0;i<5000;i++) {
  const n=6+rand(15), t=1+rand(7), E=[];
  const m=1+rand(6*n);
  for(let j=0;j<m;j++) {
    let S=0;
    const k=2+rand(5);
    while(S.toString(2).split("1").length<=k) S|=1<<rand(n);
    E.push(S);
  }
  audit(n,t,E);
  audit(n,t,E,Array.from({length:n},()=>rand(100)));
}
console.log("Including 5000 seeded inputs",JSON.stringify(stats));
