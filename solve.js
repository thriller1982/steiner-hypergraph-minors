"use strict";
// Input on stdin: {"n":6,"t":2,"edges":[[0,1,2],...],"weights":[...]}
// Omitting weights selects ordinary coloring. Vertices and colors start at 0.
const fs = require("node:fs");
const some = (a,b) => a.some(v=>b.has(v));
const inside = (a,b) => a.every(v=>b.has(v));
const minus = (a,b) => a.filter(v=>!b.has(v));
const join = (a,b) => new Set([...a,...b]);
function components(C,E) {
  const rest=new Set(C), parts=[];
  while(rest.size) {
    const S=new Set([rest.values().next().value]);
    let changed=true;
    while(changed) {
      changed=false;
      for(const e of E) if(some(e,S)&&!inside(e,S)) {
        for(const v of e) S.add(v);
        changed=true;
      }
    }
    parts.push([...S]);
    for(const v of S) rest.delete(v);
  }
  return parts;
}
function connector(C,E,F,G) {
  const hits=(a,T)=>some(a.N,T);
  let T=new Set([C[0]]), last=[C[0]], before=new Set();
  while(![...F,...G].every(a=>hits(a,T))) {
    before=T;
    last=E.find(e=>some(e,T)&&!inside(e,T));
    T=join(T,last);
  }
  const end=new Set(last);
  for(const X of [F,G]) if(X.every(a=>hits(a,end))) return {family:X,last};
  const A=F.find(a=>!hits(a,before)), B=G.find(a=>!hits(a,before));
  const a=A||F.find(x=>!hits(x,end)), b=A?G.find(x=>!hits(x,end)):B;
  const L=new Set(a.N.filter(v=>T.has(v))), R=new Set(b.N.filter(v=>T.has(v)));
  const edges=E.filter(e=>inside(e,T));
  const pred=new Map(), queue=[];
  for(const e of edges) if(some(e,L)) { pred.set(e,null); queue.push(e); }
  let f;
  for(const e of queue) {
    if(some(e,R)) { f=e; break; }
    const s=new Set(e);
    for(const g of edges) if(!pred.has(g)&&some(g,s)) { pred.set(g,e); queue.push(g); }
  }
  const path=[];
  while(f) { path.push(f); f=pred.get(f); }
  path.reverse();
  const W=new Set(path.flat()), classes=[[],[],[]];
  const split=path.length%3===0;
  for(const v of W) {
    let i=L.has(v)?0:1+path.findIndex(e=>e.includes(v));
    if(split&&R.has(v)) i=path.length+1;
    classes[i%3].push(v);
  }
  return {a,b,W,classes};
}
function solve({n,t,edges,weights}) {
  if(!Number.isSafeInteger(n)||n<0||!Number.isSafeInteger(t)||t<1)
    throw Error("Need integers n >= 0 and t >= 1");
  const weighted=weights!==undefined;
  if(weighted&&(!Array.isArray(weights)||weights.length!==n||
     weights.some(w=>!Number.isSafeInteger(w)||w<0)||
     !Number.isSafeInteger(weights.reduce((a,b)=>a+b,0))))
    throw Error("Need n nonnegative safe integers with safe sum");
  const V=Array.from({length:n},(_,i)=>i);
  const H=[];
  for(const e of edges.map(x=>[...new Set(x)]).sort((a,b)=>a.length-b.length)) {
    if(e.length<2||e.some(v=>!Number.isInteger(v)||v<0||v>=n)) throw Error("Invalid edge");
    const s=new Set(e);
    if(!H.some(f=>inside(f,s))) H.push(e);
  }
  t=Math.min(t,Math.max(1,n));
  const count=weighted?t:4*t-2;
  const out=Array(n).fill(-1);
  function put(S,c) { for(const v of S) out[v]=c; }
  const sum=S=>S.reduce((a,v)=>a+weights[v],0);
  // Return a model on failure. Otherwise fill the global assignment on C.
  function visit(C,models) {
    if(!C.length) return;
    const c=new Set(C), E=H.filter(e=>inside(e,c));
    const recede=(W,anchor,X,newAnchor)=>{
      const next=models.map(Y=>Y.map(z=>z===anchor?{...z,set:join(z.set,W)}:z));
      if(newAnchor) next[models.indexOf(X)].push(newAnchor);
      return visit(minus(C,W),next);
    };
    for(const X of models) for(const z of X) {
      const both=join(z.set,c);
      const traces=H.filter(e=>inside(e,both)&&some(e,c)&&some(e,z.set))
                    .map(e=>e.filter(v=>c.has(v)));
      z.N=traces.filter(r=>r.length===1).flat();
      const blocked=new Set(z.N);
      const Y=traces.filter(r=>!some(r,blocked)).sort((a,b)=>a.length-b.length)[0];
      if(Y) {
        const cert=recede(new Set(Y),z);
        if(cert) return cert;
        if(weighted) {
          const x=Y.reduce((u,v)=>weights[u]<=weights[v]?u:v);
          put(Y.filter(v=>v!==x),z.id);
        } else { put(Y,z.id); out[Y[0]]=z.id+1; }
        return;
      }
    }
    const parts=components(C,E);
    if(parts.length>1) {
      for(const D of parts) {
        const cert=visit(D,models);
        if(cert) return cert;
      }
      return;
    }
    models=models.map(X=>X.filter(z=>z.N.length));
    for(const X of models) if(X.length===t) return [...X.map(z=>[...z.set]),C];
    const [F,G=F]=models;
    const step=connector(C,E,F,G);
    if(step.last) {
      const {family,last}=step, W=new Set(last);
      const used=new Set(models.flat().map(z=>z.id));
      let id=0;
      while(used.has(id)) id+=weighted?1:2;
      if(id>=count) throw Error("Palette exhausted");
      const cert=recede(W,null,family,{id,set:W});
      if(cert) return cert;
      if(weighted) {
        if(last.length===1) put(last,id);
        else {
          const x=last.reduce((u,v)=>weights[u]<=weights[v]?u:v);
          put(last.filter(v=>v!==x),id);
        }
      } else {
        put(last,id);
        if(last.length>1) out[last[0]]=id+1;
      }
      return;
    }
    const {a,b,W,classes}=step;
    if(weighted) {
      const I=classes.reduce((u,v)=>sum(u)>=sum(v)?u:v), z=I===classes[0]?b:a;
      const cert=recede(W,z);
      if(cert) return cert;
      put(I,z.id);
    } else {
      const cert=visit(minus(C,W),models.map(X=>X.map(z=>
        z===a||z===b?{...z,set:join(z.set,W)}:z)));
      if(cert) return cert;
      put(classes[0],b.id); put(classes[1],a.id); put(classes[2],a.id+1);
    }
  }
  const minor=visit(V,weighted?[[]]:[[],[]]);
  if(minor) return {minor};
  if(!weighted) return {colors:out};
  const slots=Array.from({length:t},()=>[]);
  for(const v of V) if(out[v]>=0) slots[out[v]].push(v);
  const independent=slots.reduce((a,b)=>sum(a)>=sum(b)?a:b);
  return {independent,weight:sum(independent),slots};
}
module.exports=solve;
if(require.main===module) console.log(JSON.stringify(solve(JSON.parse(fs.readFileSync(0,"utf8")))));
