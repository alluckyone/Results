// Node.js standard library only. Exact local census and physical witness checks.
function audit(){
 const H=[[0,4],[0,13],[0,15],[1,7],[1,10],[1,12],[2,5],[2,6],[2,14],[3,7],[3,8],[3,11],[4,9],[4,14],[5,12],[5,15],[6,9],[6,10],[7,8],[8,11],[9,13],[10,13],[11,12],[14,15]];
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 const bit=i=>1n<<BigInt(i), full=n=>bit(n)-1n;
 const matchings=(es,vs)=>{
  const inc=Object.fromEntries(vs.map(v=>[v,[]]));
  es.forEach(([u,v],i)=>{if(u in inc&&v in inc){inc[u].push([v,i]);inc[v].push([u,i])}});
  function rec(left){if(!left.length)return [0n];const [u,...rest]=left,ans=[];for(const [v,i] of inc[u])if(rest.includes(v))for(const m of rec(rest.filter(w=>w!==v)))ans.push(m|bit(i));return ans}
  return rec(vs);
 };
 const cc=(es,mask)=>{const p=new Map();function root(v){if(!p.has(v))p.set(v,v);while(p.get(v)!==v)v=p.get(v);return v}es.forEach(([u,v],i)=>{if(mask&bit(i))p.set(root(u),root(v))});return new Set([...p.keys()].map(root)).size};
 const range=n=>Array.from({length:n},(_,i)=>i);
 const ms=matchings(H,range(16)), weight=m=>cc(H,full(24)^m), label=m=>[0,1,2].find(i=>Boolean(m&bit(i))), adj=(a,b)=>cc(H,a^b)===1;
 const cls=[[0x168921n,0x1a8321n],[0xa50861n,0xa90261n],[0x861862n,0x8a1262n],[0x162864n,0x1a2264n]], labs=[0,0,1,2];
 const tours=ms.filter(m=>weight(m)===1);
 assert(ms.length===30&&tours.length===8&&cls.flat().every(m=>tours.includes(m)),"census");
 assert(ms.every(m=>[0,1,2].filter(i=>m&bit(i)).length===1),"cap");
 const cross=(a,b)=>cls[a].some(m=>cls[b].some(n=>adj(m,n)));
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(a!==b)assert(cross(a,b)===["0,3","1,2","2,3"].includes([a,b].sort().join(",")),"quotient");
 assert(cls.every(c=>adj(...c)),"within class");
 const low=[0,1,2].map(l=>ms.filter(m=>label(m)===l&&weight(m)<=2));
 assert(low.map(x=>x.length).join()==="12,5,5","low counts");
 for(const xs of low){const seen=new Set([xs[0]]);for(const x of seen)for(const y of xs)if(adj(x,y))seen.add(y);assert(seen.size===xs.length,"low connected")}
 const closed=matchings(H,range(16).filter(v=>![0,4,13,15].includes(v)));
 assert(closed.map(m=>m.toString(16)).sort().join()==="54910,94310","closed census");
 assert(closed.every(m=>cc(H,(full(24)^7n)^m)===2),"closed cost");
 const costs=range(3).map(l=>range(4).map(c=>l===labs[c]?null:Math.min(...low[l].filter(m=>cls[c].some(t=>adj(m,t))).map(m=>weight(m)-1))));
 assert(JSON.stringify(costs)===JSON.stringify([[null,null,0,0],[1,0,null,0],[0,1,0,null]]),"cost table");
 const log={matchings:ms.length,tours:tours.length,closed:closed.map(m=>m.toString(16)),costs,bases:[]};
 const product=xs=>xs.reduce((acc,ys)=>acc.flatMap(a=>ys.map(y=>[...a,y])),[[]]);
 for(const r of [3,4,5]){
  const n=2*r, B=[...range(r).map(i=>[i,i+r]),...range(r).map(i=>[i,(i+1)%r]),...range(r).map(i=>[i+r,(i+1)%r+r])];
  const bms=matchings(B,range(n)).filter(m=>cc(B,full(B.length)^m)<=2);
  const inc=range(n).map(v=>range(B.length).filter(i=>B[i].includes(v)));
  const bl=(m,v)=>inc[v].findIndex(i=>m&bit(i));
  const bw=m=>cc(B,full(B.length)^m);
  const Q=bms.flatMap(m=>bw(m)===1?[{m,c:null}]:product(range(n).map(v=>range(4).filter(c=>labs[c]===bl(m,v)))).map(c=>({m,c})));
  const hp=[4,13,15], E=range(n).flatMap(v=>H.slice(3).map(([a,b])=>[15*v+a-1,15*v+b-1]));
  B.forEach(([u,v],i)=>E.push([15*u+hp[inc[u].indexOf(i)]-1,15*v+hp[inc[v].indexOf(i)]-1]));
  const encode=(m,local)=>(m<<BigInt(21*n))|local.reduce((a,x,v)=>a|((x>>3n)<<BigInt(21*v)),0n);
  const qadj=Q.map(()=>[]), counts={tourTour:0,tourTwoFree:0,tourTwoSlack:0,tourTwoRejected:0,twoTwo:0,twoTwoRejected:0}, examples=[];
  for(let i=0;i<Q.length;i++)for(let j=i+1;j<Q.length;j++){
   let a=Q[i],b=Q[j];if(a.m===b.m||cc(B,a.m^b.m)!==1)continue;
   if(a.c&&!b.c)[a,b]=[b,a];
   let cost=0, ok=true;
   for(let v=0;v<n;v++){
    const l=bl(a.m,v),k=bl(b.m,v);
    if(l===k){if(a.c&&b.c&&a.c[v]!==b.c[v])ok=false}
    else if(a.c&&b.c){if(!cross(a.c[v],b.c[v]))ok=false}
    else if(b.c){cost+=costs[l][b.c[v]]}
   }
   if(!a.c&&!b.c)counts.tourTour++;
   else if(!a.c){if(cost===0)counts.tourTwoFree++;else if(cost===1)counts.tourTwoSlack++;else counts.tourTwoRejected++;ok=ok&&cost<=1}
   else if(ok)counts.twoTwo++;else counts.twoTwoRejected++;
   // Independent witness construction by enumerating local endpoint pairs.
   // For each coordinate select the pair minimizing total internal cycles.
   const left=[],right=[];let feasible=true,spentA=0,spentB=0;
   for(let v=0;v<n;v++){
    const l=bl(a.m,v),k=bl(b.m,v), as=a.c?cls[a.c[v]]:low[l],bs=b.c?cls[b.c[v]]:low[k];
    const pairs=as.flatMap(x=>bs.filter(y=>l===k?x===y:adj(x,y)).map(y=>[x,y]));
    pairs.sort((x,y)=>weight(x[0])+weight(x[1])-weight(y[0])-weight(y[1]));
    if(!pairs.length){feasible=false;break}
    const [x,y]=pairs[0];left.push(x);right.push(y);spentA+=weight(x)-1;spentB+=weight(y)-1;
   }
   // In tour-tour case every coordinate has a tour pair, so the common minimum has zero excess.
   feasible=feasible&&bw(a.m)+spentA<=2&&bw(b.m)+spentB<=2;
   assert(feasible===ok,"quotient edge mismatch");
   if(ok){
    const x=encode(a.m,left),y=encode(b.m,right);
    assert(cc(E,full(E.length)^x)===bw(a.m)+spentA,"physical count A");
    assert(cc(E,full(E.length)^y)===bw(b.m)+spentB,"physical count B");
    assert(cc(E,x^y)===1,"physical difference");
    qadj[i].push(j);qadj[j].push(i);
    if(cost===1&&!examples.length)examples.push({baseA:a.m.toString(16),baseB:b.m.toString(16),classes:b.c,left:left.map(x=>x.toString(16)),right:right.map(x=>x.toString(16))});
   }
  }
  const seen=new Set(), sizes=[];
  for(let i=0;i<Q.length;i++)if(!seen.has(i)){const todo=[i];seen.add(i);for(const j of todo)for(const k of qadj[j])if(!seen.has(k)){seen.add(k);todo.push(k)}sizes.push(todo.length)}
  log.bases.push({r,n,baseMatchings:bms.length,baseTours:bms.filter(m=>bw(m)===1).length,quotient:Q.length,counts,sizes:sizes.sort((a,b)=>a-b),examples});
 }
 return log;
}
console.log(JSON.stringify(audit(), null, 2));
