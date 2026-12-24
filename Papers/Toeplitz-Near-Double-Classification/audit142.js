const db=new Map(), kc=new Map();
const rng=n=>Array.from({length:n},(_,i)=>i);
function masks(h,k,w){
 const key=[h,k,w]+''; if(db.has(key))return db.get(key);
 const E=rng(h).flatMap(i=>rng(k).filter(j=>j==i||j==i+(w?1:-1)).map(j=>[i,j]));
 const arr=[];
 for(let m=0;m<2**E.length;m++){
  const D=Array(h).fill(0),F=Array(k).fill(0),es=[];
  E.forEach(([i,j],r)=>{if(m>>r&1){D[i]++;F[j]++;es.push([i,j]);}});
  arr.push([D,F,es]);
 }
 db.set(key,arr);return arr;
}
function merge(p,i,j){const vi=p[i],vj=p[j];if(vi!=vj)for(let z=0;z<p.length;z++)if(p[z]==vj)p[z]=vi;}
function canon(p){const m=new Map;return p.map(x=>{if(!m.has(x))m.set(x,m.size);return m.get(x);});}
function init(a,h){
 const out=new Set;
 for(const [D,F,E] of masks(a,h,0)){
  const p=rng(a+h);for(const [i,j] of E)merge(p,i,a+j);
  out.add('0'+D.join('')+F.join('')+canon(p).join(''));
 }
 return out;
}
function step(S,a,k,w){
 const out=new Set;
 for(const s of S){
  const n=(s.length-1)/2,h=n-a;
  const key=[s,a,k,w]+'';
  if(!kc.has(key)){
   let o=[];
   const d=s.slice(1,1+n).split('').map(Number);
   const p=s.slice(1+n).split('').map(Number);
   for(const [D,F,E] of masks(h,k,w)){
    if(!D.every((v,i)=>v+d[a+i]==2))continue;
    const x=p.concat(rng(k).map(j=>n+j));
    for(const [i,j] of E)merge(x,a+i,n+j);
    const y=x.slice(0,a).concat(x.slice(n));
    const retired=new Set(x.slice(a,n).filter(l=>!y.includes(l))).size;
    o.push(Math.min(2,+s[0]+retired)+d.slice(0,a).join('')+F.join('')+canon(y).join(''));
   }
   kc.set(key,o);
  }
  for(const x of kc.get(key))out.add(x);
 }
 return out;
}
function verdict(S,a,w){
 let v='-';
 for(const s of S){
  const n=(s.length-1)/2,h=n-a;
  const d=s.slice(1,1+n).split('').map(Number);
  const p=s.slice(1+n).split('').map(Number);
  for(const [D,F,E] of masks(h,a,w)){
   if(!(D.every((v,i)=>v+d[a+i]==2)&&F.every((v,i)=>v+d[i]==2)))continue;
   const x=[...p];for(const [i,j] of E)merge(x,a+i,j);
   if(+s[0]+new Set(x).size==1)return 'H';
   v='g';
  }
 }
 return v;
}
function orbit(S,act){
 const seen=new Map,arr=[];
 for(let i=0;;i++){
  const key=[i<6?i:6+i%2,...[...S].sort()].join(',');
  if(seen.has(key))return {arr,mu:seen.get(key),p:i-seen.get(key)};
  seen.set(key,i);arr.push(S);
  S=act(S);
 }
}
function table(q,j,t,u){
 if(q==1)return j==0&&t==0?'H':'-';
 if(q==2&&j==0)return t==0||t==2||u==0?'H':t%2?'-':'g';
 if(q==2&&j==1)return t%2||u==1?'H':u%2?'g':'-';
 if(q==3&&j==1)return t%2||u%2?'H':'-';
 return t%2==0||u%2==0?'H':'-';
}
function stat(){
 const lines=[];let rep=0;
 for(let q=1;q<=3;q++)for(let j=0;j<=2;j++){
  const a0=q+(j>=1), TL=rng(3).map(i=>q+(i<=j)), TH=rng(3).map(i=>q+(i<j));
  const act=H=> S=>H.reduce((T,h,i)=>step(T,a0,h,i==0),S);
  const X=orbit(init(a0,q+(j==2)),act(TL));
  let maxmu=0,counts={},md=0;
  X.arr.forEach((S,t)=>{const Y=orbit(S,act(TH));maxmu=Math.max(Y.mu,maxmu);
   Y.arr.forEach((T,u)=>{
    if(t+u<3||(j==2&&u==0))return;
    md=Math.max(md,T.size);
    const v=verdict(T,a0,true);
    if(v!=table(q,j,t,u))throw Error([q,j,t,u,v,table(q,j,t,u)]);
    counts[v]=(counts[v]??0)+1;rep++;
   });
  });
  lines.push({q,j,t:[X.mu,X.p],maxmu,maxStates:md,counts});
 }
 return {lines,rep};
}
console.log(JSON.stringify(stat(),null,2));
function predicted(a,n){let b=2*a-1,L=3*a-1,c=n-3*b;if(n===L)return 'H';if(a%2) {if(c%2===1&&c>=5&&c<=a-2)return 'g';return n%2===0&&n>3*b?'H':'-';}if(c>=5&&c<=2*a-3&&c%2===1)return 'g';if(n>=4*b||c===1||c===3||c>=a&&c<b&&c%2===0)return 'H';return '-';}
function checks(){let counts={},formula=0;for(let a=4;a<=500;a++){let b=2*a-1,L=a+b;for(let n=L;n<6*b;n++){let q=Math.floor(n/L),s=n%L,j=Math.floor(s/a),t=s%a,u=a-1-t;const expected=predicted(a,n);if(table(q,j,t,u)!==expected)throw Error('arith '+[a,n]);formula++;if(a>14)continue;let rs=Array.from({length:L},(_,i)=>(a-1+i*a)%L),hs=rs.map(v=>q+(v<s)),S=init(hs[0],hs[1]);for(let i=1;i<L-1;i++)S=step(S,hs[0],hs[i+1],rs[i]+a>=L);let v=verdict(S,hs[0],rs[L-1]+a>=L);if(v!==expected)throw Error([a,n,v,expected]);counts[v]=(counts[v]??0)+1;}}
return {counts,formula};}
console.log(checks());

