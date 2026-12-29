// Node.js; run: node verify.js
const assert=(b,msg)=>{if(!b)throw Error(msg||"assertion")};
const range=n=>Array.from({length:n},(_,i)=>i);
const edge=(a,b,n)=>Math.min(a,b)*n+Math.max(a,b);
const ends=(e,n)=>[Math.floor(e/n),e%n];
const xor=(a,b)=>[...a.filter(x=>!b.includes(x)),...b.filter(x=>!a.includes(x))];
function parts(n,E,all=false){
 const a=range(n).map(()=>[]); for(const e of E){const [u,v]=ends(e,n);a[u].push(v);a[v].push(u)}
 const seen=new Set(),out=[];
 for(const u of range(n)){if(seen.has(u)||(!all&&!a[u].length))continue;
 const q=[u];seen.add(u);for(let j=0;j<q.length;j++)for(const v of a[q[j]])if(!seen.has(v)){seen.add(v);q.push(v)}
 out.push(q)}
 return out;
}
function factors(n,E){
 const a=range(n).map(()=>[]);for(const e of E){const [u,v]=ends(e,n);a[u].push([v,e]);a[v].push([u,e])}
 const used=Array(n).fill(false),M=[],out=[];
 function rec(){const u=used.indexOf(false);if(u<0){out.push(E.filter(e=>!M.includes(e)));return}
 used[u]=true;for(const [v,e] of a[u])if(!used[v]){used[v]=true;M.push(e);rec();M.pop();used[v]=false}used[u]=false}
 rec();return out;
}
function chordPages(C,n){
 const p=Array(C.length).fill(-1),a=C.map(e=>ends(e,n));
 const adj=a.map(([u,v],i)=>a.map(([x,y],j)=>((u<x&&x<v)!==(u<y&&y<v))?j:-1).filter(j=>j>=0&&j!==i));
 for(let i=0;i<p.length;i++)if(p[i]<0){p[i]=0;const q=[i];for(let j=0;j<q.length;j++)for(const v of adj[q[j]]){if(p[v]<0){p[v]=1-p[q[j]];q.push(v)}else if(p[v]===p[q[j]])return null}}
 return p;
}
function faces(n,C,p){
 const rot=range(n).map(v=>[(v+n-1)%n,(v+1)%n]);
 C.forEach((e,i)=>{const [u,v]=ends(e,n);rot[u].splice(p[i]?1:2,0,v);rot[v].splice(p[i]?1:2,0,u)});
 const seen=new Set(),out=[];
 for(const u of range(n))for(const v of rot[u]){if(seen.has(u*n+v))continue;let x=u,y=v;const f=[];
 do{assert(!seen.has(x*n+y));seen.add(x*n+y);f.push(edge(x,y,n));const a=rot[y],z=a[(a.indexOf(x)+2)%3];x=y;y=z}while(x!==u||y!==v);
 out.push(f)}
 assert(out.length===n/2+2,"Euler");return out;
}
function audit(n){
 const H=range(n).map(i=>edge(i,(i+1)%n,n)),used=new Set(),C=[];
 const s={n,chordMatchings:0,planarPresentations:0,factors:0,factorPairs:0,singleExchanges:0,hamiltonianExchanges:{},facialExchanges:0,facialHamiltonianExchanges:0};
 function check(){s.chordMatchings++;const p=chordPages(C,n);if(!p)return;s.planarPresentations++;
 const E=H.concat(C),F=factors(n,E),P=F.map(f=>parts(n,f,true)),fs=faces(n,C,p);
 s.factors+=F.length;
 for(let i=0;i<F.length;i++)for(let j=i+1;j<F.length;j++){
 const D=xor(F[i],F[j]),d=parts(n,D).length,a=P[i].length,b=P[j].length;
 assert((a+b+D.length/2+d)%2===0,"factor parity");s.factorPairs++;
 if(d!==1)continue;s.singleExchanges++;
 if(a===1&&b===1){assert(D.length%4===2);s.hamiltonianExchanges[D.length]=(s.hamiltonianExchanges[D.length]||0)+1}
 if(fs.some(f=>f.length===D.length&&f.every(e=>D.includes(e)))){
 const V=new Set(D.flatMap(e=>ends(e,n))),t=P[i].filter(q=>q.every(v=>!V.has(v))).length;
 assert(a+b===2*t+D.length/2+1,"facial identity");s.facialExchanges++;
 if(a===1||b===1){assert(Math.max(a,b)===D.length/2);s.facialHamiltonianExchanges++}
 }
 }}
 function rec(i){if(i===n/2){check();return}const u=2*i;for(let v=1;v<n;v+=2){const e=edge(u,v,n);if(used.has(v)||H.includes(e))continue;used.add(v);C.push(e);rec(i+1);C.pop();used.delete(v)}}
 rec(0);return s;
}
function prism(m){
 const n=2*m,E=[],H=[],Z=[];
 for(let i=0;i<m;i++){const j=(i+1)%m,t=edge(i,j,n),b=edge(i+m,j+m,n),r=edge(i,i+m,n);
 E.push(t,b,r);if(i!==0)H.push(t,b);if(i===0||i===1)H.push(r);Z.push(i%2?b:t,r)}
 for(const F of [H,Z]){const deg=Array(n).fill(0);for(const e of F){const [u,v]=ends(e,n);deg[u]++;deg[v]++}
 assert(deg.every(x=>x===2)&&parts(n,F,true).length===1)}
 const D=xor(H,Z);assert(D.length===2*m-2&&parts(n,D).length===1);
 return {rim:m,vertices:n,exchange:D.length,...(m===4?{edges:E.map(e=>ends(e,n)),start:H.map(e=>ends(e,n)),target:Z.map(e=>ends(e,n)),difference:D.map(e=>ends(e,n))}:{})};
}
// Noncrossing perfect matchings independently audit the abstract facial lemma.
function nc(lo,hi){if(lo===hi)return [[]];const out=[];for(let j=lo+1;j<hi;j+=2)for(const a of nc(lo+1,j))for(const b of nc(j+1,hi))out.push([[lo,j],...a,...b]);return out}
function ncAudit(k){const n=2*k,R=range(k).map(i=>edge(2*i,2*i+1,n)),Q=range(k).map(i=>edge(2*i+1,(2*i+2)%n,n));let count=0;
 for(const p of nc(0,n)){const P=p.map(([a,b])=>edge(a,b,n));assert(parts(n,R.concat(P),true).length+parts(n,Q.concat(P),true).length===k+1);count++}
 return {k,count}}
function run(){return {presentations:[6,8,10,12,14,16].map(audit),prisms:range(63).map(i=>prism(4+2*i)),noncrossing:range(9).map(i=>ncAudit(i+1))}}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
