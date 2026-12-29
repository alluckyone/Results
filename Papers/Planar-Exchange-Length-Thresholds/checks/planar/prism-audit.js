// Node.js; independent exhaustive census of Hamiltonian factors in even prisms.
const assert=(b,m)=>{if(!b)throw Error(m||"assertion")};
const range=n=>Array.from({length:n},(_,i)=>i);
const edge=(a,b,n)=>Math.min(a,b)*n+Math.max(a,b);
const ends=(e,n)=>[Math.floor(e/n),e%n];
const xor=(a,b)=>[...a.filter(e=>!b.includes(e)),...b.filter(e=>!a.includes(e))];
function connected(n,E,all=false){
 const a=range(n).map(()=>[]);for(const e of E){const [u,v]=ends(e,n);a[u].push(v);a[v].push(u)}
 const v=a.findIndex(x=>x.length);if(v<0)return false;const q=[v],s=new Set(q);
 for(let j=0;j<q.length;j++)for(const w of a[q[j]])if(!s.has(w)){s.add(w);q.push(w)}
 return q.length===(all?n:a.filter(x=>x.length).length);
}
function audit(m){
 const n=2*m,E=[],rim0=[],rim1=[],rungs=[];
 for(let i=0;i<m;i++){const j=(i+1)%m;rim0.push(edge(i,j,n));rim1.push(edge(i+m,j+m,n));rungs.push(edge(i,i+m,n))}
 E.push(...rim0,...rim1,...rungs);const adjacency=range(n).map(()=>[]);
 E.forEach(e=>{const [u,v]=ends(e,n);adjacency[u].push([v,e]);adjacency[v].push([u,e])});
 const used=Array(n).fill(false),M=[],actual=[];let factors=0;
 function rec(){const u=used.indexOf(false);if(u<0){factors++;const F=E.filter(e=>!M.includes(e));if(connected(n,F,true))actual.push(F);return}
 used[u]=true;for(const [v,e] of adjacency[u])if(!used[v]){used[v]=true;M.push(e);rec();M.pop();used[v]=false}used[u]=false}
 rec();
 const expected=range(m).map(i=>[...rim0.filter((_,j)=>i!==j),...rim1.filter((_,j)=>i!==j),rungs[i],rungs[(i+1)%m]]);
 for(let p=0;p<2;p++)expected.push([...rim0.filter((_,j)=>j%2===p),...rim1.filter((_,j)=>j%2!==p),...rungs]);
 assert(actual.length===m+2&&expected.every(F=>actual.some(A=>xor(F,A).length===0)),"census");
 let edges=0,shortEdges=0,longEdges=0;
 for(let i=0;i<m+2;i++)for(let j=i+1;j<m+2;j++){
 const D=xor(expected[i],expected[j]),c=connected(n,D),cycle=i<m&&j<m&&(j-i===1||j-i===m-1),cross=i<m&&j>=m;
 assert(c===(cycle||cross),"adjacency");
 if(c){edges++;assert(D.length===(cycle?6:2*m-2),"length");if(cycle)shortEdges++;else longEdges++}
 }
 assert(edges===3*m&&shortEdges===m&&longEdges===2*m);
 return {rim:m,vertices:n,factors,hamiltonianFactors:actual.length,exchangeEdges:edges,rimExchanges:shortEdges,crossExchanges:longEdges,connectivityThreshold:2*m-2}
}
function run(){return range(8).map(i=>audit(4+2*i))}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
