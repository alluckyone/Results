function independent(){
 const n=32, e=[], ix=new Map(), vertices=[];
 // Assign physical vertex IDs after removing four root A ports and one A port in each leaf.
 for(let i=0;i<5;i++)for(let v=0;v<8;v++)if(i===0?v>=4:v!==0){ix.set(i*8+v,vertices.length);vertices.push(i*8+v)}
 const add=(a,b)=>e.push([ix.get(a),ix.get(b)]);
 for(let i=1;i<5;i++)for(let a=1;a<4;a++)for(let b=0;b<4;b++)if(a!==b)add(8*i+a,8*i+4+b);
 for(let i=0;i<4;i++){const a=[0,1,2,3].filter(x=>x!==i);for(let j=0;j<3;j++)add(4+a[j],8*(i+1)+5+j)}
 const assert=(x,s)=>{if(!x)throw Error(s)};
 assert(vertices.length===n&&e.length===48,"order");
 const adj=Array.from({length:n},()=>[]);e.forEach(([a,b],i)=>{adj[a].push([b,i]);adj[b].push([a,i])});
 const all=(1n<<BigInt(e.length))-1n, bit=i=>1n<<BigInt(i);
 function comps(F){const g=Array.from({length:n},()=>[]);for(let i=0;i<e.length;i++)if(F&bit(i)){const [a,b]=e[i];g[a].push(b);g[b].push(a)}let c=0,seen=new Set();for(let i=0;i<n;i++)if(g[i].length&&!seen.has(i)){c++;let q=[i];seen.add(i);for(let j=0;j<q.length;j++)for(const v of g[q[j]])if(!seen.has(v)){seen.add(v);q.push(v)}}return c}
 let factors=0,H=[];function match(used,M){let i=0;while(i<n&&(used&bit(i)))i++;if(i===n){factors++;const F=all^M;if(comps(F)===1)H.push(F);return}for(const [j,k] of adj[i])if(!(used&bit(j)))match(used|bit(i)|bit(j),M|bit(k))}
 match(0n,0n);assert(H.length===96,"Hamiltonian census");
 function pop(x){let k=0;while(x){x&=x-1n;k++}return k}
 let es=[],hist={};for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++){const D=H[i]^H[j];if(comps(D)===1){const len=pop(D);es.push([i,j,len]);hist[len]=(hist[len]||0)+1}}
 function cc(L){let a=H.map((_,i)=>i);const f=x=>{while(a[x]!==x)x=a[x];return x};for(const [i,j,l] of es)if(l<=L)a[f(i)]=f(j);return new Set(a.map(f)).size}
 assert(cc(5)===96&&cc(6)===6&&cc(17)===6&&cc(18)===1,"threshold");
 return {physicalVertices:n,physicalEdges:e.length,perfectMatchings:factors,hamiltonianCycles:H.length,exchangeLengthHistogram:hist,components:[5,6,10,14,17,18].map(cap=>({cap,count:cc(cap)}))}
}
console.log(JSON.stringify(independent(),null,2));
