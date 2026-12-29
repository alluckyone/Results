function audit(){
 const A=[0,1,2,3], perms=(a)=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
 const P=perms(A).filter(p=>p.every((v,i)=>v!==i)&&p[p[0]]!==0);
 const agree=(p,q)=>p.filter((v,i)=>v===q[i]).length, adj=(p,q)=>agree(p,q)===1;
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 const choices=(port)=>A.filter(i=>i!==port);
 const rank=(p,port)=>choices(port).indexOf(p[port]);
 const ed=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
 const decode=e=>e.split(",").map(Number);
 function stats(E,vertices=null){const par=new Map(), deg=new Map(); const find=x=>{if(!par.has(x))par.set(x,x);let y=x;while(par.get(y)!==y)y=par.get(y);while(x!==y){const z=par.get(x);par.set(x,y);x=z}return y};if(vertices)for(const x of vertices)find(x);for(const e of E){const [a,b]=decode(e);deg.set(a,(deg.get(a)||0)+1);deg.set(b,(deg.get(b)||0)+1);par.set(find(a),find(b))}return {c:new Set([...par.keys()].map(find)).size,deg}}
 const xor=(F,G)=>new Set([...F].filter(e=>!G.has(e)).concat([...G].filter(e=>!F.has(e))));
 function tree(h){let nodes=[{depth:0,children:[],parent:-1,port:-1}], links=[];
 for(let u=0;u<nodes.length;u++){const v=nodes[u];if(v.depth===h)continue;for(let j=0;j<(u===0?4:3);j++){const w=nodes.length,port=u===0?j:j+1;nodes.push({depth:v.depth+1,children:[],parent:u,port});v.children.push(w);links.push([u,port,w,0])}}
 const m=nodes.length, removed=nodes.map((v,i)=>new Set([...(i?[0]:[]),...v.children.map(w=>nodes[w].port)]));
 const vertices=[];for(let i=0;i<m;i++)for(let a=0;a<8;a++)if(!removed[i].has(a))vertices.push(8*i+a);
 const E=new Set(), internal=[];for(let i=0;i<m;i++)for(const a of A)if(!removed[i].has(a))for(const b of choices(a)){const e=ed(8*i+a,8*i+4+b);E.add(e);internal.push([i,a,b,e])}
 const wires=links.map(([u,a,v,b])=>choices(a).map((j,k)=>{const e=ed(8*u+4+j,8*v+4+choices(b)[k]);E.add(e);return e}));
 assert(E.size===3*vertices.length/2,"edge count");assert([...stats(E,vertices).deg.values()].every(d=>d===3),"cubic");
 function physical(S){const F=new Set();for(const [i,a,b,e] of internal)if(S[i][a]!==b)F.add(e);links.forEach(([u,a,v,b],j)=>{const k=rank(S[u],a);assert(k===rank(S[v],b),"incompatible");wires[j].forEach((e,l)=>{if(l!==k)F.add(e)})});return F}
 function valid(F){const t=stats(F,vertices);return t.c===1&&vertices.every(v=>t.deg.get(v)===2)}
 function extend(S,u,q){const T=S.slice();function rec(v,newp){assert(adj(S[v],newp),"local adjacency");T[v]=newp;for(const w of nodes[v].children){const a=nodes[w].port,k=rank(newp,a);if(k===rank(S[v],a))continue;const next=P.find(p=>adj(S[w],p)&&rank(p,0)===k);assert(next,"extension");rec(w,next)}}rec(u,q);return T}
 function states(){let S=[];const all=[];function rec(i){if(i===m){all.push(S.slice());return}for(const p of P){const v=nodes[i];if(i&&rank(p,0)!==rank(S[v.parent],v.port))continue;S[i]=p;rec(i+1)}}rec(0);return all}
 function sample(seed){let S=[];for(let i=0;i<m;i++){const v=nodes[i],opts=i?P.filter(p=>rank(p,0)===rank(S[v.parent],v.port)):P;S.push(opts[(seed+i*17+i*i*7)%opts.length])}return S}
 return {nodes,links,vertices,E,physical,valid,extend,states,sample}}
 let localPairs=0,localPortChecks=0;
 const cubeE=new Set(A.flatMap(a=>choices(a).map(b=>ed(a,4+b))));
 for(const p of perms(A).filter(p=>p.every((b,a)=>b!==a))){
 const F=new Set([...cubeE].filter(e=>{const [a,b]=decode(e);return p[a]!==b-4}));
 assert((stats(F,A.concat(A.map(x=>x+4))).c===1)===P.some(q=>agree(p,q)===4),"cube census")}
 for(const p of P){for(const q of P){if(p===q)continue;const D=new Set();for(const a of A)if(p[a]!==q[a]){D.add(ed(a,4+p[a]));D.add(ed(a,4+q[a]))}
 assert((stats(D).c===1)===adj(p,q),"local pair");if(adj(p,q))assert(D.size===6,"local length");localPairs++}
 for(const i of A){for(let k=0;k<3;k++){assert(P.filter(q=>rank(q,i)===k).length===2,"fiber");assert(P.some(q=>adj(p,q)&&rank(q,i)===k),"label extension");localPortChecks++}}}
 const t=tree(1), S=t.states(), Fs=S.map(t.physical);assert(S.length===96&&Fs.every(t.valid),"star states");assert(new Set(Fs.map(f=>[...f].sort().join(";"))).size===96,"injective");
 let pairChecks=0,rootMoves=0,rootLengths=new Set(), adjacency=Array.from({length:S.length},()=>[]);
 for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){const D=xor(Fs[i],Fs[j]), st=stats(D);assert([...st.deg.values()].every(d=>d===2),"difference degrees");const changed=S[i].map((p,k)=>p!==S[j][k]?k:-1).filter(k=>k>=0);let good=changed.every(k=>adj(S[i][k],S[j][k]));
 const cross=t.links.filter(([u,a,v,b])=>rank(S[i][u],a)!==rank(S[j][u],a));good=good&&cross.length===changed.length-1;
 assert(good===(st.c===1),"projection criterion");if(good){assert(D.size===4*changed.length+2,"length formula");adjacency[i].push([j,D.size]);adjacency[j].push([i,D.size]);if(changed.includes(0)){rootMoves++;rootLengths.add(D.size)}}pairChecks++}
 function cc(cap){let seen=new Set(),n=0;for(let i=0;i<S.length;i++)if(!seen.has(i)){n++;let q=[i];seen.add(i);for(let k=0;k<q.length;k++)for(const [v,l] of adjacency[q[k]])if(l<=cap&&!seen.has(v)){seen.add(v);q.push(v)}}return n}
 assert(cc(17)===6&&cc(18)===1,"star threshold");
 let rows=[],routeMoves=0,physicalChecks=0;
 for(let h=0;h<=6;h++){const t=tree(h), m=t.nodes.length, bound=12*2**h-6;assert(m===2*3**h-1&&t.vertices.length===12*3**h-4,"size formula");let S=t.sample(0),T=t.sample(1), F=t.physical(S);assert(t.valid(F),"start");physicalChecks++;
 // root target, then every other vertex. At each stage use only downward extensions.
 for(let u=0;u<m;u++){if(S[u]===T[u])continue;let targets=[T[u]];if(!adj(S[u],T[u])){assert(u===0,"nonroot fiber");targets.unshift(P.find(q=>adj(S[u],q)&&adj(q,T[u])))}
 for(const q of targets){const U=t.extend(S,u,q), G=t.physical(U), D=xor(F,G), st=stats(D);assert(t.valid(G)&&st.c===1&&[...st.deg.values()].every(d=>d===2),"physical route");const p=S.filter((x,i)=>x!==U[i]).length;assert(D.size===4*p+2&&D.size<=bound,"route length");if(u===0)assert(D.size===bound,"root exact length");S=U;F=G;routeMoves++;physicalChecks++}}
 assert(S.every((p,i)=>p===T[i]),"target");rows.push({h,pieces:m,vertices:t.vertices.length,threshold:bound,rootChangedPieces:3*2**h-2});}
 return {localPairs,localPortChecks,star:{states:S.length,pairChecks,rootMoves,rootLengths:[...rootLengths],componentsAt17:cc(17),componentsAt18:cc(18)},rows,routeMoves,physicalChecks}
}
console.log(JSON.stringify(audit(), null, 2));
