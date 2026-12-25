
function sandwich(R,A){const q=R.length,all=(1<<q)-1,seen=new Set;
 function rec(R,U){if(!U)return true;const key=U+":"+R.map((x,i)=>U>>i&1?x&U:0).join(",");if(seen.has(key))return false;seen.add(key);
 for(let v=0;v<q;v++)if(U>>v&1){let S=R[v]&U,ok=true;for(let x=0;x<q;x++)if(S>>x&1 && (S&~((1<<x)|A[x]))) {ok=false;break}
 if(!ok)continue;let T=R.slice();for(let x=0;x<q;x++)if(S>>x&1)T[x]|=S&~(1<<x);
 if(rec(T,U&~(1<<v)))return true;
 }return false}
 return rec(R,all)
}
let cases=0,neg=0,strict=0,gamma=0,maxq=0;
for(let cv=0;cv<256;cv++){
 let c=Array.from({length:4},(_,i)=>cv>>(2*i)&3);let E=[];for(let u=0;u<4;u++)for(let v=0;v<4;v++)if(c[u]<c[v])E.push([u,v]);
 for(let em=0;em<1<<E.length;em++){
 let e=E.filter((_,i)=>em>>i&1),R=Array(4).fill(0),A=Array(4).fill(0);for(let [u,v] of e){R[u]|=1<<v;R[v]|=1<<u}for(let [u,v] of E){A[u]|=1<<v;A[v]|=1<<u}
 let X=Array.from({length:5},(_,i)=>({lo:i,hi:i,l:-1,h:-1,rank:2*i}));for(let i=0;i<4;i++)X.push({lo:c[i],hi:c[i]+1,l:i,h:i,rank:2*c[i]+1});for(let [u,v] of e)X.push({lo:c[u],hi:c[v]+1,l:u,h:v,rank:2*c[u]+2});
 let q=X.length,le=(i,j)=>i===j||X[i].hi<=X[j].lo||X[i].h>=0&&X[i].h===X[j].l;
 let G=Array(q).fill(0),C=Array(q).fill(0),rows=Array(q).fill(0),RK=[...X.keys()].sort((i,j)=>X[i].lo-X[j].lo||i-j),CK=[...X.keys()].sort((i,j)=>X[j].hi-X[i].hi||i-j);
 for(let i=0;i<q;i++)for(let j=0;j<q;j++)if(le(i,j)){rows[j]|=1<<i;if(i===j)continue;
 if(X[i].rank>=X[j].rank)throw Error("rank");strict++;
 C[i]|=1<<j;C[j]|=1<<i;
 if(!X.some((_,k)=>k!==i&&k!==j&&le(i,k)&&le(k,j))){G[i]|=1<<j;G[j]|=1<<i}}
 for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)for(let x=0;x<q;x++)if(rows[RK[i]]>>CK[x]&1&&rows[RK[j]]>>CK[x]&1)for(let y=x+1;y<q;y++)if(rows[RK[i]]>>CK[y]&1&&!(rows[RK[j]]>>CK[y]&1))throw Error("gamma");
 let okay=sandwich(R,A),lift=sandwich(G,C);if(okay!==lift)throw Error("equivalence");
 cases++;neg+=!okay;gamma++;maxq=Math.max(maxq,q)
 }
}
console.log({cases,neg,strict,gamma,maxq})
