const specs=[
 ['A',[3,2,2,3], '101','121',['00 10 11 21','','00 01 11 12']],
 ['B',[3,2,2,3], '121','101',['00 21','00 11','00 12']],
 ['Bp',[3,2,2,2], '121','11',['00 21','00 11','00 11']],
 ['C',[2,2,2,2], '11','11',['00 11','00 11','00 11']],
 ['D',[3,3,2,3], '110','110',['00 11 21 22','00 21','00 11']],
 ['Dp',[3,3,2,3], '110','101',['00 11 21 22','00 21','00 12']],
 ['P22',[2,2,3], '11','101',['00 11','00 12']],
 ['P32d',[3,2,3], '121','110',['00 21','00 11']],
 ['P32a',[3,2,3], '121','101',['00 21','00 12']]
];
for(let [name,h,inD,outD,seams] of specs){
 let N=h.length-1,deg=new Map(),adj=new Map();const id=(i,j)=>i+':'+j;const d=k=>deg.get(k)||0;
 for(let i=0;i<N;i++)for(let p of seams[i].split(' ').filter(Boolean)){
 let x=+p[0],y=+p[1],u=id(i,x),v=id(i+1,y);if(x>=h[i]||y>=h[i+1]||!(y===x||y===x+(i===N-1?1:-1)))throw Error('edge');
 for(let [k,l] of [[u,v],[v,u]]){deg.set(k,d(k)+1);if(!adj.has(k))adj.set(k,[]);adj.get(k).push(l)}
 }
 for(let i=0;i<=N;i++)for(let j=0;j<h[i];j++)if(d(id(i,j))!==(i===0?2-+inD[j]:i===N?+outD[j]:2))throw Error('degree '+name);
 let seen=new Set(),ends=[];
 for(let x of adj.keys())if(!seen.has(x)){let stack=[x],end=[];seen.add(x);while(stack.length){let v=stack.pop();if(d(v)===1)end.push(v);for(let w of adj.get(v))if(!seen.has(w)){seen.add(w);stack.push(w)}}ends.push(end)}
 if(ends.length!==2||ends.some(e=>e.length!==2||((e[0][0]===e[1][0])!==(name==='A'))))throw Error(name+JSON.stringify(ends));
 console.log({name,ends});
}

