const assert=(x,m)=>{if(!x)throw Error(m)};
const T={
 A:['00 10 11 21','','00 01 11 12'],B:['00 21','00 11','00 12'],Bp:['00 21','00 11','00 11'],
 C:['00 11','00 11','00 11'],D:['00 11 21 22','00 21','00 11'],Dp:['00 11 21 22','00 21','00 12'],
 P22:['00 11','00 12'],P32d:['00 21','00 11'],P32a:['00 21','00 12']
};
let cases=[0,0],edges=0,max=0;
for(let a=4;a<=130;a++)for(let c=5;c<=(a%2?a-2:2*a-3);c+=2){
 let b=2*a-1,L=3*a-1,n=3*b+c,s=n-2*L,j=Math.floor(s/a),t=s%a,u=a-1-t;
 let list=[];
 if(j===0){for(let i=0;i<t/2;i++)list.push('A',i===t/2-1?'Bp':'B');for(let i=0;i<u;i++)list.push('C');list.push('P22')}
 else {for(let i=0;i<t;i++)list.push(i===t-1?'Dp':'D');for(let i=0;i<(u-1)/2;i++)list.push('A','B');list.push('A',t?'P32d':'P32a')}
 let seams=list.flatMap(x=>T[x]);assert(seams.length===L,'length');
 let deg=new Uint8Array(n),E=new Set(),par=Array.from({length:n},(_,i)=>i);
 function root(x){while(par[x]!==x){par[x]=par[par[x]];x=par[x]}return x}
 let empty=0;
 for(let m=0;m<L;m++){let r=m*a%L,w=(r+a)%L;
  if(!seams[m]){empty++;continue}
  for(let p of seams[m].split(' ')){let v=r+(+p[0])*L,z=w+(+p[1])*L;assert(v<n&&z<n&&[a,b].includes(Math.abs(v-z)),'edge '+[a,b,c,m,p,v,z]);let k=Math.min(v,z)*n+Math.max(v,z);assert(!E.has(k),'repeat');E.add(k);deg[v]++;deg[z]++;par[root(v)]=root(z);}
 }
 let want=a%2?(c-1)/2:Math.min((c-1)/2,(2*a-c+1)/2),comp=new Set(par.map((_,i)=>root(i))).size;
 assert(deg.every(x=>x===2)&&E.size===n&&comp===want&&empty===want,'min '+[a,c,comp,empty,want]);
 cases[a%2]++;edges+=E.size;max=Math.max(max,comp);
}
console.log({cases,edges,max});

