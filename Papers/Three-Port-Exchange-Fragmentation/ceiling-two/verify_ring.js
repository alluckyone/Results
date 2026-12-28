// Exhaustive check of all A/B vectors on the odd prism's vertical fiber.
function ringAudit(){
 const rows=[];
 for(const r of [3,5,7,9]){
  let isolated=0,total=4**r;const hist=Array(r+1).fill(0);
  for(let m=0;m<total;m++){
   let x=m;const a=[];for(let i=0;i<r;i++){const b=x%4;x=Math.floor(x/4);a.push((b&1)+((b>>1)&1))}
   let legal=0;
   for(let i=0;i<r;i++)if(a[i]+2-a[(i+1)%r]<=1)legal++;
   hist[legal]++;if(!legal)isolated++;
   if((!legal)!==a.every(k=>k===a[0]))throw Error("cyclic criterion");
  }
  if(isolated!==2+2**r)throw Error("count");
  rows.push({r,vertices:30*r,total,isolated,twoFactorComponentSize:4**r,legalExitHistogram:hist});
 }
 return rows;
}
console.log(JSON.stringify(ringAudit(),null,2));
