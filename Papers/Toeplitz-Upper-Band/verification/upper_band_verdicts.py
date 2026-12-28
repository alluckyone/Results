"""Direct Theorem 166 verdicts from serial components, without power-period reduction.
All actual lap letters traversed exactly; equal words deduplicated.
"""
import argparse,json,resource,time
from pathlib import Path
import numpy as np
import column_words as B


def missing(e,w):
    if w<=e:
        if e%6==2:return (w>=3 and w%6==3) or (w>=8 and w%6==2)
        return (w>=3 and w%6==3) or (w>=4 and w%6==4)
    z=w-e
    if e%6==2:return (6<=z<=e-8 and z%6==0) or (11<=z<=e-3 and z%6==5)
    return (6<=z<=e-4 and z%6==0) or (7<=z<=e-3 and z%6==1)

def predicted(e,a,n):
    b=2*a-e;L=a+b;t=n-5*L
    assert 0<=t<8*b-5*L
    if e%2:return (int(n%2==0),int(n%2==0))
    r=3 if a%(2*e)==3 else -3
    w=(t if r>0 else -t)%(2*e)
    N=(a-r)//(2*e)-1
    i=t//(2*e)+1;y=t-(2*i-1)*e
    gap=i<=N-1 and ((abs(y)<=e-5 and abs(y)%6==(3-e)%6) or
                     y==(1 if r>0 else -1)*((e-3)%6))
    no=missing(e,w)
    assert not(no and gap)
    return (int(not(no or gap)),int(not no))

def make_words(q,j):
    assert (q,j)==(5,0)
    audited=0
    letters=B.letters(q,j);lastcols=sorted({c[-1] for c in letters.values()})
    laps=[];lap_ids={};words={};orders=[]
    def ident(l):
        if l not in lap_ids:lap_ids[l]=len(laps);laps.append(l)
        return lap_ids[l]
    for e in range(7,63):
        if e%3==0:continue
        for m in range(1,10):
            for r in (3,-3):
                a=2*(m+(r<0))*e+r;b=2*a-e;L=a+b
                lo,hi=5*L,8*b
                if lo>=hi:continue
                residues=[]
                for i in range(e):
                    x=(-i*a)%e
                    while True:
                        residues.extend([x,x+a,x+2*a] if x<a-e else [x,x+a])
                        if x>=a-e:break
                        x+=e
                assert residues==[(a*i)%L for i in range(L)],(e,a)
                samples={lo,(lo+hi-1)//2,hi-1}
                for n in range(lo,hi):
                    t=n-lo;w=[]
                    for i in range(e):
                        x=(-i*a)%e
                        beta=max(0,(t-1-x)//e+1)
                        total=max(0,(a-e-1-x)//e+1)
                        assert beta<=total
                        w.append(ident((beta,total-beta,'PH')))
                    if n in samples:
                        actual=[]
                        for v in w:
                            beta,gamma,p=laps[v]
                            actual.extend(letters['TL']*beta+letters['TH']*gamma+letters[p])
                        assert actual==B.colword(a,b,n),(e,a,n)
                        audited+=1
                    w=tuple(w);idx=words.setdefault(w,len(words))
                    orders.append((idx,e,a,n,*predicted(e,a,n)))
    print("literal endpoint/midpoint column-word checks:",audited,flush=True)
    P=len(laps)
    W=np.full((len(words),max(map(len,words))),P,dtype=np.int32)
    Lc=np.empty(len(words),dtype=np.int8)
    for w,i in words.items():
        W[i,:len(w)]=w
        Lc[i]=lastcols.index(letters[laps[w[-1]][2]][-1])
    return laps,W,Lc,np.array(orders,dtype=np.int32),lastcols

def apply_word(d,laps,W,Lc,numlast):
    # Lap maps are actual products of TL, TH and the terminal P letter.
    num=len(d['RTL']);dead=num
    maps=np.empty((len(laps)+1,num+1),dtype=np.int32)
    maps[-1]=np.arange(num+1,dtype=np.int32)
    for i,(key,R) in enumerate((('TL',d['RTL']),('TH',d['RTH']))):
        mx=max(x[i] for x in laps)
        powers=[np.arange(num,dtype=np.int32)]
        for _ in range(mx):powers.append(R[powers[-1]])
        if key=='TL': TL=powers
        else:TH=powers
    start=np.full((len(laps),numlast),dead,dtype=np.int32)
    for i,(beta,gamma,P) in enumerate(laps):
        R=d['R'+P][TH[gamma][TL[beta]]]
        maps[i,:num]=R;maps[i,dead]=dead
        for j in range(numlast):
            if beta:
                seed=d['QTL'][j]
                if seed>=0:start[i,j]=d['R'+P][TH[gamma][TL[beta-1][seed]]]
            elif gamma:
                seed=d['QTH'][j]
                if seed>=0:start[i,j]=d['R'+P][TH[gamma-1][seed]]
            else:
                seed=d['Q'+P][j]
                if seed>=0:start[i,j]=seed
    S=start[W[:,0],Lc]
    for j in range(1,W.shape[1]):
        S=maps[W[:,j],S]
    close=np.append(d['C'],False)
    return close[S]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    p.add_argument('--limit',type=int)
    p.add_argument('--prepare-only',action='store_true')
    args=p.parse_args()
    dirs=args.directory
    m=json.loads((dirs/'manifest.json').read_text())
    assert m['closure_bits']
    q,j=m['q'],m['j']
    laps,W,Lc,orders,lastcols=make_words(q,j)
    print("actual orders, distinct words, lap types:",len(orders),len(W),len(laps),flush=True)
    if args.prepare_only:return
    comps=m['components']
    paths=sorted(dirs.glob('*.npz'));empties=sorted(dirs.glob('*.empty'))
    assert len(paths)+len(empties)==len(comps)
    H=np.zeros(len(W),dtype=np.bool_);F=H.copy()
    for i,path in enumerate(paths):
        kind=comps[int(path.stem)][0]; finished=(H|~F) if kind=='H' else F
        active=np.flatnonzero(~finished)
        if len(active):
            t=time.monotonic()
            with np.load(path) as d:got=apply_word(d,laps,W[active],Lc[active],len(lastcols))
            if kind=='H':H[active]|=got
            else:F[active]|=got
            if i%10==0 or i+1==len(paths):
                print(i,kind,len(active),int(got.sum()),round(time.monotonic()-t,3),
                      resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        if args.limit is not None and i+1>=args.limit:return
    ids=orders[:,0];gap=F[ids]&~H[ids]
    assert (H[ids]==orders[:,4]).all(),orders[H[ids]!=orders[:,4]][:10]
    assert (F[ids]==orders[:,5]).all(),orders[F[ids]!=orders[:,5]][:10]
    if q==5:assert (int(gap.sum()),int((gap&(orders[:,1]%2==1)).sum()))==(14016,0)
    print("orders, Hamiltonian, 2-factor, gap, no 2-factor:",
          len(orders),int(H[ids].sum()),int(F[ids].sum()),int(gap.sum()),int((~F[ids]).sum()),flush=True)
    # Keep exact H/F result for each order, not counts alone.
    np.savetxt(dirs/'verdicts.tsv',np.column_stack((orders[:,1:4],H[ids].astype(np.int8),F[ids].astype(np.int8))),fmt='%d',delimiter='\t',header='e\ta\tn\tH\tF',comments='')
if __name__=='__main__':main()
