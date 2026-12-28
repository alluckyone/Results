"""Seam-streaming reconstruction of the exact decorated maps in rotsearch.Letters.
Two passes: build each component's compact transition arrays, then check periods.
Only validated when its output agrees with an unsharded baseline.
"""
import argparse, functools, itertools, json, math, os, resource, time
from pathlib import Path
import numpy as np
import column_words as B
import frontier as hf
from stream_cache import next_set

def setups(q,j):
    letters=B.letters(q,j)
    lastcols=sorted({cols[-1] for cols in letters.values()})
    starts={}
    for lc in lastcols:
        for h in {cols[0][0] for cols in letters.values()}:
            H,F=hf.start((*lc,h))
            for k,ss in [('H',H),('F',F)]:
                for seam,s in ss:
                    starts[k,seam,lc,h]=frozenset([s])
    comps=sorted({(k,seam) for k,seam,lc,h in starts},
                 key=lambda z:(z[0],len(z[1]),sorted(z[1])))
    return letters,lastcols,starts,comps

def step_word(kind,S,cols,prev=None):
    w=cols if prev is None else [prev]+cols
    for l,r in zip(w,w[1:]):
        if not S:break
        S=next_set(kind,S,*l,r[0])
    return S

def build(letters,lastcols,starts,kind,seam):
    nodes=[]; idx={}
    def add(key):
        if key not in idx:
            idx[key]=len(nodes);nodes.append(key)
        return idx[key]
    starts_out={}
    for x,cols in letters.items():
        starts_out[x]=[]
        for lc in lastcols:
            S=step_word(kind,starts.get((kind,seam,lc,cols[0][0]),frozenset()),cols)
            starts_out[x].append(add((cols[-1],S)) if S else -1)
    if not nodes:return None
    ret={x:[] for x in letters}
    i=0
    while i<len(nodes):
        prev,S=nodes[i]
        for x,cols in letters.items():
            ret[x].append(add((cols[-1],step_word(kind,S,cols,prev))))
        i+=1
    close=np.array([False if any(p>=prev[0] for p,q in seam) else hf.closes(frozenset((seam,z) for z in S) if kind=='H' else frozenset(),
                             frozenset((seam,z) for z in S) if kind=='F' else frozenset(),
                             (*prev,0))[0 if kind=='H' else 1] for prev,S in nodes],dtype=np.bool_)
    return {'C':close,**{'R'+x:np.array(ret[x],dtype=np.int32) for x in letters},
            **{'Q'+x:np.array(starts_out[x],dtype=np.int32) for x in letters}}

def compose(u,v):
    R,Q=u; S,T=v
    # Missing initial component remains absent. Composition does not substitute v's seed.
    return S[R],np.where(Q>=0,S[Q],-1)

def period(u):
    seen={};x=u;n=1
    while True:
        key=(x[0].tobytes(),x[1].tobytes())
        if key in seen:return seen[key],n-seen[key]
        seen[key]=n;x=compose(x,u);n+=1
        assert n<=200,("unexpected period >200",n)

def word(U,terms):
    out=None
    for name,count in terms:
        for _ in range(count):out=U[name] if out is None else compose(out,U[name])
    return out

def add_period(a,b):return max(a[0],b[0]),math.lcm(a[1],b[1])

def main():
    p=argparse.ArgumentParser()
    p.add_argument('q',type=int);p.add_argument('j',type=int);p.add_argument('directory',type=Path)
    p.add_argument('--shard',type=int,default=0);p.add_argument('--shards',type=int,default=1)
    p.add_argument('--limit',type=int); p.add_argument('--build-only',action='store_true')
    args=p.parse_args();dirs=args.directory;dirs.mkdir(parents=True,exist_ok=True)
    letters,lastcols,starts,comps=setups(args.q,args.j)
    manifest={'q':args.q,'j':args.j,'letters':letters,'lastcols':lastcols,
              'closure_bits':True,'components':[[k,sorted(s)] for k,s in comps]}
    m=dirs/'manifest.json'; raw=json.dumps(manifest,sort_keys=True)
    if m.exists():assert m.read_text()==raw
    else:m.write_text(raw)
    new=0
    assert 0<=args.shard<args.shards
    for i,(kind,seam) in enumerate(comps):
        if i%args.shards!=args.shard:continue
        path=dirs/f'{i:05d}.npz';empty=dirs/f'{i:05d}.empty'
        if path.exists() or empty.exists():continue
        if args.limit is not None and new>=args.limit:break
        t=time.monotonic()
        data=build(letters,lastcols,starts,kind,seam)
        if data is None:empty.touch()
        else:
            temp=dirs/f'{i:05d}.tmp.npz'
            np.savez_compressed(temp,**data);os.replace(temp,path)
        new+=1
        print("built",i,kind,len(seam),0 if data is None else len(data['RTL']),round(time.monotonic()-t,3),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        hf.ham_step.cache_clear();hf.f2_step.cache_clear();next_set.cache_clear()
    paths=sorted(p for p in dirs.glob('*.npz') if p.stem.isdigit())
    done=len(paths)+len(list(dirs.glob('*.empty')))
    print("completed components",done,"of",len(comps),flush=True)
    if args.build_only or done!=len(comps):return
    # All metadata (first height, last column) in a power are unchanged from n=1.
    # Global map equality is componentwise equality plus those metadata.
    names=sorted(letters)
    lp={x:(1,1) for x in names}
    def load(path):
        with np.load(path) as d:return {x:(d['R'+x],d['Q'+x]) for x in names}
    for path in paths:
        U=load(path)
        for x in names:lp[x]=add_period(lp[x],period(U[x]))
    assert all(p in (1,2) for t,p in lp.values()),lp
    print("letter periods",lp,flush=True)
    # Exactly the laps checked by b78twin164.periods.
    terms=[(('TL',bt),('TH',gm),(Pl,1))
           for Pl in names if Pl[0]=='P'
           for bt in range(sum(lp['TL'])+1)
           for gm in range(sum(lp['TH'])+1)]
    periods=[(1,1)]*len(terms)
    for path in paths:
        U=load(path)
        for i,term in enumerate(terms):
            periods[i]=add_period(periods[i],period(word(U,term)))
    assert all(p in (1,2) for t,p in periods),periods
    print("maximum lap threshold",max(t for t,p in periods),"number of laps",len(terms),flush=True)
if __name__=='__main__':main()
