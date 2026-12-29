"""Independent host-edge enumeration; no third-party packages, Python 3.11+."""
from itertools import combinations, permutations
from random import Random
from collections import Counter
import json

P = tuple(p for p in permutations(range(4))
          if all(p[i] != i for i in range(4)) and p[p[0]] != 0)
def canon(u, v): return tuple(sorted((u, v)))
def audit(parents, seed):
    rng = Random(seed)
    m = len(parents) + 1
    used = [set() for _ in range(m)]
    links = []
    for v,u in enumerate(parents, 1):
        a = rng.choice([i for i in range(4) if i not in used[u]])
        b = rng.choice([i for i in range(4) if i not in used[v]])
        used[u].add(a); used[v].add(b)
        al = [i for i in range(4) if i != a]
        bl = [i for i in range(4) if i != b]; rng.shuffle(bl)
        links.append((u,a,v,b,dict(zip(al,bl))))
    V = sorted((u,i) for u in range(m) for i in range(8) if i not in used[u])
    E = set()
    for u in range(m):
        for a in range(4):
            if a in used[u]: continue
            for b in range(4):
                if a != b: E.add(canon((u,a),(u,4+b)))
    for u,a,v,b,w in links:
        E.update(canon((u,4+i),(v,4+j)) for i,j in w.items())
    assert len(V)==6*m+2 and len(E)*2==3*len(V)
    ix={v:i for i,v in enumerate(V)}
    edges=sorted(E); ie={e:i for i,e in enumerate(edges)}
    adj=[[] for _ in V]
    for z,(a,b) in enumerate(edges):
        u,v=ix[a],ix[b]; adj[u].append((v,z));adj[v].append((u,z))
    assert all(len(A)==3 for A in adj)
    def comp(mask, spanning=False):
        active=0
        nb=[0]*len(V)
        while mask:
            low=mask&-mask; mask-=low
            a,b=edges[low.bit_length()-1];u,v=ix[a],ix[b]
            active|=(1<<u)|(1<<v);nb[u]|=1<<v;nb[v]|=1<<u
        if spanning: active=(1<<len(V))-1
        c=0
        while active:
            frontier=active&-active; active^=frontier;c+=1
            while frontier:
                p=frontier&-frontier;frontier^=p
                fresh=nb[p.bit_length()-1]&active
                active^=fresh;frontier|=fresh
        return c
    allv=(1<<len(V))-1; alle=(1<<len(edges))-1
    hs=[];factors=0
    def extract(M):
        s=[[None]*4 for _ in range(m)]
        for i,(u,v) in enumerate(edges):
            if not M>>i&1: continue
            node,a=u; node2,b=v
            if node==node2:
                assert a<4<=b; s[node][a]=b-4
        for u,a,v,b,w in links:
            matched=[(i,j) for i,j in w.items()
                     if M>>ie[canon((u,4+i),(v,4+j))]&1]
            assert len(matched)==1
            s[u][a],s[v][b]=matched[0]
        s=tuple(map(tuple,s)); assert all(p in P for p in s)
        return s
    def match(rem,M):
        nonlocal factors
        if not rem:
            factors+=1;F=alle^M
            if comp(F,True)==1: hs.append((F,extract(M)))
            return
        p=rem&-rem;u=p.bit_length()-1
        for v,z in adj[u]:
            if (rem>>v)&1: match(rem^p^(1<<v),M|1<<z)
    match(allv,0)
    assert len(hs)==6*2**(m-1)==len({s for _,s in hs})
    hist=Counter(); ex=[]
    for (ii,(F,S)),(jj,(G,T)) in combinations(enumerate(hs),2):
        diff=F^G
        active={u for u in range(m) if S[u]!=T[u]}
        cuts=[(u,v) for u,a,v,b,w in links if S[u][a]!=T[u][a]]
        predicted=bool(active) and all(sum(a==b for a,b in zip(S[u],T[u]))==1 for u in active) and len(cuts)==len(active)-1
        actual=comp(diff)==1
        assert actual==predicted
        if actual:
            length=diff.bit_count()
            assert length==4*len(active)+2
            hist[length]+=1;ex.append((ii,jj,length))
    def groups(cap):
        d=list(range(len(hs)))
        def root(x):
            while d[x]!=x:x=d[x]
            return x
        for i,j,l in ex:
            if l<=cap:d[root(i)]=root(j)
        return len({root(i) for i in range(len(d))})
    assert groups(4*m+2)==1
    if parents==[0,0,0,0]:
        assert groups(5)==96 and groups(6)==6 and groups(17)==6 and groups(18)==1
    return dict(parents=parents,seed=seed,vertices=len(V),factors=factors,hamiltonian=len(hs),
                pairs=len(hs)*(len(hs)-1)//2,length_histogram=dict(sorted(hist.items())),
                full_components=groups(4*m+2))
if __name__=='__main__':
    configs=[([],1),([0],2),([0,1],3),([0,0,1,2],4),([0,0,0,0],5),([0,0,0,0],6),([0,0,1,1,2],7)]
    print(json.dumps([audit(p,s) for p,s in configs],indent=2))
