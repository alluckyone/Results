"""Independent exact finite branch and block transfer audit for #757."""
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
S=[tuple(map(int,w)) for w in ['1230','1302','2031','2310','3012','3201']]
def labels(p):return sorted(set(range(4))-{p})
def rank(p,q):return dict(zip(labels(p),labels(q)))
def adj(a,b):return a!=b and sum(x==y for x,y in zip(S[a],S[b]))==1
def states(es):
    V=[(a,) for a in range(6)]
    for i,p,j,q in es:
        assert all(len(x)==j for x in V)
        f=rank(p,q)
        V=[v+(b,) for v in V for b in range(6) if f[S[v[i]][p]]==S[b][q]]
    return V
BAD=1000
def cost(a,b,es,g):
    D={i for i in range(len(a)) if a[i]!=b[i]}
    if not D or any(not adj(a[i],b[i]) for i in D):return BAD
    CE=[(i,j) for i,p,j,q in es if S[a[i]][p]!=S[b[i]][p]]
    if len(CE)!=len(D)-1:return BAD
    assert all(i in D and j in D for i,j in CE)
    return len(D)+sum(S[a[i]][g[i]]!=S[b[i]][g[i]] for i in D)
def connected(V,weights,k):
    if not V:return False
    todo=set(V);q=[min(todo)];todo.remove(q[0])
    for v in q:
        nxt={w for w in todo if weights[v,w]<=k}
        todo-=nxt;q.extend(nxt)
    return not todo
normal=[(0,1,1,0),(1,1,2,0),(0,2,3,0),(3,1,4,0)]
N=0
for ext in [False,True]:
    es=normal+([(2,1,5,0)] if ext else [])
    g=[3,2,2,2,1,2] if ext else [3,2,1,2,1]
    V=states(es);assert len(V)==(192 if ext else 96)
    weights={(a,b):cost(a,b,es,g) for a,b in product(V,repeat=2)}
    N+=len(weights)
    pins=lambda v:(S[v[0]][0],S[v[5]][1] if ext else 0)
    fiber={(a,h):[v for v in V if pins(v)==(a,h)] for a,h in product(labels(0),labels(1) if ext else [0])}
    assert all(connected(v,weights,8) for v in fiber.values())
    rootmin={}
    for (a,h),(b,k) in product(fiber,repeat=2):
        if (a,h)==(b,k):continue
        w=min(weights[x,y] for x,y in product(fiber[a,h],fiber[b,k]))
        if a!=b:
            assert w>=4
            if h==k:assert w==4
        if a==b and h!=k:
            # The distal-only witness fixes every earlier cube.
            assert min(weights[x,y] for x,y in product(fiber[a,h],fiber[b,k]) if x[:5]==y[:5])==2
        rootmin[a,b,h,k]=w
    print('extended' if ext else 'ordinary','states',len(V),'fibers',len(fiber),'ordered pairs',len(weights),'all pin connectivity and root/distal minima checked')
    if ext:
        bt={k:w for k,w in rootmin.items() if k[0]!=k[1] and k[2]!=k[3]}
        assert Counter(bt.values())=={5:6,6:12,BAD:18}
        print('joint ordered root-distal costs',sorted(Counter(bt.values()).items()))
print('total ordered branch pairs',N)
ce=[(0,0,1,0),(1,1,2,0)]; cg=[3,2,3];V=states(ce)
A={(0,0,2),(0,0,3),(0,1,4),(1,0,2),(1,0,3),(1,1,4),(2,3,4),(3,3,4),(5,4,0),(5,4,1),(5,5,2),(5,5,3)}
bit=lambda v:int(v not in A)
ports=[(0,1),(0,2),(2,1),(2,2)]
pairs=[(h,k) for h,k in product(labels(1),repeat=2) if h!=k]
central=[]
for x,y in product(V,repeat=2):
    c=cost(x,y,ce,cg)
    if c>=BAD:continue
    roots=[(rank(p,0)[S[x[u]][p]],rank(p,0)[S[y[u]][p]]) for u,p in ports]
    central.append((bit(x),bit(y),c,roots))
@lru_cache(None)
def F(a,b,pins=()):
    best=BAD
    pins=dict((i,(h,k)) for i,h,k in pins)
    for s,t,c,roots in central:
        if (s,t)!=(a,b):continue
        v=c
        for i,(r,q) in enumerate(roots):
            if i in pins:
                h,k=pins[i]
                v+=bt.get((r,q,h,k),BAD)
            elif r!=q:v+=4
        best=min(best,v)
    return best
for a in (0,1):
    assert F(a,1-a)==10
    for p,(h,k) in product(range(4),pairs):assert F(a,1-a,((p,h,k),))>=11
for a,b,p,q,(h,k),(r,s) in product((0,1),(0,1),range(4),range(4),pairs,pairs):
    if p==q:continue
    w=F(a,b,tuple(sorted([(p,h,k),(q,r,s)])))
    assert w>=12
    if {p,q}=={0,2}:assert w>=15
hist=Counter()
for p,q,pi in product(range(4),range(4),permutations(labels(1))):
    f=dict(zip(labels(1),pi))
    vals=[]
    for a,b in product((0,1),repeat=2):
        vals.append(min(F(a,1-a,((p,h,k),))+F(b,1-b,((q,f[h],f[k]),)) for h,k in pairs))
    assert vals[0]==vals[3] and vals[1]==vals[2]
    hist[tuple(vals[:2])]+=1
assert hist=={(22,24):16,(23,23):48,(24,22):16,(23,24):8,(24,23):8}
print('384 adjacent pair cases',sorted(hist.items()))
def path_cost(old,new):
    # Minimal span has end flips. Standard path uses right hub port
    # 2 of left block, left hub port 0 of right block, identity wiring.
    n=len(old)
    m={p:F(old[0],new[0],((2,*p),)) for p in pairs}
    for i in range(1,n-1):
        m={q:min(m[p]+F(old[i],new[i],((0,*p),(2,*q))) for p in pairs) for q in pairs}
    return min(m[p]+F(old[-1],new[-1],((0,*p),)) for p in pairs)
for v in product((0,1),repeat=3):
    assert path_cost(v,(1-v[0],v[1],1-v[2]))==39
    c=path_cost(v,tuple(1-x for x in v))
    expected=37 if v[0]==v[2] and v[0]!=v[1] else 41 if len(set(v))==1 else 39
    assert c==expected,(v,c,expected)
for v in product((0,1),repeat=4):
    c=path_cost(v,tuple(1-x for x in v))
    assert (c==52)==all(v[i]!=v[i+1] for i in range(3))
    assert c>=52
print('standard path all eight triple and gap costs, all sixteen four-flip lower bounds and equality cases checked')
for b in (0,1):
    out=[p for p in pairs if F(b,1-b,((2,*p),))==11]
    inc=[p for p in pairs if F(b,1-b,((0,*p),))==11]
    inner=[(p,q) for p,q in product(pairs,repeat=2) if F(b,1-b,((0,*p),(2,*q)))==15]
    assert out==([(0,2)] if b==0 else [(2,0)])
    assert inc==([(2,0)] if b==0 else [(0,2)])
    assert inner==list(product(inc,out))
print('unique alternating minimum incoming/outgoing bridge labels checked')
# Three flips through a same-hub pair of middle branch ports.
best=min(F(0,1,((0,*p),))+F(0,1,((0,*p),(1,*q)))+F(1,0,((0,*q),)) for p,q in product(pairs,repeat=2))
assert best==34
print('same-hub middle three-flip minimum',best,'support units; physical length',4*best+2)
