"""Exact finite census for the substituted K4 family. Standard library only."""
from itertools import combinations, product
from collections import Counter, deque
H = [(0,4),(0,13),(0,15),(1,7),(1,10),(1,12),(2,5),(2,6),(2,14),(3,7),(3,8),(3,11),(4,9),(4,14),(5,12),(5,15),(6,9),(6,10),(7,8),(8,11),(9,13),(10,13),(11,12),(14,15)]
K4 = list(combinations(range(4),2))

def matching_masks(n, edges):
    inc=[[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        inc[u].append((v,i));inc[v].append((u,i))
    assert all(len(a)==3 for a in inc)
    def rec(left):
        if not left:
            yield 0;return
        u=(left&-left).bit_length()-1
        for v,i in inc[u]:
            if left>>v&1:
                for m in rec(left^(1<<u)^(1<<v)):
                    yield m|(1<<i)
    return sorted(rec((1<<n)-1))

def cc(n, edges, mask):
    parent=list(range(n)); active=set()
    def root(x):
        while parent[x]!=x:x=parent[x]
        return x
    while mask:
        bit=mask&-mask;mask^=bit
        u,v=edges[bit.bit_length()-1];active.update((u,v));parent[root(u)]=root(v)
    return len({root(v) for v in active})

def components(vs, adjacent):
    left=set(vs); ans=[]
    while left:
        todo=[left.pop()]
        for x in todo:
            for y in list(left):
                if adjacent(x,y):left.remove(y);todo.append(y)
        ans.append(todo)
    return ans

def expand_triangle(edges):
    v=max(max(e) for e in edges)
    ns=sorted(u if w==v else w for u,w in edges if v in (u,w))
    vs=[v,v+1,v+2]
    return sorted([e for e in edges if v not in e]+list(combinations(vs,2))+[tuple(sorted((u,w))) for u,w in zip(ns,vs)])

full=(1<<len(H))-1
ms=matching_masks(16,H)
weight={m:cc(16,H,full^m) for m in ms}
label={m:(m&7).bit_length()-1 for m in ms}
assert all((m&7).bit_count()==1 for m in ms)
tours=[m for m in ms if weight[m]==1]
adj=lambda a,b:cc(16,H,a^b)==1
classes=[components([m for m in tours if label[m]==l],adj) for l in range(3)]
classes=[sorted(c) for cs in classes for c in cs]
classes.sort(key=lambda c:(label[c[0]],c[0]))
qedges=[(i,j) for i,j in combinations(range(4),2) if any(adj(a,b) for a in classes[i] for b in classes[j])]
assert len(ms)==30 and len(tours)==8
assert [len(c) for c in classes]==[2,2,2,2]
assert [label[c[0]] for c in classes]==[0,0,1,2]
assert set(qedges)=={(0,3),(1,2),(2,3)}
print('local masks',[[hex(x) for x in c] for c in classes], 'quotient',qedges)
for l in range(3):
    cs=components([m for m in ms if label[m]==l and weight[m]<=2],adj)
    assert len(cs)==1
    print('local ceiling 2 label',l,'size',len(cs[0]))

# Build host with 15 vertices per base vertex. Internal H edge index 3+i
# maps to global bit 21*v+i; base edges follow, in original base order.
def build(base):
    n=max(max(e) for e in base)+1
    bms=matching_masks(n,base); bf=(1<<len(base))-1
    bt=[m for m in bms if cc(n,base,bf^m)==1]
    assert len(bt)==3 and all((a&b)==0 for a,b in combinations(bt,2))
    incident=[[i for i,e in enumerate(base) if v in e] for v in range(n)]
    ports=[[next(i for i in inc if m>>i&1) for m in bt] for inc in incident]
    hp=[4,13,15]
    edges=[(15*v+u-1,15*v+w-1) for v in range(n) for u,w in H[3:]]
    for i,(u,v) in enumerate(base):
        edges.append((15*u+hp[ports[u].index(i)]-1,15*v+hp[ports[v].index(i)]-1))
    assert len(set(tuple(sorted(e)) for e in edges))==len(edges)
    assert all(sum(v in e for e in edges)==3 for v in range(15*n))
    def encode(b,local):
        return (b<<(21*n))|sum((m>>3)<<(21*v) for v,m in enumerate(local))
    return n,bt,edges,encode

def check(base, physical):
    n,bt,edges,encode=build(base);N=15*n;F=(1<<len(edges))-1
    states=[(j,local) for j in range(3) for local in product([m for m in tours if label[m]==j],repeat=n)]
    masks={s:encode(bt[s[0]],s[1]) for s in states}
    assert len(set(masks.values()))==len(states)
    assert all(cc(N,edges,F^m)==1 for m in masks.values())
    q=lambda s:(s[0],tuple(next(i for i,c in enumerate(classes) if m in c) for m in s[1]))
    if physical:
        # Independent full perfect matching enumeration on physical graph.
        allms=matching_masks(N,edges)
        census=Counter(cc(N,edges,F^m) for m in allms)
        assert len(allms)==53792 and census[1]==288
        assert {m for m in allms if cc(N,edges,F^m)==1}==set(masks.values())
        print('direct full census',len(allms),sorted(census.items()))
        direct=[]
        for s,t in combinations(states,2):
            same=s[0]==t[0]
            changes=[(a,b) for a,b in zip(s[1],t[1]) if a!=b]
            predicted=(len(changes)==1 and adj(*changes[0])) if same else all(adj(a,b) for a,b in changes)
            actual=cc(N,edges,masks[s]^masks[t])==1
            assert actual==predicted
            if actual:direct.append((s,t))
        lookup={s:set() for s in states}
        for s,t in direct:lookup[s].add(t);lookup[t].add(s)
        sizes=sorted(map(len,components(states,lambda s,t:t in lookup[s])))
        assert sizes==[2**n]*(2**n-2)+[4*2**n]
        print('physical pairs',len(states)*(len(states)-1)//2,'edges',len(direct),'component sizes',Counter(sizes))
        target_class=next(i for i,j in qedges if j==2 and i<2)
        target=classes[target_class][0]
        def path(m):
            prev={m:None};todo=deque([m]);allowed=[a for a in ms if label[a]==0 and weight[a]<=2]
            while todo:
                a=todo.popleft()
                if a==target:break
                for b in allowed:
                    if b not in prev and adj(a,b):prev[b]=a;todo.append(b)
            a=target;route=[]
            while prev[a] is not None:route.append(a);a=prev[a]
            return route[::-1]
        routes=0;steps=0
        for local in product([c[0] for c in classes[:2]],repeat=n):
            old=encode(bt[0],local);local=list(local)
            for v in range(n):
                for a in path(local[v]):
                    local[v]=a;new=encode(bt[0],local)
                    assert cc(N,edges,old^new)==1 and cc(N,edges,F^new)<=2
                    old=new;steps+=1
            assert local==[target]*n
            routes+=1
        print('peak-2 physical routes',routes,'steps',steps)
    qs=set(map(q,states)); qadj=lambda s,t:s[0]!=t[0] and all(tuple(sorted((a,b))) in qedges for a,b in zip(s[1],t[1]))
    sizes=sorted(map(len,components(qs,qadj)))
    assert sizes==[1]*(2**n-2)+[4]
    assert len(states)==4**n+2*2**n
    print('base vertices',n,'host',N,'tours',len(states),'quotient components',len(sizes))

if __name__=='__main__':
    base=K4
    for _ in range(3):
        check(base,len(base)==6)
        base=expand_triangle(base)
