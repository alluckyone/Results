#!/usr/bin/env python3
"""Independent finite sanity checks. No graph-to-Lean or all-order claim."""
from itertools import combinations, product
from functools import lru_cache

def exact_feasible(adj, good):
    # Elimination with fill. A hereditary bag predicate permits this
    # equivalence: complete bags of a witnessing decomposition to cliques;
    # a perfect elimination order has filled bags contained in those cliques.
    @lru_cache(None)
    def run(rows):
        active = sum((1 << i) for i, a in enumerate(rows) if a >= 0)
        if not active:
            return True
        for i, a in enumerate(rows):
            if a < 0 or not good(a | (1 << i)):
                continue
            nxt = list(rows)
            nxt[i] = -1
            for j in range(len(rows)):
                if a >> j & 1:
                    nxt[j] = (nxt[j] | a) & ~(1 << i | 1 << j)
            if run(tuple(nxt)):
                return True
        return False
    return run(tuple(adj))

def adjacency(n, edges):
    a = [0]*n
    for x,y in edges:
        a[x] |= 1<<y; a[y] |= 1<<x
    return a

def graph_tw(n, edges):
    a=adjacency(n,edges)
    return next(k for k in range(n) if exact_feasible(a,lambda b:b.bit_count()<=k+1))

def charge(p,q,edges):
    a=adjacency(p+q,[(x,p+y) for x,y in edges])
    X=(1<<p)-1
    return next(w for w in range(1,max(p,q)+1)
                if exact_feasible(a,lambda b:(b&X).bit_count()<=w and (b>>p).bit_count()<=w))

def encode(p,q,edges):
    # Tags first; private rows first. This is the Gamma-free ordering.
    r=len(edges); X=((1<<p)-1)<<r
    private=[(1<<i)|(1<<(r+x)) for i,(x,y) in enumerate(edges)]
    high=[X|sum(1<<i for i,(x,y) in enumerate(edges) if y==j) for j in range(q)]
    return private+high, p+r

def connected(adj, mask):
    if not mask: return False
    todo=seen=mask&-mask
    while todo:
        i=(todo&-todo).bit_length()-1;todo&=todo-1
        add=adj[i]&mask&~seen;seen|=add;todo|=add
    return seen==mask

def audit_matrix(p,q,edges):
    rows,n=encode(p,q,edges);r=len(edges);full=(1<<n)-1
    intents={full}
    for row in rows:intents|={b&row for b in intents}
    assert len(intents)==3+p+q+r
    P=sorted(intents,key=lambda x:(x.bit_count(),x))
    def lt(x,y):return x!=y and (x&y)==x
    height={}
    for x in P:height[x]=1+max((height[y] for y in height if lt(y,x)),default=0)
    assert max(height.values())==5
    for i,x in enumerate(rows):
        for y in rows[i+1:]:
            for c in range(n):
                if (x&y)>>c&1:
                    assert not ((x&~y)>>(c+1))
    # Spine is after the tag/private entries in this ordering.
    coltree=adjacency(n,[(r+i,r+i+1) for i in range(p-1)]+[(i,r+x) for i,(x,y) in enumerate(edges)])
    rowtree=adjacency(r+q,[(r+i,r+i+1) for i in range(q-1)]+[(i,r+y) for i,(x,y) in enumerate(edges)])
    assert all(connected(coltree,b) for b in rows)
    assert all(connected(rowtree,sum(1<<i for i,b in enumerate(rows) if b>>c&1)) for c in range(n))
    return P

def exact_abw(P):
    less=lambda x,y:x!=y and (x&y)==x
    edges=[(i,j) for i,x in enumerate(P) for j,y in enumerate(P)
           if less(x,y) and not any(less(x,z) and less(z,y) for z in P)]
    incomparable=[sum(1<<j for j,y in enumerate(P) if i!=j and not less(x,y) and not less(y,x))
                  for i,x in enumerate(P)]
    @lru_cache(None)
    def width(b):
        if not b:return 0
        i=(b&-b).bit_length()-1;rest=b&~(1<<i)
        return max(width(rest),1+width(rest&incomparable[i]))
    a=adjacency(len(P),edges)
    return next(w for w in range(1,width((1<<len(P))-1)+1)
                if exact_feasible(a,lambda b:width(b)<=w))

def all_bip(p,q):
    E=list(product(range(p),range(q)))
    for m in range(1<<len(E)):
        edges=[e for i,e in enumerate(E) if m>>i&1]
        if len({x for x,y in edges})==p and len({y for x,y in edges})==q:yield edges

def main():
    matrices=widths=0
    for p,q in product((2,3),repeat=2):
        for E in all_bip(p,q):
            P=audit_matrix(p,q,E);matrices+=1
            if p+q<=5:
                assert exact_abw(P)==charge(p,q,E);widths+=1
    assert matrices==322
    source=thresholds=uniform=0
    for n in (2,3):
        allE=list(combinations(range(n),2))
        for bits in range(1<<len(allE)):
            G=[e for i,e in enumerate(allE) if bits>>i&1]
            if len({v for e in G for v in e})!=n:continue
            k=graph_tw(n,G);source+=1
            for w in range(1,n+1):
                E=[(v,i*(w+1)+j) for i,e in enumerate(G) for j in range(w+1) for v in e]
                q=(w+1)*len(G)
                assert (charge(n,q,E)<=w)==(k<=w-1)
                audit_matrix(n,q,E);thresholds+=1
            E=[(v,i*n+j) for i,e in enumerate(G) for j in range(n) for v in e]
            assert charge(n,n*len(G),E)==k+1;uniform+=1
    print(f"{matrices} isolate-free bipartite matrices: exact height, intent counts, Gamma-free order, both hosts")
    print(f"{widths} small bipartite matrices: independently exact antichain bag-width = bipartite charge")
    print(f"{source} isolate-free simple graphs, {thresholds} exact threshold checks, {uniform} uniform-copy checks")
    print("PASS (finite checks only)")

if __name__=='__main__':main()
