"""Independent exhaustive certificate for a 3-cut trace obstruction. Python 3, stdlib only."""
from itertools import combinations, permutations
from collections import deque, Counter

E = [(0,4),(0,13),(0,15),(1,7),(1,10),(1,12),(2,5),(2,6),(2,14),(3,7),(3,8),(3,11),(4,9),(4,14),(5,12),(5,15),(6,9),(6,10),(7,8),(8,11),(9,13),(10,13),(11,12),(14,15)]
K4=list(combinations(range(4),2))

def matching_masks(n, edges):
    inc=[[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        inc[u].append((v,i));inc[v].append((u,i))
    assert all(len(a)==3 for a in inc)
    def rec(left):
        if not left:
            yield 0;return
        u=(left & -left).bit_length()-1
        for v,i in inc[u]:
            if left>>v&1:
                for rest in rec(left^(1<<u)^(1<<v)):
                    yield rest|(1<<i)
    return sorted(rec((1<<n)-1))

def components(n, edges, mask):
    parent=list(range(n));active=set()
    def root(x):
        while parent[x]!=x:x=parent[x]
        return x
    for i,(u,v) in enumerate(edges):
        if mask>>i&1:
            active.update((u,v));parent[root(u)]=root(v)
    return len({root(v) for v in active})

def trace_min_peak(n, edges, ports, word):
    ms=matching_masks(n,edges);full=(1<<len(edges))-1
    counts={m:components(n,edges,full^m) for m in ms}
    labels={m:tuple(i for i,p in enumerate(ports) if m>>p&1) for m in ms}
    adj={m:[] for m in ms}
    for m,t in combinations(ms,2):
        if components(n,edges,m^t)==1:
            adj[m].append(t);adj[t].append(m)
    def reachable(k):
        prev={(m,0):None for m in ms if counts[m]==1 and labels[m]==(word[0],)}
        q=deque(prev)
        while q:
            m,i=q.popleft()
            if i==len(word)-1 and counts[m]==1:
                path=[];s=(m,i)
                while s is not None:path.append(s);s=prev[s]
                return path[::-1]
            for t in adj[m]:
                if counts[t]>k:continue
                j=i+(labels[t]!=labels[m])
                if j>=len(word) or labels[t]!=(word[j],):continue
                s=(t,j)
                if s not in prev:prev[s]=(m,i);q.append(s)
        return None
    for k in range(1,max(counts.values())+1):
        path=reachable(k)
        if path is not None:return k,path
    return None,None

def glue(left,right):
    # delete cap 0; pair its neighbors in sorted order, renumber vertices
    nl=max(max(e) for e in left)+1;nr=max(max(e) for e in right)+1
    a=sorted(v for u,v in left if u==0);b=sorted(v for u,v in right if u==0)
    inner=[(u-1,v-1) for u,v in left if u!=0]+[(u+nl-2,v+nl-2) for u,v in right if u!=0]
    return nl+nr-2,inner+[(u-1,v+nl-2) for u,v in zip(a,b)],list(range(len(inner),len(inner)+3))

if __name__=='__main__':
    ms=matching_masks(16,E);full=(1<<len(E))-1
    tours=[m for m in ms if components(16,E,full^m)==1]
    labels=[next(i for i in range(3) if m>>i&1) for m in tours]
    adj=[(i,j) for i,j in combinations(range(len(tours)),2) if components(16,E,tours[i]^tours[j])==1]
    print('shore matching census',len(ms),Counter(components(16,E,full^m) for m in ms))
    print('tour masks',[(hex(m),p) for m,p in zip(tours,labels)])
    print('tour adjacency',adj)
    assert len(ms)==30 and len(tours)==8
    for shore in (E,K4):
        n,edges,ports=glue(shore,K4)
        print('host',n,'edges',edges,'seam',ports,'matchings',len(matching_masks(n,edges)))
        pair=[trace_min_peak(n,edges,ports,w)[0] for w in permutations(range(3),2)]
        print('pair peaks',pair);assert pair==[1]*6
        words={w:trace_min_peak(n,edges,ports,w)[0] for w in permutations(range(3))}
        print('triple peaks',words)
        peak,path=trace_min_peak(n,edges,ports,(1,0,2))
        print('critical peak',peak,'witness',[(hex(m),i) for m,i in path])
        assert peak==(2 if shore==E else 1)

def expand_triangle(edges):
    v=max(max(e) for e in edges)
    ns=sorted(u if w==v else w for u,w in edges if v in (u,w))
    assert len(ns)==3
    vs=[v,v+1,v+2]
    return sorted([e for e in edges if v not in e]+list(combinations(vs,2))+[tuple(sorted((u,w))) for u,w in zip(ns,vs)])

if __name__=='__main__':
    control=K4
    for _ in range(6):control=expand_triangle(control)
    print('equal-order control shore',control)
    n,edges,ports=glue(control,K4)
    print('equal-order host',n,'matchings',len(matching_masks(n,edges)))
    pair=[trace_min_peak(n,edges,ports,w)[0] for w in permutations(range(3),2)]
    words={w:trace_min_peak(n,edges,ports,w)[0] for w in permutations(range(3))}
    print('equal-order pair peaks',pair,'triple peaks',words)
    peak,path=trace_min_peak(n,edges,ports,(1,0,2))
    print('equal-order critical witness',[(hex(m),i) for m,i in path]);assert pair==[1]*6 and all(v==1 for v in words.values())

def same_label_sizes(n, edges, ports, k):
    ms=matching_masks(n,edges);full=(1<<len(edges))-1
    result=[]
    for p in ports:
        left={m for m in ms if m>>p&1 and sum((m>>i)&1 for i in ports)==1 and components(n,edges,full^m)<=k};sizes=[]
        while left:
            todo=[left.pop()]
            for x in todo:
                for y in list(left):
                    if components(n,edges,x^y)==1:left.remove(y);todo.append(y)
            sizes.append(len(todo))
        result.append(sorted(sizes))
    return result

if __name__=='__main__':
    n,edges,ports=glue(E,K4)
    assert same_label_sizes(n,edges,ports,1)==[[2,2],[2],[2]]
    assert same_label_sizes(n,edges,ports,2)==[[12],[5],[5]]
    print('fixed-label component sizes at ceilings 1,2:',same_label_sizes(n,edges,ports,1),same_label_sizes(n,edges,ports,2))
    # Enumerate words directly in the four-state quotient and compare the forbidden-subword characterization.
    labels=(0,2,1,0); graph=((1,),(0,2),(1,3),(2,))
    walks={(i,) for i in range(4)}; f,g=1,2
    for length in range(1,13):
        words={tuple(labels[i] for i in w) for w in walks}
        if length>=2: assert len(words)==2*g
        assert all(all(a!=b for a,b in zip(w,w[1:])) and all(w[i:i+3] not in ((1,0,2),(2,0,1)) for i in range(length-2)) for w in words)
        expected={w for w in __import__('itertools').product(range(3),repeat=length) if all(a!=b for a,b in zip(w,w[1:])) and all(w[i:i+3] not in ((1,0,2),(2,0,1)) for i in range(length-2))}
        assert words==expected
        print('length',length,'peak-one words',len(words))
        walks={w+(j,) for w in walks for j in graph[w[-1]]};f,g=g,f+g

    # Exact host census and complete tour graph used in the written proof.
    ms=matching_masks(n,edges);full=(1<<len(edges))-1
    ts=[m for m in ms if components(n,edges,full^m)==1]
    assert len(ms)==32
    assert ts==[0x182d124,0x1835064,0x194a10c,0x195204c,0x250c30c,0x251424c,0x422c50c,0x423444c]
    assert [(i,j) for i,j in combinations(range(len(ts)),2) if components(n,edges,ts[i]^ts[j])==1]==[(0,1),(0,6),(1,7),(2,3),(2,4),(3,5),(4,5),(4,6),(5,7),(6,7)]
