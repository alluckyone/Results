"""Independent finite audit of the 24-state quotient and its five-core side."""
from itertools import product, permutations, combinations
from collections import Counter
S=[tuple(map(int,w)) for w in ['1230','1302','2031','2310','3012','3201']]
def adj(x,y):
    return x!=y and sum(a==b for a,b in zip(S[x],S[y]))==1
def labels(p): return sorted(set(range(4))-{p})
def rank(p,q): return dict(zip(labels(p),labels(q)))
def components(states, edges, cap):
    links={s:set() for s in states}
    for a,b,w in edges:
        if w<=cap: links[a].add(b);links[b].add(a)
    todo=set(states); out=[]
    while todo:
        seed=min(todo); comp={seed}; todo.remove(seed); queue=[seed]
        for a in queue:
            for b in links[a]&todo: todo.remove(b);comp.add(b);queue.append(b)
        out.append(comp)
    return out
# A central move is compatible precisely when its changed vertices are
# joined by changed central edges; cost includes the exact side minima.
def central(f,g):
    V=[v for v in product(range(6),repeat=3) if f[S[v[0]][0]]==S[v[1]][0] and g[S[v[1]][1]]==S[v[2]][0]]
    edges=[]
    for a,b in combinations(V,2):
        D={i for i in range(3) if a[i]!=b[i]}
        if any(not adj(a[i],b[i]) for i in D):continue
        C={(0,1)} if S[a[0]][0]!=S[b[0]][0] else set()
        if S[a[1]][1]!=S[b[1]][1]: C.add((1,2))
        if len(C)!=len(D)-1:continue
        assert all(i in D and j in D for i,j in C)
        cost=0
        for i in D:
            cost+=1+int(S[a[i]][2 if i==1 else 3]!=S[b[i]][2 if i==1 else 3])
            if i!=1: cost+=4*sum(S[a[i]][p]!=S[b[i]][p] for p in [1,2])
        edges.append((a,b,cost))
    return V,edges
hist={k:Counter() for k in (8,9,10)}; pairs=0; checks=0
for fp,gp in product(permutations(labels(0)),repeat=2):
    V,A=central(dict(zip(labels(0),fp)),dict(zip(labels(1),gp)))
    assert len(V)==24
    pairs+=len(V)*(len(V)-1)//2
    for k in hist: hist[k][tuple(sorted(map(len,components(V,A,k))))]+=1
V,A=central(rank(0,0),rank(1,0)); comps=components(V,A,8)
assert all(len(c)==12 for c in comps)
for comp in comps:
    for i,p in product(range(3),range(4)):
        assert {S[v[i]][p] for v in comp}==set(labels(p)); checks+=1
source,target=(0,1,4),(0,1,5)
assert any(source in c and target not in c for c in comps)
assert (source,target,10) in A
print('central pair checks',pairs,'histograms',[(k,sorted(h.items())) for k,h in hist.items()])
print('rank all-port label checks',checks,'minimum cross-partition cost',min(w for a,b,w in A if (a in comps[0])!=(b in comps[0])))

# Independently enumerate fixed incoming five-core side, rank wiring.
# G labels are collapsed under the separately inherited cap22 lemma.
# Ports: root incoming=0, children=1,2; unary incoming=0, child=1.
# G = next port (root3, unary2, leaf1).
E=[(0,1,1,0),(0,2,3,0),(1,1,2,0),(3,1,4,0)]
GP=[3,2,1,2,1]
VV=[v for v in product(range(6),repeat=5) if all(rank(p,q)[S[v[i]][p]]==S[v[j]][q] for i,p,j,q in E)]
assert len(VV)==96
AA=[]
for a,b in combinations(VV,2):
    D={i for i in range(5) if a[i]!=b[i]}
    if any(not adj(a[i],b[i]) for i in D):continue
    C=[(i,j) for i,p,j,q in E if S[a[i]][p]!=S[b[i]][p]]
    if len(C)!=len(D)-1:continue
    assert all(i in D and j in D for i,j in C)
    # Incoming label may change across the two assignments; the
    # root is necessarily in D then, and support is connected.
    cost=len(D)+sum(S[a[i]][GP[i]]!=S[b[i]][GP[i]] for i in D)
    AA.append((a,b,cost))
for x in labels(0):
    states=[v for v in VV if S[v[0]][0]==x]
    assert len(states)==32
    local=[(a,b,w) for a,b,w in AA if a in states and b in states]
    assert len(components(states,local,6))==1
    assert min(w for a,b,w in local if a[0]!=b[0])==6
for x,y in combinations(labels(0),2):
    assert min(w for a,b,w in AA if {S[a[0]][0],S[b[0]][0]}=={x,y})==4
for i,p,j,q in E:
    assert {S[v[i]][p] for v in VV}==set(labels(p))
print('five-core side states',len(VV),'pair tests',len(VV)*(len(VV)-1)//2,'fixed fibers 3x32 connected at K=6; transfer costs all 4; root flip minima all 6')

# Direct edge-list verification, no cube projection or graph generator.
import json
from pathlib import Path
p=Path(__file__).resolve().parent/'two-hub-physical.json'
if not p.exists():p=p.parent.parent/'two-hub-physical.json'
data=json.loads(p.read_text())
N=data['vertices']; edges=[tuple(sorted(e)) for e in data['graphEdges']]
assert N==2210 and len(edges)==3315 and len(set(edges))==len(edges)
assert all(0<=u<v<N for u,v in edges)
assert Counter(v for e in edges for v in e)=={v:3 for v in range(N)}
def cycle(indices,spanning=False):
    adj={i:[] for i in range(N)}
    for j in indices:
        u,v=edges[j];adj[u].append(v);adj[v].append(u)
    used={v for v in adj if adj[v]}
    assert used and all(len(adj[v])==2 for v in used)
    todo=[min(used)];seen=set(todo)
    for v in todo:
        for w in adj[v]:
            if w not in seen: seen.add(w);todo.append(w)
    assert seen==used
    if spanning:assert len(used)==N
    return len(used)
masks=[set(x) for x in data['matchingEdgeIndices']]
for m in masks:
    assert len(m)==N//2 and Counter(v for j in m for v in edges[j])=={v:1 for v in range(N)}
    assert cycle(set(range(len(edges)))-m,True)==N
diff=masks[0]^masks[1]
assert diff==set(data['changedEdgeIndices']) and len(diff)==cycle(diff)==42
print('physical witness',N,'vertices',len(edges),'edges; both Hamiltonian complements; difference single cycle',len(diff))

# Check the archived physical witness is the prescribed rank-wired sum,
# not merely a cubic graph admitting a move. Reconstruct the graph from
# the 23-core topology and the fixed 15-cube gadget, then decode states
# directly from original matching edges.
sample=data['coreSample']
expected_core_edges=[(0,1),(1,2)]
n=3
for hub in (0,2):
    for _ in range(2):
        root=n;n+=1;expected_core_edges.append((hub,root))
        for _ in range(2):
            child,leaf=n,n+1;n+=2;expected_core_edges.extend([(root,child),(child,leaf)])
assert n==23
glues=[]
for a,p,b,q,f in sample['coreEdges']:
    assert {int(k):v for k,v in f.items()}==rank(p,q)
    glues.append((a,p,b,q))
assert [(a,b) for a,p,b,q in glues]==expected_core_edges
gp=[-1,0,0,1,1,2,2,3,3,4,4,5,5,6,6]
ports=[0,0,1,1,2,1,2,1,2,1,2,1,2,1,2]
for u in range(n):
    base=n+15*u
    for j in range(1,15):glues.append((base+gp[j],ports[j],base+j,0))
    glues.append((u,sample['att'][u],base+7,1))
M=n+15*n; assert M==data['cubes']==368 and len(glues)==M-1
deleted={(a,p) for a,p,b,q in glues}|{(b,q) for a,p,b,q in glues}
assert len(deleted)==2*(M-1)
names=[8*u+k for u in range(M) for k in range(8) if k>=4 or (u,k) not in deleted]
num={a:i for i,a in enumerate(names)}
edge_id={e:i for i,e in enumerate(edges)}
seen=set()
port_options={}
def add(a,p,label,edge):
    port_options.setdefault((a,p),{})[label]=edge
def getedge(u,v):
    e=tuple(sorted((num[u],num[v])));assert e in edge_id
    i=edge_id[e];assert i not in seen;seen.add(i);return i
for a in range(M):
    for p in range(4):
        if (a,p) in deleted:continue
        for l in labels(p):
            i=getedge(8*a+p,8*a+4+l);add(a,p,l,i)
for a,p,b,q in glues:
    for l,r in rank(p,q).items():
        i=getedge(8*a+4+l,8*b+4+r);add(a,p,l,i);add(b,q,r,i)
assert seen==set(range(len(edges)))
decoded=[]
for m in masks:
    states=[]
    for a in range(M):
        s=[]
        for p in range(4):
            chosen=[l for l,i in port_options[a,p].items() if i in m]
            assert len(chosen)==1;s+=chosen
        states.append(S.index(tuple(s)))
    decoded.append(states)
assert decoded[0][:n]==sample['old'] and decoded[1][:n]==sample['next']
assert sum(a!=b for a,b in zip(*decoded))==sample['supportCost']==10
print('cube-sum reconstruction',M,'cubes',len(glues),'rank-wired interfaces; decoded both exact core endpoints and 10 changed cubes')
