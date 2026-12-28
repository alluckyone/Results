"""Independent finite raw-edge frontier DP for the worked example.
No prior Toeplitz transfer routines or packed certificates are imported.
Enumerate all degree-two edge selections; for Hamiltonicity retain open
path pairings and reject interior cycle closure. Check actual witness edges.
"""
from itertools import product, combinations
from functools import lru_cache
import json,sys,time

def graph_columns(a,b,n):
    L=a+b
    cols=[[] for _ in range(L)]
    where={}
    for c in range(L):
        r=(a*c)%L
        for v in range(r,n,L):
            where[v]=(c,len(cols[c]));cols[c].append(v)
    links=[[] for _ in cols]
    for u in range(n):
        for v in (u+a,u+b):
            if v>=n: continue
            cu,iu=where[u];cv,iv=where[v]
            if (cu+1)%L==cv: links[cu].append((iu,iv))
            else:
                assert (cv+1)%L==cu
                links[cv].append((iv,iu))
    for x in links:x.sort()
    # a vertex of degree <2 on just one face forces use of the cut.
    def safe(c):
        # choose cut between c-1 and c; if any vertex in column c has <2
        # next-column neighbors, every spanning 2-factor crosses cut.
        return any(sum(i==v for i,j in links[c])<2 for v in range(len(cols[c])))
    c=min((i for i in range(L) if safe(i)),key=lambda i:len(links[i-1]))
    return cols[c:]+cols[:c], links[c:]+links[:c]

@lru_cache(None)
def choices(h,prev,nxt,mask):
    inc=[[] for _ in range(h)];out=[[] for _ in range(h)]
    for i,(_,v) in enumerate(prev):
        if mask>>i&1:inc[v].append(i)
    for j,(u,_) in enumerate(nxt):out[u].append(j)
    opts=[]
    for v in range(h):
        k=2-len(inc[v])
        if not 0<=k<=len(out[v]):return ()
        opts.append(tuple(combinations(out[v],k)))
    result=[]
    for selections in product(*opts):
        bits=sum(1<<j for xs in selections for j in xs)
        # endpoints: incoming edge i, outgoing edge j encoded ~j
        pairs=tuple(tuple(inc[v]+[~j for j in xs]) for v,xs in enumerate(selections))
        result.append((bits,pairs))
    return tuple(result)

@lru_cache(maxsize=500000)
def compose(q,old,pairs):
    # fixed seam-port label 0..q-1. Incoming edge i has id q+i.
    # outgoing edge j has id -1-j. Previous open paths pair all fixed
    # ports and incoming edge ends. Glue by degree-two vertex pairs.
    adj={}
    def edge(i,j):
        adj.setdefault(i,[]).append(j);adj.setdefault(j,[]).append(i)
    for x,y in old:edge(x,y)
    for i,j in pairs:edge(i if i<0 else q+i,j if j<0 else q+j)
    ends={v for v,l in adj.items() if len(l)==1}
    seen=set();new=[]
    for x in sorted(ends):
        if x in seen:continue
        u=x;last=None
        while True:
            seen.add(u)
            nx=[v for v in adj[u] if v!=last]
            if not nx:break
            assert len(nx)==1
            last,u=u,nx[0]
        assert u in ends and u!=x
        def ren(v):return v if v>=0 else q+(~v)
        new.append(tuple(sorted((ren(x),ren(u)))))
    # No closed component may be forgotten before final seam closure.
    if len(seen)!=len(adj):return None
    return tuple(sorted(new))

def closes(q,old,ids):
    adj=[[] for _ in range(q+len(ids))]
    idx={q+j:q+i for i,j in enumerate(ids)}
    for x,y in old:
        x=idx.get(x,x);y=idx.get(y,y)
        adj[x].append(y);adj[y].append(x)
    for i in range(q):
        adj[i].append(q+i);adj[q+i].append(i)
    assert all(len(x)==2 for x in adj)
    visited={0};st=[0]
    while st:
        for x in adj[st.pop()]:
            if x not in visited:visited.add(x);st.append(x)
    return len(visited)==2*q

def witness(cols,links,masks):
    n=sum(map(len,cols));a=[]
    for c,(edges,mask) in enumerate(zip(links,masks)):
        for k,(i,j) in enumerate(edges):
            if mask>>k&1:a.append(tuple(sorted((cols[c][i],cols[(c+1)%len(cols)][j]))))
    assert len(set(a))==n==len(a)
    adj=[[] for _ in range(n)]
    for u,v in a:adj[u].append(v);adj[v].append(u)
    assert all(len(d)==2 for d in adj)
    seen=set();cyc=[]
    for v in range(n):
        if v in seen:continue
        c=[];u=v;prev=-1
        while u not in seen:
            seen.add(u);c.append(u);p=adj[u];prev,u=u,p[0] if p[0]!=prev else p[1]
        assert u==v;cyc.append(c)
    return cyc

def solve(a,b,n,ham):
    cols,links=graph_columns(a,b,n);L=len(cols);prev=tuple(links[-1]);qmax=len(prev)
    counts=[];paths=None
    for seed in sorted(range(1,1<<qmax),key=lambda x:(abs(x.bit_count()-2),x.bit_count(),x)):
        ids=[i for i in range(qmax) if seed>>i&1];q=len(ids)
        initial=(seed,tuple((i,q+j) for i,j in enumerate(ids))) if ham else (seed,())
        cur={initial};layers=[];maxstates=1
        for c,column in enumerate(cols):
            nxt=tuple(links[c]);new={}
            for mask,pair in cur:
                for out,local in choices(len(column),prev,nxt,mask):
                    if c==L-1 and out!=seed:continue
                    p=compose(q,pair,local) if ham else ()
                    if p is None:continue
                    if c==L-1 and ham and not closes(q,p,ids):continue
                    key=(out,p)
                    if key not in new:new[key]=(mask,pair)
            layers.append(new);cur=set(new);maxstates=max(maxstates,len(cur));prev=nxt
            if not cur:break
        counts.append((seed,maxstates,len(layers),len(cur)))
        if cur and len(layers)==L:
            key=next(iter(cur));masks=[]
            for layer in reversed(layers):masks.append(key[0]);key=layer[key]
            cycles=witness(cols,links,masks[::-1])
            assert all(abs(x-y) in (a,b) for cyc in cycles for x,y in zip(cyc,cyc[1:]+cyc[:1]))
            assert not ham or len(cycles)==1
            return cycles,counts,qmax
        prev=tuple(links[-1])
    return None,counts,qmax

def main():
    a,b=51,94
    for n in map(int,sys.argv[1:] or ('726','728','732')):
        t=time.monotonic();f,fc,seam=solve(a,b,n,False)
        h,hc,_=solve(a,b,n,True) if f is not None else (None,[],seam)
        report=dict(a=a,b=b,n=n,F=f is not None,H=h is not None,
                    Fcycles=f,Hcycles=h,cut_edges=seam,Fseeds=fc,Hseeds=hc)
        with open(f'example-{n}.json','w') as out:json.dump(report,out,sort_keys=True,separators=(',',':'));out.write('\n')
        print(n,'H',h is not None,'F',f is not None,'cycle lengths',[] if f is None else list(map(len,f)),
              'cut',seam,'seeds',len(fc),len(hc),'peak states',max((x[1] for x in fc+hc),default=0),'seconds',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':main()
