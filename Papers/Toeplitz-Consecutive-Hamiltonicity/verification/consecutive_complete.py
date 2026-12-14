"""Construct Hamiltonian cycles in T_n(a,a+1), with vertices 0..n-1.
Critical seeds via the direct square rank filling.
Only Python standard library; no MILP/solver. See companion proof.
"""
from collections import defaultdict, Counter
from math import gcd
import argparse, json, time

def edge(u,v): return (min(u,v),max(u,v))

def params(a,s,sign):
    p=int(sign<0); W=a+1-p; h=W-s; R=a+s+p; ell=a+p
    n=2*a*(a+1)+sign*s
    assert h>=1
    return p,W,h,R,ell,n

def exterior(a,s,sign):
    p,W,h,R,ell,n=params(a,s,sign)
    H=W-1+2*p
    def label(i,j): return i*H+j*W-p
    def coords(x):
        i=(x%W+1) if p else ((-x-1)%W+1)
        return i,(x+p-i*H)//W
    core={(i,j):label(h+1+i,j) for i in range(s) for j in range(s)}
    E=set()
    for x in range(n):
        i,j=coords(x); t=(i+j)%2
        if x+H<n and not(h<i<W and 0<=j<s):
            parity=1-p if j<0 or j>=R or (i==W and j<s) else p
            if t==parity:E.add((x,x+H))
        if x+W<n and not(h<i<=W and 0<=j<s-1):
            parity=p if i>h and j>=s-1 else 1-p
            if t==parity:E.add((x,x+W))
    # Cyclic ports: left, top, right, bottom, with two corner stubs.
    # Each entry is (local grid vertex, selected?, band index if selected).
    ports=[]
    for j in range(s):
        yes=(h+j)%2==p
        ports.append(((0,j),yes,(h-j-p)//2))
    for i in range(s):
        I=h+1+i; yes=(I+s-1)%2==p
        ports.append(((i,s-1),yes,(2*h-I-s+1-p)//2))
    for j in reversed(range(s)):
        yes=(W+j)%2==1-p
        ports.append(((s-1,j),yes,-p-(j+ell-p)//2))
    for i in reversed(range(s)):
        I=h+1+i;yes=I%2==p
        ports.append(((i,0),yes,1-2*p-(I-p)//2))
    assert len(ports)==4*s
    assert all(ports[i][1]!=ports[(i+1)%(4*s)][1] for i in range(4*s))
    T=[v for v,yes,d in ports if yes]
    D=[d for v,yes,d in ports if yes]
    U=(h-p)//2;L=-p-(R-1-p)//2;c=1-2*p
    assert L+U==c-s
    assert D==list(range(U,U-s,-1))+list(range(L,L+s)),(a,s,sign,D,L,U)
    assert len(T)==2*s and (s==1 or len(set(T))==2*s)
    # Check every exterior degree and all exterior paths, not just terminal pairing.
    adj=[[] for _ in range(n)]
    for x,y in E:adj[x].append(y);adj[y].append(x)
    cl=set(core.values());tl=[core[v] for v in T]
    multiplicity=Counter(tl)
    for x in range(n):
        assert len(adj[x])==(multiplicity[x] if x in cl else 2),(a,s,sign,x,len(adj[x]))
    if s==1:
        assert len(E)==n
        return E,core,T,0
    ind={x:i for i,x in enumerate(tl)}; seen=set();P={}
    for x in tl:
        if x in seen:continue
        prev=None;y=x
        while True:
            assert y not in seen
            seen.add(y);ns=[z for z in adj[y] if z!=prev]
            if not ns:break
            prev,y=y,ns[0]
        assert y in ind
        P[ind[x]]=ind[y];P[ind[y]]=ind[x]
    assert seen==set(range(n))-(cl-set(tl)),(a,s,sign,'unused exterior')
    cext=(2*U-c)%(2*s)
    assert all(j==(cext-i)%(2*s) for i,j in P.items()),(a,s,sign,P,cext)
    return E,core,T,cext

def all_grid(s):
    return {edge((i,j),(i+di,j+dj)) for i in range(s) for j in range(s) for di,dj in ((1,0),(0,1)) if i+di<s and j+dj<s}

def grid_pairing(s,E,T):
    adj=defaultdict(list)
    for u,v in E:adj[u].append(v);adj[v].append(u)
    ids={v:i for i,v in enumerate(T)}
    assert all(len(adj[i,j])==2-((i,j) in ids) for i in range(s) for j in range(s))
    seen=set();P={}
    for u in T:
        if u in seen:continue
        x=u;prev=None
        while True:
            assert x not in seen
            seen.add(x);ns=[v for v in adj[x] if v!=prev]
            if not ns:break
            prev,x=x,ns[0]
        P[ids[u]]=ids[x];P[ids[x]]=ids[u]
    assert len(seen)==s*s
    C={(i+j)%(2*s) for i,j in P.items()}
    assert len(C)==1
    return C.pop()

def core_cover(s,T,target):
    stubs=([(0,j) for j in range(s)]+[(i,s-1) for i in range(s)]
           +[(s-1,j) for j in reversed(range(s))]+[(i,0) for i in reversed(range(s))])
    phase=0 if stubs[::2]==T else 1
    assert stubs[phase::2]==T and target%2==1
    axis=(target+phase)%(2*s)
    rotated=axis>=s
    c=axis%s
    def rho(P):
        i,j=P
        if rotated:i,j=s-1-j,i
        lo=(i+abs(j-c))//2
        hi=(i+s-abs(j-(s-1-c)))//2
        return max(lo,min(i,hi))
    E={edge(u,v) for u,v in all_grid(s) if rho(u)==rho(v)}
    assert grid_pairing(s,E,T)==target
    return E

def verify_cycle(a,n,E):
    assert len(E)==n
    adj=[[] for _ in range(n)]
    for x,y in E:
        assert 0<=x<y<n and y-x in (a,a+1),(a,n,x,y)
        adj[x].append(y);adj[y].append(x)
    assert all(len(v)==2 for v in adj)
    path=[0];prev=0;y=adj[0][0]
    while y!=0:
        assert len(path)<n
        path.append(y);prev,y=y,adj[y][0] if adj[y][0]!=prev else adj[y][1]
    assert len(path)==n and len(set(path))==n,(a,n,len(path))
    return path

def seed(a,s,sign):
    E,core,T,c=exterior(a,s,sign)
    if s>1:
        F=core_cover(s,T,(c+2)%(2*s))
        E.update(edge(core[u],core[v]) for u,v in F)
    n=2*a*(a+1)+sign*s
    return verify_cycle(a,n,E)

def perimeter(a):
    h=2*a;v=2*a+2
    # Start lower-left side; clockwise along bottom, right, top, left.
    P=[(0,1)]+[(u,0 if u%2 else 1) for u in range(1,h+1)]
    P += [(h-1 if y%2==0 else h,y) for y in range(2,v+1)]
    P += [(u,v if u%2 else v-1) for u in range(h-2,-1,-1)]
    P += [(0 if y%2 else 1,y) for y in range(v-2,1,-1)]
    # This list may omit top/right near corner? verify explicitly.
    want={(u,y) for u in range(h+1) for y in range(v+1) if (u+y)%2 and min(u,h-u,y,v-y)<=1}
    assert len(P)==len(set(P)) and set(P)==want,(a,set(P)^want)
    assert all(abs(u-x)==abs(y-z)==1 for (u,y),(x,z) in zip(P,P[1:]+P[:1]))
    return P

def rectangular_path(a):
    if a==1:return [(0,1),(1,0),(2,1),(1,2),(0,3),(1,4),(2,3)]
    if a==2:return [(0,1),(1,0),(2,1),(3,0),(4,1),(3,2),(2,3),(1,2),(0,3),(1,4),(0,5),(1,6),(2,5),(3,6),(4,5),(3,4),(4,3)]
    v=a if a%2 else a-1; A=(0,v);B=(2*a,v+2);C=(2*a-1,v+3);D=(1,v-1)
    P=perimeter(a)
    # Reorient along upper arc A->C->B->...->D->A.
    if P[(P.index(A)+1)%len(P)]==D:P=P[::-1]
    k=P.index(A);P=P[k:]+P[:k]
    j=P.index(B)
    assert P[j-1]==C and P[-1]==D
    inside=[(u+2,w+2) for u,w in rectangular_path(a-2)]
    return P[:j]+inside[::-1]+P[j:][::-1]

def central_later(a):
    m=2*a+1;n=2*a*(a+1)+m
    P=[(m*(v+1)-u)//2-1 for u,v in rectangular_path(a)]
    assert len(P)==n and set(P)==set(range(n))
    return verify_cycle(a,n,{edge(x,y) for x,y in zip(P,P[1:]+P[:1])})

def construct(a,n):
    if a<1:raise ValueError('a>=1 required')
    if a==1:
        if n<3:return None
        P=list(range(0,n,2))+list(range(1,n,2))[::-1]
        return verify_cycle(a,n,{edge(x,y) for x,y in zip(P,P[1:]+P[:1])})
    m=2*a+1;N=2*a*(a+1);q,r=divmod(n,m)
    if q==0 or (r and q<a) or (a>=3 and n==N):return None
    if r==0:
        path=[(i*a)%m for i in range(m)];base=m
    elif r==a:
        if a==2:
            path=[0,2,5,7,10,8,11,9,6,4,1,3] # valid 12-cycle
            base=N
        else:path=central_later(a);base=N+m
    else:
        signed=r-a;base=N+signed;path=seed(a,abs(signed),1 if signed>0 else -1)
    E={edge(x,y) for x,y in zip(path,path[1:]+path[:1])}
    verify_cycle(a,base,E)
    block=[(i*a)%m for i in range(m)]
    while base<n:
        E.remove((base-1-a,base-1));E.update(edge(base+x,base+y) for x,y in zip(block,block[1:]+block[:1]) if edge(x,y)!=(0,a))
        E.add((base-1-a,base));E.add((base-1,base+a));base+=m
    assert base==n
    return verify_cycle(a,n,E)

def obstruction(a,q,r):
    """Return P with |P|-|Q|>|E(P)| for 1<=q<a, 0<r<m."""
    m=2*a+1;n=q*m+r
    if r<=a-q:
        P=set(range(q*m,n))
        for t in range(q):
            P.update(range(t*m,t*m+a-t))
            P.update(range((t+1)*m-t-1,(t+1)*m))
    elif r>=a+q+1:
        P={t*m+j for t in range(q+1) for j in range(t,t+a+1)}
    else:
        long=q+r-a;start=0;P=set()
        for t in range(2*q+1):
            size=a+(t<long)
            if t%2==0:P.update(range(start,start+size))
            start+=size
        assert start==n
    assert P<=set(range(n))
    ep=sum(x+d in P for x in P for d in (a,a+1))
    assert 2*len(P)-n>ep
    return P

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--max-a',type=int,default=24);ap.add_argument('--extra',action='store_true');ap.add_argument('--a',type=int);ap.add_argument('--n',type=int);args=ap.parse_args()
    if args.a is not None:
        print(json.dumps(construct(args.a,args.n)));return
    start=time.monotonic();count=vertices=0
    for a in range(2,args.max_a+1):
        for signed in range(1-a,a+1):
            if signed==0:continue
            n=2*a*(a+1)+signed
            P=seed(a,abs(signed),1 if signed>0 else -1);count+=1;vertices+=len(P)
        P=central_later(a);count+=1;vertices+=len(P)
    print(f'PASS: {count} critical noncentral and later-central seeds, a=2..{args.max_a}; {vertices:,} cycle vertices.')
    if args.extra:
        extra=0
        for a,s in [(40,1),(40,20),(40,39),(40,40),(65,32),(65,65),(100,1),(100,2),(100,50),(100,99),(100,100)]:
            for sign in (1,-1):
                if sign<0 and s==a:continue
                P=seed(a,s,sign);extra+=1
            central_later(a)
        print(f'PASS: {extra} selected larger signed-offset seeds, through a=100; later-central cases also passed.')
    neg=0
    for a in range(2,min(args.max_a,25)+1):
        for q in range(1,a):
            for r in range(1,2*a+1):obstruction(a,q,r);neg+=1
    print(f'PASS: {neg:,} explicit no-2-factor certificates, a=2..{min(args.max_a,25)}.')
    ext=0
    for a in range(1,min(args.max_a,15)+1):
        m=2*a+1
        for q in range(1,a+4):
            for r in range(m):
                n=q*m+r;P=construct(a,n)
                expected=(r==0 or q>=a) and not(a>=3 and n==2*a*(a+1))
                assert (P is not None)==expected
                if P:ext+=1
    print(f'PASS: {ext:,} valid constructions across residues and extensions, a=1..{min(args.max_a,15)}, q<=a+3.')
    print(f'Elapsed: {time.monotonic()-start:.2f}s')

if __name__=='__main__':main()
