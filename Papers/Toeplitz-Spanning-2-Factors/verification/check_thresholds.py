from itertools import product
from math import gcd
from collections import deque
import numpy as np
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import csc_matrix

def data(a,b,r):
    m=a+b
    rs=[i*a%m for i in range(m)]
    S=[-2 if rs[i]<rs[(i+1)%m] else 2 for i in range(m)]
    C={rs[i]:sum((-1)**j*S[(i+j)%m] for j in range(m))//2 for i in range(m)}
    w={rs[i]:sum((-1)**j*(rs[(i-j)%m]<r) for j in range(m)) for i in range(m)}
    B={u:-C[u] for u in rs}; T={u:4*(w[u]-(u<r))-C[u] for u in rs}
    return B,T
def signed_bfs(a,b,n):
    m=a+b
    if n<m:return False
    B,T=data(a,b,n%m)
    N=n-m
    pins={**{u:B[u%m] for u in range(-m,0)},**{u:T[u%m] for u in range(N,n)}}
    V=range(-m,n)
    G={u:[] for u in V}
    for u in range(-m,N):
        for d in (a,b):
            v=u+d
            if v>=0:G[u].append(v); G[v].append(u)
    for u,p in pins.items():
        state=(u,1)
        dist={state:0}; q=deque([state])
        while q:
            v,s=q.popleft(); d=dist[v,s]
            if v in pins and abs(p-s*pins[v])>2*d:return False
            for z in G[v]:
                t=(z,-s)
                if t not in dist:dist[t]=d+1;q.append(t)
    return True
def threshold(a,b,r):
    m=a+b
    if signed_bfs(a,b,m+r):return m+r
    B,T=data(a,b,r)
    lo=[(u+d,B[u%m]) for u in range(-m,0) for d in (a,b) if u+d>=0]
    hi=[(j-d,T[(r+j)%m]) for j in range(m) for d in (a,b) if j-d<0]
    inv=pow(a,-1,m)
    Q=1
    for (v,p),(z,t),e in product(lo,hi,(0,1)):
        D0=r+z-v
        K=abs(p-(-1)**e*t)//2-3
        if K<0:continue
        h0=inv*D0%m
        if h0%2!=e:h0+=m
        H=h0+2*m*((-K-h0+2*m-1)//(2*m))
        S=K-(K-e)%2
        if H>K or S< -K:continue
        dmax=(m*S+(a-b)*H)//2
        assert (dmax-D0)%m==0
        Q=max(Q,1+(dmax-D0)//m)
    return (Q+1)*m+r
def original_graph_oracles(a,b,n):
    E=[(u,u+d) for d in (a,b) for u in range(n-d)]
    if not E:return False,False
    k=len(E)
    A=csc_matrix((np.ones(2*k),([v for edge in E for v in edge],np.repeat(np.arange(k),2))),shape=(n,k))
    vals=np.full(n,2.)
    l=linprog(np.zeros(k),A_eq=A,b_eq=vals,bounds=(0,1),method='highs')
    i=milp(np.zeros(k),integrality=np.ones(k),bounds=Bounds(0,1),constraints=LinearConstraint(A,vals,vals))
    assert l.status in (0,2) and i.status in (0,2),(a,b,n,l.message,i.message)
    for sol in (l,i):
        if sol.success:assert max(abs(A@sol.x-vals))<1e-6
    if i.success:assert max(abs(i.x-np.round(i.x)))<1e-6
    return l.success,i.success
if __name__ == '__main__':
    checks=0
    for b in range(2,10):
        for a in range(1,b):
            if gcd(a,b)>1 or (a+b)%2==0:continue
            m=a+b
            th=[threshold(a,b,r) for r in range(m)]
            if (a,b)==(3,8):print('(3,8) thresholds',th,flush=True)
            for n in range(1,max(th)+m+1):
                pred=n>=th[n%m]
                bfs=signed_bfs(a,b,n)
                f,i=original_graph_oracles(a,b,n)
                assert pred==bfs==f==i,(a,b,n,pred,bfs,f,i)
                checks+=1
    print('Closed form, signed BFS, original-edge LP and original-edge MILP agree:',checks,'instances.')
