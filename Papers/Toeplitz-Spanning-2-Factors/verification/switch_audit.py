"""Independent finite audit of the square-switch distance theorem.
Uses degree propagation/enumeration and BFS, without relying on the midpoint code.
"""
from collections import deque
from math import gcd

def enumerate_factors(n, a, b):
    edges=[(u,u+d) for u in range(n) for d in (a,b) if u+d<n]
    incident=[[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        incident[u].append(i); incident[v].append(i)
    def run(xs):
        while True:
            changed=False
            for adj in incident:
                used=sum(xs[i]==1 for i in adj)
                free=[i for i in adj if xs[i]==-1]
                if not used<=2<=used+len(free):return
                if free and (used==2 or used+len(free)==2):
                    for i in free:xs[i]=int(used!=2)
                    changed=True
            if not changed:break
        if -1 not in xs:
            yield sum(1<<i for i,v in enumerate(xs) if v)
            return
        i=xs.index(-1)
        for x in (0,1):
            nxt=xs.copy();nxt[i]=x
            yield from run(nxt)
    return edges,set(run([-1]*len(edges)))

def certify(n,a,b):
    edges,factors=enumerate_factors(n,a,b)
    if not factors:return 0,0
    m=a+b
    ei={e:i for i,e in enumerate(edges)}
    squares=[]
    for u in range(n-m):
        A=(1<<ei[u,u+a]) | (1<<ei[u+b,u+m])
        B=(1<<ei[u,u+b]) | (1<<ei[u+a,u+m])
        squares.append((A,B))
    def neighbor(f):
        for A,B in squares:
            q=f&(A|B)
            if q in (A,B):yield f^(A|B)
    def prefix(f):
        # Outgoing sums into the successor residue: a upward or b downward.
        x=[0]*max(0,n-m)
        for u in range(n-m):
            if u>=m:x[u]=x[u-m]
            if u+a<n:x[u]+=(f>>ei[u,u+a])&1
            if u-b>=0:x[u]+=(f>>ei[u-b,u])&1
        return tuple(x)
    X={f:prefix(f) for f in factors}
    distances=0
    for f in sorted(factors)[:12]:
        Q=deque([f]); D={f:0}
        while Q:
            g=Q.popleft()
            assert D[g]==sum(abs(x-y) for x,y in zip(X[f],X[g])),(n,a,b,f,g)
            distances+=1
            for h in neighbor(g):
                assert h in factors
                if h not in D:D[h]=D[g]+1; Q.append(h)
        assert D.keys()==factors,(n,a,b)
    return len(factors),distances

def main():
    graphs=states=distances=nonempty=0
    for b in range(2,8):
        for a in range(1,b):
            if gcd(a,b)!=1 or (a+b)%2!=1:continue
            for n in range(1,25):
                f,d=certify(n,a,b)
                graphs+=1;nonempty+=bool(f);states+=f;distances+=d
    print(f'PASS: {graphs} graphs ({nonempty} feasible); {states} enumerated factors; {distances} shortest-distance comparisons.')
if __name__=='__main__':main()
