"""Independent finite BFS/partition metric audit for the standard rank path."""
from collections import deque
from functools import lru_cache

def legal_tiles(n,x,reg):
    tiles=[1<<i for i in range(n)]
    for i in range(n-1):tiles.append(3<<i)
    if reg>=1:
        for i in range(n-2):tiles.append(5<<i)
    for i in range(n-2):
        v=(x>>i)&7
        if (reg==0 and v in (2,5)) or (reg==1 and v not in (0,7)) or reg==2:
            tiles.append(7<<i)
    return tiles
for reg in range(3):
    comparisons=0
    for n in range(1,10):
        adj=[legal_tiles(n,x,reg) for x in range(1<<n)]
        for x in range(1<<n):
            ds=[-1]*(1<<n);ds[x]=0;q=deque([x])
            while q:
                v=q.popleft()
                for m in adj[v]:
                    w=v^m
                    if ds[w]<0:ds[w]=ds[v]+1;q.append(w)
            @lru_cache(None)
            def part(d):
                if not d:return 0
                bit=d&-d
                return 1+min(part(d^m) for m in adj[x] if m&bit and m&d==m)
            for y in range(1<<n):
                assert ds[y]==part(x^y)
                comparisons+=1
    print('regime',reg,'ordered endpoint pairs',comparisons)
