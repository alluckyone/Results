"""Finite perfect-matching and edge-support connectivity helpers."""

def match(n,e):
    incident=[[] for i in range(n)]
    for i,(u,v) in enumerate(e):
        incident[u].append((v,i));incident[v].append((u,i))
    def rec(U,m):
        if not U:
            yield m
            return
        v=(U&-U).bit_length()-1
        for u,i in incident[v]:
            if U>>u&1:
                yield from rec(U^(1<<v)^(1<<u),m|(1<<i))
    return incident,rec((1<<n)-1,0)

def connected(incident,mask):
    i=next((i for i,a in enumerate(incident) if any(mask>>j&1 for _,j in a)),None)
    if i is None:return False
    reach=1<<i;Q=[i];total=0
    for v in Q:
        for u,j in incident[v]:
            if mask>>j&1:
                total+=1
                if not reach>>u&1: reach|=1<<u;Q.append(u)
    return total==2*mask.bit_count()

