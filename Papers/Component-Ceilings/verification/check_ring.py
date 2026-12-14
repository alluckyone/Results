from itertools import product
from collections import defaultdict
def pair(a,b):return tuple(sorted((a,b)))
def components(E):
    A=defaultdict(set)
    for x,y in E:A[x].add(y);A[y].add(x)
    U=set(A);k=0
    while U:
        k+=1;q=[U.pop()]
        for x in q:
            for y in A[x]&U:U.remove(y);q.append(y)
    return k
def verify(r):
    x=[pair(4*i+3,4*((i+1)%r)) for i in range(r)]
    y=[pair(4*i+2,4*((i+1)%r)+1) for i in range(r)]
    W={pair(4*i,4*i+1) for i in range(r)}
    squares=[{pair(4*i+j,4*i+(j+1)%4) for j in range(4)} for i in range(r)]
    E=set(x+y).union(*squares)
    A=defaultdict(set)
    for a,b in E:A[a].add(b);A[b].add(a)
    def match(U):
        if not U:yield set();return
        a=min(U)
        for b in A[a]&U:
            for M in match(U-{a,b}):yield M|{pair(a,b)}
    count=[0,0,0]
    minzero=4*r
    special={}
    for m in match(set(A)):
        F=E-m
        d={int(a in F)-int(b in F) for a,b in zip(x,y)}
        assert len(d)==1
        v=d.pop(); count[v+1]+=1
        if v==0:
            minzero=min(minzero,components(F)+len(W-F))
        else:
            assert components(F)==1
            special[v]=F
    assert count[0]==count[2]==1 and minzero==r
    L,R=special[-1],special[1]; Z=set().union(*squares)
    assert (components(L^R),components(L^Z),components(R^Z))==(2,1,1)
    assert W<=L&R&Z
    print(r,*count,minzero)
for r in range(2,10):verify(r)
