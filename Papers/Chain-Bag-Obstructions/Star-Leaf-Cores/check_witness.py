"""Independent finite checks for the two displayed boundary witnesses."""
from functools import cache
from itertools import combinations

def subsets(rows,n):
    s = {(1<<n)-1}
    for r in rows:
        s |= {x&r for x in s}
    return sorted(s)

def sub(x,y):
    return x&y==x

def exact_width(rows,n,k):
    P=subsets(rows,n)
    adj=[set() for _ in P]
    for i,x in enumerate(P):
        for j,y in enumerate(P):
            if x!=y and sub(x,y) and not any(x!=z!=y and sub(x,z) and sub(z,y) for z in P):
                adj[i].add(j); adj[j].add(i)
    @cache
    def run(remaining):
        if not remaining: return ()
        R=set(remaining); E=set(range(len(P)))-R
        # Edges surviving vertex elimination are exactly paths with internal
        # vertices entirely in E.
        fill={}
        for i in R:
            seen={i}; todo=[i]; N=set()
            while todo:
                for j in adj[todo.pop()]:
                    if j in seen: continue
                    seen.add(j)
                    if j in E: todo.append(j)
                    elif j in R: N.add(j)
            fill[i]=N
        for i in remaining:
            bag=[P[j] for j in fill[i]|{i}]
            if any(all(not sub(x,y) and not sub(y,x) for x,y in combinations(c,2))
                   for c in combinations(bag,k+1)): continue
            order=run(tuple(j for j in remaining if j!=i))
            if order is not None: return (P[i],)+order
        return None
    return run(tuple(range(len(P))))

def cb(rows,n):
    # Every chordless bipartite cycle is a connected induced 2-regular
    # subgraph on k selected rows and k selected columns, k >= 3.
    for k in range(3,min(len(rows),n)+1):
        for cols in combinations(range(n),k):
            mask=sum(1<<j for j in cols)
            filtered=[r&mask for r in rows if (r&mask).bit_count()==2]
            for selected in combinations(filtered,k):
                if any(sum(bool(r&(1<<j)) for r in selected)!=2 for j in cols): continue
                seen=1<<cols[0]
                old=-1
                while old!=seen:
                    old=seen
                    for r in selected:
                        if r&seen: seen|=r
                if seen==mask: return False
    return True

W=(9,10,20,29,58,48)
for rows,n in [(W,6),( (127,)+tuple(1|(r<<1) for r in W),7)]:
    assert cb(rows,n)
    assert exact_width(rows,n,1) is None
    order=exact_width(rows,n,2)
    assert order is not None
    print(f"{n}x{n}: chordal bipartite; {len(subsets(rows,n))} intents; exact width 2")
    print("  width-two elimination order (intent bitmasks):",list(order))
