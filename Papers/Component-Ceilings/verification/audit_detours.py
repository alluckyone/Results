from pathlib import Path
from collections import defaultdict
import gzip, json

def ncomps(edges,vertices=None):
    adj=defaultdict(set)
    for u,v in edges: adj[u].add(v);adj[v].add(u)
    unseen=set(vertices if vertices is not None else adj)
    hist=[]
    while unseen:
        q=[unseen.pop()]
        for u in q:
            add=adj[u]&unseen
            unseen-=add
            q.extend(add)
        hist.append(len(q))
    return hist

def es(l):return {tuple(e) for e in l}
def deg(S,v):return sum(v in e for e in S)
with gzip.open(Path(__file__).parent/'barrier_session6_20261211_v1/detour_certificates.json.gz', 'rt', encoding='utf-8') as f:
    rows=json.load(f)
for r in rows:
    E=es(r['edges']);V={v for e in E for v in e}
    assert len(E)==len(r['edges']) and all(u<v for u,v in E)
    assert len(V)==r['N'] and all(deg(E,v)==3 for v in V)
    S=[es(q) for q in r['witness_path']]
    n=r['n']; assert len(S)==2*n+1 and S[0]==es(r['start']) and S[-1]==es(r['target'])
    assert len(ncomps(S[0]^S[-1]))==2
    for i,K in enumerate(S):assert K<=E and all(deg(K,v)==2 for v in V)
    cs=[len(ncomps(K,V)) for K in S]
    assert cs==list(range(n,0,-1))+[n,1]+list(range(2,n+1))
    for A,B in zip(S,S[1:]):
        D=A^B
        assert len(ncomps(D))==1 and all(deg(D,v) in (0,2) for v in V)
    H=es(r['known_tour']);assert H<=E and ncomps(H,V)==[len(V)] and all(deg(H,v)==2 for v in V)
    print(f"Verified path and supplied tour: n={n}, order={len(V)}, length={len(S)-1}")
