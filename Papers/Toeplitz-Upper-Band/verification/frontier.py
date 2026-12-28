"""Exact column transfer, extracted without changing the operations from hamfar131.py.
Original Claude Code research; independent serial replay and package by OpenAI Dot.
"""
import functools, itertools

def cand(h, wr, hn):
    out = []
    for p in range(h):
        q0 = p + 1 if wr else p
        out += [(p, q) for q in (q0, q0 - 1) if 0 <= q < hn]
    return out


def _uf():
    par = {}

    def f(x):
        par.setdefault(x, x)
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    def u(x, y):
        par[f(x)] = f(y)
    return f, u


def _choices(h, wr, hn, deg):
    C = cand(h, wr, hn)
    byp = [[e for e in C if e[0] == p] for p in range(h)]
    for ch in itertools.product(*[itertools.combinations(byp[p], 2 - deg[p]) for p in range(h)]):
        yield [e for g in ch for e in g]


def _ends(f, ports, nd):
    comp = {}
    for z in ports:
        comp.setdefault(f(z), []).append(z)
    for v, d in enumerate(nd):
        r = f(('W', v))
        if d == 0:
            comp.setdefault(r, []).extend([('V', v), ('V', v)])
        elif d == 1:
            comp.setdefault(r, []).append(('V', v))
    if any(len(z) != 2 for z in comp.values()):
        return None
    return frozenset(tuple(sorted(z)) for z in comp.values())


@functools.lru_cache(maxsize=None)
def ham_step(state, h, wr, hn):
    deg, prs = state
    ports = [z for pr in prs for z in pr if z[0] == 'C']
    out = set()
    for edges in _choices(h, wr, hn, deg):
        f, u = _uf()
        for x, y in prs:
            u(x, y)
        nd = [0] * hn
        ok = True
        for p, q in edges:
            if f(('V', p)) == f(('W', q)):
                ok = False
                break
            u(('V', p), ('W', q))
            nd[q] += 1
        if ok and max(nd) <= 2:
            e2 = _ends(f, ports, nd)
            if e2 is not None:
                out.add((tuple(nd), e2))
    return out


@functools.lru_cache(maxsize=None)
def f2_step(deg, h, wr, hn):
    out = set()
    for edges in _choices(h, wr, hn, deg):
        nd = [0] * hn
        for p, q in edges:
            nd[q] += 1
        if max(nd) <= 2:
            out.add(tuple(nd))
    return out


def cut_sets(h, wr, hn):
    out = []
    C = cand(h, wr, hn)
    for rr in range(len(C) + 1):
        for B in itertools.combinations(C, rr):
            dl, dr = [0] * h, [0] * hn
            for p, q in B:
                dl[p] += 1
                dr[q] += 1
            if max(dl + dr, default=0) <= 2:
                out.append(frozenset(B))
    return out


def start(bound):
    h, wr, hn = bound
    Hs, Fs = set(), set()
    for B in cut_sets(h, wr, hn):
        deg = [0] * hn
        f, u = _uf()
        for p, q in B:
            deg[q] += 1
            u(('C', p, q), ('W', q))
        e0 = _ends(f, [('C', p, q) for p, q in B], deg)
        if e0 is not None:
            Hs.add((B, (tuple(deg), e0)))
        Fs.add((B, tuple(deg)))
    return frozenset(Hs), frozenset(Fs)


def advance(Hs, Fs, h, wr, hn):
    return (frozenset((B, t) for B, s in Hs for t in ham_step(s, h, wr, hn)),
            frozenset((B, t) for B, s in Fs for t in f2_step(s, h, wr, hn)))


def closes(Hs, Fs, bound):
    h = bound[0]

    def need(B):
        c = [0] * h
        for p, q in B:
            c[p] += 1
        return c

    fc = any([d + c for d, c in zip(s, need(B))] == [2] * h for B, s in Fs)
    hc = False
    for B, (deg, prs) in Hs:
        if [d + c for d, c in zip(deg, need(B))] != [2] * h:
            continue
        f, u = _uf()
        for x, y in prs:
            if x != y:
                u(x, y)
        for p, q in B:
            u(('V', p), ('C', p, q))
        if len({f(z) for pr in prs for z in pr}) == 1:
            hc = True
            break
    return hc, fc


def word_test(w):
    """(Hamiltonian, 2-factor) for the column graph of the cyclic word w, cut before w[0]."""
    bound = (w[-1][0], w[-1][1], w[0][0])
    Hs, Fs = start(bound)
    for i in range(len(w) - 1):
        Hs, Fs = advance(Hs, Fs, w[i][0], w[i][1], w[i + 1][0])
    return closes(Hs, Fs, bound)


