"""Independent finite checks for the two-sided split-cycle construction."""
from collections import Counter
from itertools import product
from math import comb, gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import bits, check_positive, chordal_bipartite, sandwich, submatrix


def encode(word):
    """Even positions are X, odd positions Y; a 1 splits the vertex."""
    k = len(word) // 2
    edges = [(x, y) for x in range(k) for y in ((x - 1) % k, x)]
    base = {}
    for x, y in edges:
        base.setdefault((x, y if word[2*x] else None), 1 << len(base))
    common = (1 << len(base)) - 1
    bridges = {}
    for y in range(k):
        if word[2*y+1]:
            bridges[y] = 1 << (len(base) + len(bridges))
    first = len(base) + len(bridges)
    high = {}
    rows = [sum(bit for (u, _), bit in base.items() if u == x)
            for x in range(k) if word[2*x]]
    for j, (x, y) in enumerate(edges):
        tag = 1 << (first + j)
        rows.append(base[x, y if word[2*x] else None] | tag)
        key = (y, x if y in bridges else None)
        high[key] = high.get(key, common) | tag | bridges.get(y, 0)
    return tuple(sorted(rows + list(high.values())))


def necklace(word):
    n = len(word)
    return min(tuple(word[(i + d*j) % n] for j in range(n))
               for i in range(0, n, 2) for d in (-1, 1))


def recover(rows):
    """Reconstruct the decorated cycle from incidence alone, starting at an X."""
    cols = [sum(1 << i for i, r in enumerate(rows) if r >> j & 1)
            for j in range(len(rows))]
    base = sum(1 << j for j, c in enumerate(cols) if c.bit_count() > 2)
    high = sum(1 << i for i, r in enumerate(rows) if r.bit_count() > 2)
    assert all(rows[i] & base == base for i in bits(high))
    xs = {j: 1 << j for j in bits(base)}
    ys = {i: 1 << i for i in bits(high)}
    for side, mask, groups in ((rows, base, xs), (cols, high, ys)):
        for a in side:
            if a.bit_count() == 2 and a & mask == a:
                for i in bits(a):
                    groups[i] = a
    adj = {}
    for r in rows:
        if r.bit_count() == 2 and r & ~base:
            j, = bits(r & base)
            tag, = bits(r & ~base)
            i, = bits(cols[tag] & high)
            x, y = (0, xs[j]), (1, ys[i])
            adj.setdefault(x, []).append(y)
            adj.setdefault(y, []).append(x)
    start = next(v for v in adj if v[0] == 0)
    walk = [start, adj[start][0]]
    while walk[-1] != start:
        nxt, = (v for v in adj[walk[-1]] if v != walk[-2])
        assert len(walk) <= len(adj)
        walk.append(nxt)
    assert set(walk) == set(adj) and len(walk) == len(adj) + 1
    return necklace([group.bit_count() - 1 for _, group in walk[:-1]])


def orbit_count(k, s):
    """Burnside: even rotations and k reflections fixing two positions each."""
    total = 0
    for i in range(k):
        length = k // gcd(k, i)
        if s % length == 0:
            total += comb(2*k // length, s // length)
    total += k * sum(comb(2, f) * comb(k-1, (s-f)//2)
                     for f in range(3) if s >= f and (s-f) % 2 == 0)
    assert total % (2*k) == 0
    return total // (2*k)


def check():
    witness = encode((0, 1, 0, 0))
    assert witness == (9, 17, 23, 34, 39, 66, 75)
    assert chordal_bipartite(witness, 7)
    for i in range(7):
        check_positive(witness[:i] + witness[i+1:], 7)
        check_positive(submatrix(witness, 127, 127 ^ (1 << i)), 6)
    for r, c in product(range(128), repeat=2):
        assert sandwich(submatrix(witness, r, c), c.bit_count()) == ((r, c) != (127, 127))
    print("7x7: chordal bipartite; 14 bag certificates; 16383 proper submatrices positive")
    for k in range(2, 8):
        words = set()
        deletions = 0
        for word in product((0, 1), repeat=2*k):
            canonical = necklace(word)
            words.add(canonical)
            if k > 3:
                continue
            rows = encode(word)
            n = 3*k + sum(word)
            assert len(rows) == n and recover(rows) == canonical
            assert not sandwich(rows, n)
            full = (1 << n) - 1
            for i in range(n):
                assert sandwich(rows[:i] + rows[i+1:], n)
                assert sandwich(submatrix(rows, full, full ^ (1 << i)), n - 1)
                deletions += 2
        counts = Counter(map(sum, words))
        assert all(counts[s] == orbit_count(k, s) for s in range(2*k+1))
        if k <= 3:
            print(f"C{2*k}: {4**k} negative; {deletions} single deletions positive; "
                  f"shapes by split count: {[counts[i] for i in range(2*k+1)]}")
        else:
            print(f"C{2*k}: {len(words)} shapes; orbit counts only")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
