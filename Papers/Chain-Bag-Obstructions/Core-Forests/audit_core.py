"""Check the port criterion against cycles and the independent lattice solver."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import classify, port_test

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit import bits, chordal_bipartite, sandwich, submatrix


def encode(p, q, A, B, links):
    rows = [(1 << p) - 1] * q
    low = [1 << x | 1 << y for x, y in A]
    n = p
    for a, b in B:
        rows[a] |= 1 << n
        rows[b] |= 1 << n
        n += 1
    for x, y in links:
        low.append(1 << x | 1 << n)
        rows[y] |= 1 << n
        n += 1
    return tuple(rows + low), n


def bad_cycle(p, q, A, B, links):
    """Enumerate simple cycles in the combined graph, without using hulls."""
    adj = [set() for _ in range(p + q)]
    for a, b in list(A) + [(p+x, p+y) for x, y in B] + [(x, p+y) for x, y in links]:
        adj[a].add(b)
        adj[b].add(a)

    def visit(start, v, used, changes):
        for w in adj[v]:
            count = changes + ((v < p) != (w < p))
            if w == start and len(used) >= 3 and count != 2:
                return True
            if w > start and w not in used and visit(start, w, used | {w}, count):
                return True
        return False

    return any(visit(i, i, {i}, 0) for i in range(p + q))


def compare(p, q, A, B, links):
    rows, n = encode(p, q, A, B, links)
    reason = port_test(range(p), range(q), A, B, links)
    ok = reason == "chain bags"
    assert ok == (not bad_cycle(p, q, A, B, links))
    assert ok == (classify(rows, n) == "chain bags") == sandwich(rows, n)
    return reason


def small_matrices():
    counts = Counter()
    for rows in combinations_with_replacement(range(32), 5):
        high_cols = [j for j in range(5) if sum(r >> j & 1 for r in rows) >= 3]
        if any(not (r >> j & 1) for r in rows if r.bit_count() >= 3 for j in high_cols):
            continue
        reason = classify(rows, 5)
        counts[reason] += 1
        assert (reason == "chain bags") == sandwich(rows, 5)
    print("5x5 in-domain row multisets:", sorted(counts.items()))
    try:
        classify((7, 11, 13, 14), 4)
    except ValueError as exc:
        assert "core" in str(exc)
    else:
        raise AssertionError("outside-domain matrix accepted")


def all_links():
    counts = Counter()
    for a, b in product(range(3), repeat=2):
        A = [(i, i+1) for i in range(a)]
        B = [(i, i+1) for i in range(b)]
        for mask in range(512):
            links = [divmod(i, 3) for i in bits(mask)]
            counts[compare(3, 3, A, B, links)] += 1
    print("3+3 forest shapes, all link sets:", sorted(counts.items()))


def branching():
    rng = Random(912)
    counts = Counter()
    for _ in range(1400):
        p, q = rng.randrange(2, 6), rng.randrange(2, 6)
        A = [(i, rng.randrange(i)) for i in range(1, p) if rng.randrange(4)]
        B = [(i, rng.randrange(i)) for i in range(1, q) if rng.randrange(4)]
        links = [(rng.randrange(p), rng.randrange(q)) for _ in range(rng.randrange(1, 10))]
        counts[compare(p, q, A, B, links)] += 1
    print("seeded forest pairs with repeated links allowed:", sorted(counts.items()))


def path_witness():
    rows, n = encode(4, 2, [(0, 1), (1, 2)], [], [(0, 0), (2, 1), (3, 0), (3, 1)])
    assert rows == (95, 175, 3, 6, 17, 36, 72, 136)
    assert chordal_bipartite(rows, n)
    assert classify(rows, n) == "quotient cycle" and not sandwich(rows, n)
    for i in range(n):
        for reduced, size in ((rows[:i] + rows[i+1:], n),
                              (submatrix(rows, 255, 255 ^ (1 << i)), n-1)):
            assert classify(reduced, size) == "chain bags" and sandwich(reduced, size)
    print("8x8 path: chordal bipartite, negative, 16 single deletions positive")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    small_matrices()
    all_links()
    branching()
    path_witness()
