"""Small-side classification and regression checks against the original census."""
from functools import reduce
from itertools import combinations, permutations, product
from operator import and_
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import bits, chordal_bipartite, sandwich


WITNESS = (23, 43, 5, 9, 18, 34)


def submatrix(rows, keep, columns):
    return tuple(sum(1 << j for j, c in enumerate(bits(columns)) if rows[i] >> c & 1)
                 for i in bits(keep))


def check_witness():
    transposed = tuple(sum(((r >> j) & 1) << i for i, r in enumerate(WITNESS))
                       for j in range(6))
    p = (0, 1, 2, 4, 3, 5)
    assert sorted(sum(1 << p[j] for j in bits(r)) for r in transposed) == sorted(WITNESS)
    assert chordal_bipartite(WITNESS, 6) and not sandwich(WITNESS, 6)
    count = 0
    for r, c in product(range(64), repeat=2):
        if (r, c) != (63, 63):
            assert sandwich(submatrix(WITNESS, r, c), c.bit_count())
            count += 1
    print(f"6x6: chordal bipartite, no sandwich; {count} proper submatrices positive")


def chains(family, a=0):
    above = [b for b in family if b != a and a & b == a]
    if not above:
        yield (a,)
    for b in above:
        if not any(c != b and c & b == c for c in above):
            for tail in chains(family, b):
                yield (a,) + tail


def extensions(n):
    """Containing families for a fixed nest order, not permutation orbits."""
    if not n:
        yield (0,)
        return
    for family in extensions(n - 1):
        for chain in chains(family):
            yield family + tuple(a | (1 << (n - 1)) for a in chain)


def is_chain(bag):
    return all(a & b in (a, b) for a, b in combinations(bag, 2))


def bags(vertices, covers):
    """Propose bags greedily. Failure here is never used as a negative verdict."""
    graph = {a: set() for a in sorted(vertices)}
    for a, b in covers:
        graph[a].add(b)
        graph[b].add(a)
    while graph:
        v = next((a for a in graph if is_chain(graph[a])), None)
        assert v is not None, f"no greedy certificate for {sorted(vertices)}"
        neighbors = graph.pop(v)
        yield neighbors | {v}
        for u in neighbors:
            graph[u].remove(v)
            graph[u].update(neighbors - {u})


def check_positive(rows, n):
    # Independently get the intents as fixed points of closure, not by the
    # census's incremental generation. This part is only used for n <= 6.
    top = (1 << n) - 1
    vertices = {a for a in range(top + 1)
                if reduce(and_, (r for r in rows if a & r == a), top) == a}
    covers = [(a, b) for a, b in combinations(sorted(vertices), 2)
              if a & b == a and not any(a & z == a and b & z == z
                                        for z in vertices - {a, b})]
    tree = list(bags(vertices, covers))
    assert set.union(*tree) == vertices and all(map(is_chain, tree))
    assert all(any(a in bag and b in bag for bag in tree) for a, b in covers)
    # Attach each bag as a leaf to a later bag containing its whole overlap.
    seen = tree[-1].copy()
    for i in reversed(range(len(tree) - 1)):
        assert any(tree[i] & seen <= parent for parent in tree[i + 1:])
        seen.update(tree[i])


def check_small_side():
    patterns = {frozenset(sum(1 << p[j] for j in bits(r)) for r in WITNESS)
                for p in permutations(range(6))}
    print(f"distinct labelled six-column row patterns: {len(patterns)}")
    for n in range(7):
        total = negative = certified = 0
        for rows in extensions(n):
            total += 1
            family = set(rows)
            hits = [w for w in patterns if w <= family] if n == 6 else []
            assert sandwich(rows, n) == (not hits)
            if hits:
                negative += 1
                witness, = hits
                for r in witness:
                    check_positive(family - {r}, n)
                    certified += 1
            else:
                check_positive(rows, n)
                certified += 1
        print(f"n={n}: {total} extensions, {negative} negative, {certified} bag certificates")



if __name__ == "__main__":
    check_witness()
    check_small_side()
