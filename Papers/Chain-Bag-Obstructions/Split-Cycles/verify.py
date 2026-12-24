"""Independent finite census of concept-lattice chordal sandwiches, 3x3 through 5x5."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
import json


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def chordal_bipartite(rows, n):
    # A connected induced 2-regular bipartite subgraph on >=6 vertices is a hole.
    columns = range(1 << n)
    for k in range(3, n + 1):
        column_masks = tuple(m for m in columns if m.bit_count() == k)
        for subset in combinations(rows, k):
            for mask in column_masks:
                sub = tuple(r & mask for r in subset)
                if any(r.bit_count() != 2 for r in sub):
                    continue
                if any(sum((r >> j) & 1 for r in sub) != 2 for j in bits(mask)):
                    continue
                seen = sub[0]
                while True:
                    nxt = seen
                    for r in sub:
                        if r & seen:
                            nxt |= r
                    if nxt == seen:
                        break
                    seen = nxt
                if seen == mask:
                    return False
    return True


def sandwich(rows, n):
    # Intents are precisely intersections of sets of rows; order reversal
    # does not change comparability or the undirected cover graph.
    intents = {(1 << n) - 1}
    for row in rows:
        intents |= {row & a for a in intents}
    I = sorted(intents)
    q = len(I)
    below = [sum(1 << j for j, b in enumerate(I) if j != i and b & a == b)
             for i, a in enumerate(I)]
    allowed, edges = [0] * q, [0] * q
    for i, mask in enumerate(below):
        skip = 0
        for j in bits(mask):
            skip |= below[j]
            allowed[i] |= 1 << j
            allowed[j] |= 1 << i
        for j in bits(mask & ~skip):
            edges[i] |= 1 << j
            edges[j] |= 1 << i

    # Direct exhaustive search over prefix-eliminations, not a greedy test
    # and not conditional on the outcome of chordal_bipartite.
    @cache
    def visit(live, graph):
        if live == 0:
            return True
        choices = []
        for v in bits(live):
            N = graph[v]
            need = [(u, N & ~graph[u] & ~(1 << u)) for u in bits(N)]
            if any(fill & ~allowed[u] for u, fill in need):
                continue
            choices.append((sum(fill.bit_count() for _, fill in need), v, need))
        for cost, v, need in sorted(choices):
            nxt = list(graph)
            nxt[v] = 0
            for u, fill in need:
                nxt[u] = (nxt[u] | fill) & ~(1 << v)
            if visit(live & ~(1 << v), tuple(nxt)):
                return True
        return False

    result = visit((1 << q) - 1, tuple(edges))
    visit.cache_clear()
    return result


def run(n):
    shifts = [
        tuple(sum(1 << p[j] for j in bits(m)) for m in range(1 << n))
        for p in permutations(range(n))
    ]
    seen = set()
    orders, weights = Counter(), Counter()
    mismatches = []
    for a in combinations_with_replacement(range(1 << n), n):
        if a in seen:
            continue
        orbit = {tuple(sorted(P[row] for row in a)) for P in shifts}
        assert orbit.isdisjoint(seen)
        seen.update(orbit)
        g, h = chordal_bipartite(a, n), sandwich(a, n)
        name = f"{int(g)}{int(h)}"
        orders[name] += 1
        weights[name] += len(orbit)
        if g != h:
            mismatches.append(a)
    assert len(seen) == sum(weights.values())
    return {"orbits": dict(orders), "row_classes": dict(weights), "mismatches": mismatches}


if __name__ == "__main__":
    for n in (3, 4, 5):
        print(json.dumps({n: run(n)}, sort_keys=True), flush=True)

