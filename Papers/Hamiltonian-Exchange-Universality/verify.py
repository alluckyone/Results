"""Finite checks of the manuscript. Run with python3 -B verify.py, without -O."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, pairwise, product

from construction import build, edge, guarded_peak, guarded_word, ladder, path


def adjacency(edges):
    adj = {}
    for u, v in edges:
        assert u < v
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    return adj


def cycles(edges):
    """Sizes of the nonempty components, without counting isolated vertices."""
    adj = adjacency(edges)
    assert all(len(a) == 2 for a in adj.values())
    sizes = []
    while adj:
        v = next(iter(adj))
        size = 0
        while v in adj:
            size += 1
            neighbors = adj.pop(v)
            v = next((u for u in neighbors if u in adj), v)
        sizes.append(size)
    return sorted(sizes)


def audit_graph(g, clauses, depth=1, pads=0, marker=None):
    counts = Counter(abs(lit) for clause in clauses for lit in clause)
    wires = 6 * sum(counts.values()) - len(counts) + (3 if marker is not None else 0)
    n = (6 * depth + 2) * wires + 8 * pads if depth else 4 * wires
    adj = adjacency(g.edges)
    assert set(adj) == set(range(n))
    assert {len(a) for a in adj.values()} == ({3} if depth else {2, 3})
    color, queue = {0: 0}, [0]
    for v in queue:
        for u in adj[v]:
            if u not in color:
                color[u] = 1 - color[v]
                queue.append(u)
            assert color[u] != color[v]
    assert len(color) == n
    assert len(g.blocks) == wires * depth
    for i, (red, blue) in enumerate(g.variables, 1):
        assert cycles(red ^ blue) == [12 * counts[i] - 2 + (6 if i == marker else 0)]
    return n


def matchings(edges):
    """All complements of spanning 2-factors in a graph of degrees two and three."""
    adj = adjacency(edges)
    assert all(len(a) in (2, 3) for a in adj.values())

    def extend(free):
        if not free:
            yield frozenset()
            return
        u = min(free, key=lambda x: len(adj[x] & free))
        for v in adj[u] & free:
            for rest in extend(free - {u, v}):
                yield rest | {edge(u, v)}

    yield from extend({v for v in adj if len(adj[v]) == 3})


def raw_unit():
    clauses = [(1,)]
    g = build(clauses)
    assert audit_graph(g, clauses) == 40
    tours = set()
    count = 0
    for m in matchings(g.edges):
        count += 1
        if cycles(g.edges - m) == [40]:
            tours.add(m)
    predicted = {}
    for digits in product(range(4), repeat=5):
        paths = [block[j] for block, j in zip(g.blocks, digits)]
        f = g.connectors.union(g.variables[0][1], *paths)
        predicted[g.edges - f] = digits
    assert len(tours) == 4**5 and tours == predicted.keys()
    exchanges = 0
    for a, b in combinations(tours, 2):
        move = len(cycles(a ^ b)) == 1
        assert move == (sum(x != y for x, y in zip(predicted[a], predicted[b])) == 1)
        exchanges += move
    print(f"Raw N=40: {count} factors, {len(tours)} tours, {exchanges} exchange edges.")


def violations(clauses, bits):
    return sum(not any(bits[abs(lit) - 1] == (lit > 0) for lit in clause)
               for clause in clauses)


def truth_tables():
    formulas = [[tuple(range(1, k + 1))] for k in range(1, 7)]
    formulas += [[(1, -1)], [(1,), (-1,)], [(1, -2, 1), (-1, 2), (-2, -2)],
                 [(1, -3, 2, 4), (-1, 2), (3,), (-4, -2)], ladder(2)[0]]
    checked = 0
    for clauses in formulas:
        g = build(clauses)
        n = audit_graph(g, clauses)
        for x in product((0, 1), repeat=len(g.variables)):
            f = g.factor(x)
            assert f <= g.edges and len(f) == n
            assert len(cycles(f)) == 1 + 2 * violations(clauses, x)
            checked += 1
    print(f"Cycle-count identity: {checked} assignments on {len(formulas)} formulas.")


def bfs(start, neighbors):
    distance, queue = {start: 0}, [start]
    for x in queue:
        for y in neighbors(x):
            if y not in distance:
                distance[y] = distance[x] + 1
                queue.append(y)
    return distance


def factor_search(edges, k, source, goal):
    total, states, tours = 0, set(), set()
    for m in matchings(edges):
        total += 1
        c = len(cycles(edges - m))
        if c == 1:
            tours.add(m)
        if c <= k:
            states.add(m)
    assert source <= edges and goal <= edges
    a, b = edges - source, edges - goal
    assert a in states and b in states
    distance = bfs(a, lambda x: (y for y in states if len(cycles(x ^ y)) == 1))
    nearest = min((distance[t] for t in tours if t in distance), default=None)
    return total, len(states), distance.get(b), nearest


def closed_cycle(block):
    return path(min(block[0])[0], (0, 3, 2, 1, 4, 5, 0))


def restricted_edges(g, *, allow_inactive=False):
    """Restrict each D-block to one spanning path and optionally one closed cycle."""
    reduced = set(g.edges)
    for block in g.blocks:
        keep = block[0]
        if allow_inactive:
            keep |= closed_cycle(block)
            assert keep <= g.edges
        reduced.difference_update(frozenset.union(*block) - keep)
    return frozenset(reduced)


def normalized(clauses, start, target, expected, *, k=1, pads=0, marker=None, nearest=None):
    """Keep one terminal path per D-block; leave every switch and cube free."""
    g = build(clauses, depth=k, pads=pads, marker=marker)
    n = audit_graph(g, clauses, k, pads, marker)
    source, goal = (g.factor(x, dirty=True) for x in (start, target))
    assert len(cycles(source)) == 1 + pads + (marker is not None)
    assert len(cycles(goal)) == 1 + pads and cycles(g.factor(target)) == [n]
    assert len(cycles(source ^ goal)) == 2
    _, count, distance, first_tour = factor_search(restricted_edges(g), k, source, goal)
    assert distance == expected, (distance, expected)
    result = f"distance {distance if distance is not None else 'infinite'}"
    if marker is not None:
        assert first_tour == nearest, (first_tour, nearest)
        result += f", nearest tour {first_tour if first_tour is not None else 'infinite'}"
    print(f"Normalized N={n}, k={k}, pads={pads}: {count} states, {result}.")
    return g


def flips(clauses, x, bound=0):
    for i, bit in enumerate(x):
        y = x[:i] + (1 - bit,) + x[i + 1:]
        if violations(clauses, y) <= bound:
            yield y


def words():
    pairs = list(product(range(2), repeat=2))
    tests = 0
    for mask in range(16):
        arcs = {e for i, e in enumerate(pairs) if mask & (1 << i)}
        for n in (1, 2, 3):
            valid = [x for x in product(range(2), repeat=n) if set(pairwise(x)) <= arcs]
            for s in valid:
                d = bfs(s, lambda x: (y for y in valid if sum(a != b for a, b in zip(x, y)) == 1))
                for t in valid:
                    clauses, start, target = guarded_word(2, arcs, s, t)
                    assert not violations(clauses, start) and not violations(clauses, target)
                    got = bfs(start, lambda x: flips(clauses, x)).get(target)
                    assert got == (4 * d[t] + 2 * n + 2 if t in d else None)
                    tests += 1
    print(f"H-word versus guarded bit distances: {tests} ordered queries.")
    for arcs, expected in [({(0, 0), (0, 1), (1, 1)}, 14), ({(0, 0), (1, 1)}, None)]:
        clauses, start, target = guarded_word(2, arcs, (0, 0), (1, 1))
        normalized(clauses, start, target, expected)
        marked = normalized(clauses, start, target, expected, k=2, marker=len(start),
                            nearest=7 if expected is not None else None)
        assert cycles(marked.factor(start) ^ marked.factor(target)) == [22, 28]
        repeated = [clause for clause in clauses for _ in range(2)]
        g = normalized(repeated, start, target, expected, k=4)
        middle = g.factor(start[:-2] + (1, 0))
        assert middle <= g.edges and len(middle) == len(g.factor(start))
        assert len(cycles(middle)) == 5
        assert cycles(g.factor(start) ^ middle) == cycles(middle ^ g.factor(target)) == [46]


def inactive_wires():
    clauses = [(1,), (-2, 3)]
    g = build(clauses)
    n = audit_graph(g, clauses)
    edges = restricted_edges(g, allow_inactive=True)
    states = []
    for m in matchings(edges):
        f = edges - m
        c = len(cycles(f))
        partial = []
        for red, blue in g.variables:
            chosen = f & (red | blue)
            partial.append(0 if chosen == red else 1 if chosen == blue else None)
        assert partial.count(None) <= len(g.connectors - f) // 2
        for x in product(*[(0, 1) if b is None else (b,) for b in partial]):
            assert violations(clauses, x) <= c - 1  # B = s = 1
        states.append((m, partial))
    moves = 0
    for (m, x), (other, y) in combinations(states, 2):
        if len(cycles(m ^ other)) == 1:
            assert sum(a != b for a, b in zip(x, y) if None not in (a, b)) <= 1
            moves += 1
    print(f"Active/closed restriction N={n}: {len(states)} states, {moves} exchanges.")


def wire_bypass():
    checked = 0
    for t in range(1, 5):
        clauses = [(1, -2)] * t + [(-1, 2)] * t
        for s in range(1, 2 * t + 1):
            g = build(clauses, depth=s)
            n = audit_graph(g, clauses, s)
            source, goal = g.factor((0, 0)), g.factor((1, 1))
            assert cycles(source) == cycles(goal) == [n]
            assert len(cycles(g.factor((1, 0)))) == 1 + 2 * t

            # Six local wires per clause; the second connects the side of A1 to B1.
            chain = g.blocks[(6 * t + 1) * s:(6 * t + 2) * s]
            closed = frozenset().union(*(closed_cycle(block) for block in chain))
            inside = {v for e in closed for v in e}
            edges = closed | frozenset(e for e in restricted_edges(g) if inside.isdisjoint(e))
            assert edges <= g.edges
            a, b = (edges - m for m in matchings(edges))
            if len(cycles(source ^ a)) != 1:
                a, b = b, a
            assert cycles(a) == cycles(b) == [6] * s + [n - 6 * s]
            assert all(len(cycles(x ^ y)) == 1 for x, y in pairwise((source, a, b, goal)))
            checked += 1
    print(f"One inactive wire: {checked} three-exchange witnesses.")


def bit_peak(clauses, start, target):
    for bound in range(len(clauses) + 1):
        if target in bfs(start, lambda x: flips(clauses, x, bound)):
            return bound
    raise AssertionError("the full cube must be connected")


def peak_selectors():
    clauses = list(product((1, -1), (2, -2), (3, -3)))
    peaks = Counter()
    for formula in combinations_with_replacement(clauses, 4):
        valid = [x for x in product((0, 1), repeat=3) if not violations(formula, x)]
        for start, target in product(valid, repeat=2):
            peak = bit_peak(formula, start, target)
            assert bit_peak(*guarded_peak(formula, start, target)) == peak
            peaks[peak] += 1
    print(f"Weighted selector peaks: {sum(peaks.values())} ordered queries, {dict(sorted(peaks.items()))}.")
    for t in (1, 2, 3):
        f, x, y = guarded_peak([(1, -2), (-1, 2)] * t, (0, 0), (1, 1))
        assert bit_peak(f, x, y) == t
        g = build(f, depth=0)
        n = audit_graph(g, f, depth=0)
        distances = [factor_search(g.edges, k, g.factor(x), g.factor(y))[2]
                     for k in (2 * t, 2 * t + 1, 4 * t + 1)]
        assert distances == [None, 6, 2]
        print(f"Raw weighted subcubic N={n}: peak {2 * t + 1}, distance at peak 6.")


def long_paths():
    for h in range(1, 7):
        clauses, start, target = ladder(h)
        if h <= 2:
            sub = build(clauses, depth=0)
            order = audit_graph(sub, clauses, depth=0)
            total, tours, dist, _ = factor_search(sub.edges, 1, sub.factor(start), sub.factor(target))
            assert total == 2**len(start) and dist == tours - 1 == 8 * 2**h - 6
            print(f"Raw subcubic N={order}: {total} factors, {tours} tours, distance {dist}.")
        g = build(clauses)
        n = audit_graph(g, clauses)
        assert n == 592 * h - 112
        source, goal = g.factor(start), g.factor(target)
        middle = g.factor(start[:-2] + (1, 0))
        assert cycles(source ^ goal) == [22, 22]
        assert middle <= g.edges and len(middle) == n and len(cycles(middle)) == 3
        assert cycles(source ^ middle) == cycles(middle ^ goal) == [22]
        d = bfs(start, lambda x: flips(clauses, x))
        assert d[target] == len(d) - 1 == 8 * 2**h - 6
        last = None
        for x in sorted(d, key=d.get):
            f = g.factor(x)
            assert f <= g.edges and cycles(f) == [n]
            if last is not None:
                sizes = cycles(last ^ f)
                assert len(sizes) == 1 and sizes[0] <= 46
            last = f
        print(f"Ladder h={h}: N={n}, verified {d[target]} physical exchanges.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    raw_unit()
    truth_tables()
    words()
    normalized(*ladder(1), 10)
    normalized(*ladder(2), 26)
    normalized(*ladder(1), 10, k=2, pads=1)
    equality = [(1, -2), (-1, 2)]
    normalized(equality, (0, 0), (1, 1), 2, k=3)
    normalized(equality * 2, (0, 0), (1, 1), None, k=3, pads=2)
    inactive_wires()
    wire_bypass()
    peak_selectors()
    long_paths()
