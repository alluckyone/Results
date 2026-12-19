"""Exhaustive small distances, cycle spaces, integer minors and physical replay."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, pairwise, permutations, product
import json
from math import gcd, prod
from random import Random
import sys

from clocks import ClockTree
from rotors import DOUBLER, HERE, ID, RING, X, Y, Z, Rotors, antipodes, free, realize, reflected, witness
from verify import census, distances, omitted, parts, vertices

if not __debug__:
    sys.exit("Assertions must be enabled")


def cycles(adj, circles, period):
    """Rank over F2 of all triangles and squares, then add one circle per component."""
    bit, basis = {}, {}
    for x, neighbors in adj.items():
        for y in neighbors:
            if x < y:
                bit[x, y] = bit[y, x] = 1 << (len(bit) // 2)

    def insert(vector):
        while vector:
            i = vector.bit_length()
            if i not in basis:
                basis[i] = vector
                break
            vector ^= basis[i]

    for x, neighbors in adj.items():
        # For each pair of ends XOR one reference path with every other
        # path of length one or two. Pairwise differences span the same space.
        ref = {y: bit[x, y] for y in neighbors}
        for y in neighbors:
            for z in adj[y]:
                if x < z:
                    path = bit[x, y] ^ bit[y, z]
                    insert(path ^ ref.setdefault(z, path))
    short = len(basis)
    rank = len(bit)//2 - len(adj) + len(circles)
    assert rank - short == (len(circles) if period > 4 else 0)
    for ring in circles:
        vector = 0
        for x, y in pairwise(ring):
            vector ^= bit[x, y]
        insert(vector)
    assert len(basis) == rank
    return short, rank


def direct_spectrum(adj, d):
    """Extend only paths with the required distances to every earlier vertex."""
    def extend(path, length):
        j = len(path)
        if j == length:
            return True
        for x in adj[path[-1]]:
            if x > path[0] and all(d[x][y] == min(j-i, length-j+i) for i, y in enumerate(path)):
                if extend(path + [x], length):
                    return True
        return False

    diameter = max(max(row.values()) for row in d.values())
    return tuple(k for k in range(3, 2*diameter+2)
                 if any(max(d[x].values()) >= k//2 and extend([x], k) for x in adj))


def spectrum(tree, adj, d):
    lengths = tree.spectrum()
    assert lengths == direct_spectrum(adj, d)

    def check(walk, length):
        ring = list(walk)
        assert ring[0] == ring[-1] and len(ring) == length+1
        for i, x in enumerate(ring):
            assert all(d[x][y] == min(k, length-k) for k, y in enumerate(ring[i:]))

    # Maximum disjoint supports found from the actual neighboring states.
    width = 0
    for x, neighbors in adj.items():
        sizes = {0: 0}
        for y in neighbors:
            support = sum(1 << i for i in range(len(tree.lengths)) if x[i] != y[i])
            if support:
                for mask, size in list(sizes.items()):
                    if not mask & support:
                        sizes[mask | support] = max(sizes.get(mask | support, 0), size + 1)
        width = max(width, max(sizes.values()))
    assert len(tree._packing()[1]) == width
    if tree.cables:
        check(tree.flat_circle(3), 3)
    for length in range(4, 2*(width+tree.cables)+1, 2):
        check(tree.flat_circle(length), length)
    for j in range(1 + (tree.cables if tree.period % 2 == 0 else 0)):
        check(tree.circle(next(iter(adj)), cables=j), tree.period+2*j)


def compare(tree, adj, *, enumerate_cycles=False):
    """Distances include disconnected pairs. Check every pair on every proposed cycle."""
    groups = defaultdict(set)
    for x in adj:
        groups[tree.locate(x).component].add(x)
    assert len(groups) == tree.components
    d = {x: distances(adj, x) for x in adj}
    if enumerate_cycles:
        spectrum(tree, adj, d)
    for group in groups.values():
        assert all(d[x].keys() == group for x in group)
    unreachable = 0
    for x, y in combinations_with_replacement(adj, 2):
        answer = tree.shortest(x, y)
        assert (None if answer is None else answer.distance) == d[x].get(y)
        unreachable += answer is None
    circles = {}
    for x in adj:
        y = max(d[x], key=lambda t: (d[x][t], t))
        walk = list(tree.walk(x, y))
        assert walk[0] == x and walk[-1] == y and len(walk) == d[x][y] + 1
        assert all(b in adj[a] for a, b in pairwise(walk))
        ring = list(tree.circle(x))
        w = tree.period
        assert ring[0] == ring[-1] == x and len(set(ring)) == w == len(ring) - 1
        for i, a in enumerate(ring):
            for j, b in enumerate(ring[i:], i):
                assert d[a][b] == min(j-i, w-j+i)
        circles[tree.locate(x).component] = ring
    short, rank = cycles(adj, circles.values(), tree.period)
    return unreachable, short, rank


def compatible(tables, joins, cables=0):
    for x in product(*(range(len(t)) for t in tables)):
        if all(w[tables[u][x[u]][i]] == tables[v][x[v]][j]
               for v, (u, i, j, w) in enumerate(joins, 1)):
            for c in product(range(4), repeat=cables):
                yield x + c


def abstract(tables, joins, cables):
    # Direct finite product, using visible labels only. No rank data.
    adj = {x: set() for x in compatible(tables, joins, cables)}
    for x, y in combinations(adj, 2):
        if any((x[v]-y[v]) % len(t) not in (0, 1, len(t)-1) for v, t in enumerate(tables)):
            continue
        changes = sum(a != b for a, b in zip(x, y, strict=True))
        crossed = sum(tables[u][x[u]][i] != tables[u][y[u]][i] for u, i, _, _ in joins)
        if changes == crossed + 1:
            adj[x].add(y)
            adj[y].add(x)
    return adj


def clock(n, *rates):
    return tuple(tuple((t*3*r//n + i) % 3 for i, r in enumerate(rates)) for t in range(n))


def mixed():
    cases = [([clock(n)], (), c) for n, c in [(3, 0), (4, 0), (5, 2)]]
    for i, wire in enumerate(permutations(ID)):
        cases.append(([clock(6, 2, 1), clock(8, 2, 1), clock(4, 1)],
                      ((0, 0, 0, wire), (i % 2, 1, 0, (1, 0, 2))), int(i == 0)))
    cases.append(([clock(9, 2, 3), clock(6, 2), clock(9, 3)],
                  ((0, 0, 0, ID), (0, 1, 0, (0, 2, 1))), 0))
    rng = Random(37201)
    for _ in range(24):
        tables = []
        for _ in range(3):
            n = rng.randint(3, 10)
            cols = []
            for _ in range(2):
                ticks = rng.sample(range(n), 3*rng.randint(1, n//3))
                offset = rng.randrange(3)
                cols.append([(offset + sum(i < t for i in ticks)) % 3 for t in range(n)])
            tables.append(tuple(zip(*cols)))
        joins = [(0, 0, 0, rng.sample(ID, 3)), (rng.randrange(2), 1, 0, rng.sample(ID, 3))]
        cases.append((tables, joins, 0))
    total = failed = states = 0
    for tables, joins, cables in cases:
        tree = ClockTree(tables, joins, cables)
        adj = abstract(tables, joins, cables)
        failed += compare(tree, adj, enumerate_cycles=True)[0]
        states += len(adj)
        total += len(adj)*(len(adj)+1)//2
    print(f"Mixed: {len(cases)} systems, {states} states, {total} pairs, {failed} unreachable")


def wrapped():
    # Simultaneous private moves in an r-cube. A three-edge return
    # between opposite corners spoils a naive isometric 2r-cycle.
    for r in range(4, 7):
        tables = [[(i,)*r for i in range(3)]] + [clock(4, 1)]*r
        joins = [(0, i, 0, ID) for i in range(r)]
        tree = ClockTree(tables, joins)
        adj = abstract(tables, joins, 0)
        d = {x: distances(adj, x) for x in adj}
        assert d[(0,)*(r+1)][(0,) + (1,)*r] == 3
        spectrum(tree, adj, d)
        ring = list(tree.flat_circle(2*r))
        assert all(d[ring[i]][ring[i+r]] == r for i in range(r))
    tables = [clock(6)]
    adj = abstract(tables, (), 2)
    spectrum(ClockTree(tables, (), 2), adj, {x: distances(adj, x) for x in adj})
    print("Exact length sets and packings: 34 mixed systems, 3 wrapped cubes (dimensions 4-6), C6 x K4 x K4")


def determinant(rows, cols):
    if not rows:
        return 1
    return sum((-1)**i * rows[0][j] * determinant(rows[1:], cols[:i]+cols[i+1:])
               for i, j in enumerate(cols) if rows[0][j])


def minors(tree, matrix):
    """Independent determinantal divisors, not the level-merge algorithm."""
    cols = tuple(range(len(matrix)+1))
    factors, prev = [], 1
    for k in range(1, len(cols)):
        divisor = gcd(*(determinant(rs, cs) for rs in combinations(matrix, k)
                        for cs in combinations(cols, k)))
        assert divisor and divisor % prev == 0
        m, prev = divisor // prev, divisor
        p = 2
        while m > 1:
            q = 1
            while m % p == 0:
                m //= p
                q *= p
            if q > 1:
                factors.append(q)
            p += 1
    assert tree.components == prev and tree.elementary_divisors() == tuple(sorted(factors))
    h = [(-1)**i * determinant(matrix, cols[:i]+cols[i+1:]) for i in cols]
    assert tree.turns == tuple(k // (prev if h[0] > 0 else -prev) for k in h)
    assert tree.period == (sum(abs(h[i])*tree.lengths[i] for i in cols)
                           - 3*sum(abs(h[i]*row[i]) for i, row in enumerate(matrix, 1))) // prev


def small_trees(n, incoming=X):
    """Reserve X at the root; any tree can be rooted at a leaf. Only winding affects the group."""
    def branch(port, size, offset):
        if not size:
            yield ()
            return
        for j in (X, Y):  # X and Z have equal winding
            for tail in small_trees(size, j):
                yield ((0, port, j, ID),) + tuple((u+offset, a, b, w) for u, a, b, w in tail)

    for k in range(n):
        for left in branch(Z, k, 1):
            for right in branch(Y if incoming == X else X, n-1-k, k+1):
                yield left + right


def groups():
    # Construct from the raw signed coefficients, not the solver's dial data.
    rng = Random(537)
    for trial in range(120):
        n = 2 + trial % 6
        rates = [[] for _ in range(n)]
        joins, matrix = [], []
        for v in range(1, n):
            u = rng.randrange(v)
            a, b = rng.randint(1, 12), rng.randint(1, 12)
            sign = rng.choice((-1, 1))
            joins.append((u, len(rates[u]), 0, (0, sign % 3, -sign % 3)))
            rates[u].append(a)
            rates[v].append(b)
            row = [0]*n
            row[u], row[v] = a*sign, -b
            matrix.append(row)
        minors(ClockTree([clock(3*max(r), *r) for r in rates], joins), matrix)
    first, count = {}, 0
    for n in range(1, 8):
        for edges in small_trees(n):
            first.setdefault(Rotors(edges).elementary_divisors(), n)
            count += 1
    profiles, predicted = 0, {}
    for d in range(7):
        for exps in combinations_with_replacement(range(1, 9), d):
            tree = Rotors(realize(reversed(exps)))
            orders = tuple(2**k for k in exps)
            assert tree.elementary_divisors() == orders and tree.components == prod(orders)
            size = len(tree.lengths)
            bound = max((t-1 + sum(min(t-1, k) + 2*(k >= t) for k in exps)
                         for t in range(1, max(exps, default=0)+1)), default=1)
            assert size == bound <= max(1, 2*sum(exps))
            if size <= 7:
                predicted[orders] = size
                matrix = []
                for v, (u, i, j, _) in enumerate(tree.joins, 1):
                    row = [0]*size
                    row[u], row[v] = 1 + (i == Y), -1 - (j == Y)
                    matrix.append(row)
                minors(tree, matrix)
            profiles += 1
    assert first == predicted
    print(f"Groups: 120 signed matrices through 6 x 7, {profiles} optimal profiles including trivial")
    print(f"Minimum sizes: {count} ordered rotor trees through 7 vertices, {len(first)} groups")


BRANCH = ((0, Y, Y, (1, 0, 2)), (0, X, Y, (2, 1, 0)), (0, Z, X, (1, 2, 0)))


def physical(name, joins):
    tree = Rotors(joins, core=True)
    n = len(tree.lengths)
    graph, cuts = tree.render()
    vertices(graph, 28*n + 2)
    wires = {(v*tree.block + a, v*tree.block + b) for v in range(n) for a, b in DOUBLER.wires}
    table = {x: tree.render(x)[0] for x in compatible([RING]*n, joins)}
    matchings, adj, lengths = census(graph, wires, table)
    assert len(table) == 12*4**(n-1) and matchings == 27*9**(n-1) and max(lengths) <= 14
    for x, edges in table.items():
        for cut, (u, i, _, _) in zip(cuts, joins, strict=True):
            assert omitted(edges, cut) == RING[x[u]][i]
    unreachable, short, rank = compare(tree, adj, enumerate_cycles=n <= 2)
    if joins == free(n):
        assert tree.period == 9*2**n-6
    if n % 2 == 0 and joins == reflected(n//2):
        assert tree.period == 15*2**(n//2)-12
    if joins == free(n) or (n % 2 == 0 and joins == reflected(n//2)):
        assert all(max(distances(adj, x).values()) == tree.period//2 for x in adj)
    print(f"{name}: {matchings} matchings, {len(table)} tours, {sum(lengths.values())} exchanges,"
          f" factors {tree.elementary_divisors()}, {unreachable} unreachable pairs,"
          f" period {tree.period}, short/total rank {short}/{rank}")
    if joins == BRANCH:
        expanded = Rotors(joins)
        graph, _ = expanded.render()
        vertices(graph, 100*n+2)
        x = next(iter(adj))
        d = distances(adj, x)
        y = max(d, key=lambda t: (d[t], t))
        s, t = x + (0,)*expanded.cables, y + (1, 2, 3)*(expanded.cables//3)
        route = [expanded.render(v)[0] for v in expanded.walk(s, t)]
        assert len(route) == d[y] + expanded.cables + 1
        assert all(r <= graph and parts(r) == [100*n+2] for r in route)
        assert all(parts(a ^ b) == [len(a ^ b)] and len(a ^ b) <= 14 for a, b in pairwise(route))
        print(f"Expanded branch: {100*n+2} vertices, {len(route)-1} moves including all 48 cables")


def longest():
    lengths = []
    for m in range(1, 4):
        for joins in (free(m), reflected(m)):
            tree = Rotors(joins)
            n = len(tree.lengths)
            graph, _ = tree.render()
            start = (0,)*n + (3, 2, 1, 0)*(3*n)
            d = tree.period//2 + tree.cables
            expected = {3, *range(4, 26*n+1, 2), *range(tree.period, 2*d+1, 2)}
            assert tree.spectrum() == tuple(sorted(expected))
            for h, route in ((13*n, tree.flat_circle(26*n)), (d, tree.circle(start, cables=tree.cables))):
                ring = list(route)
                assert ring[0] == ring[-1] and len(ring) == 2*h+1
                # Every shorter arc lies on a half-circle between some antipodal pair.
                assert all(tree.shortest(ring[i], ring[i+h]).distance == h for i in range(h))
                tours = [tree.render(x)[0] for x in ring]
                assert len(set(tours)) == 2*h and all(t <= graph and parts(t) == [100*n+2] for t in tours)
                for a, b in pairwise(tours):
                    assert 0 < len(a ^ b) <= 14 and parts(a ^ b) == [len(a ^ b)]
            lengths.append((26*n, 2*d))
    print(f"Longest (flat, winding), free/facing for m=1,2,3: {lengths}")


def replay():
    path = HERE / "circle-5.json"
    text = path.read_bytes()
    assert text == (json.dumps(witness(5), separators=(",", ":")) + "\n").encode()
    data = json.loads(text)
    edges = list(map(tuple, data["edges"]))
    assert edges == sorted(set(edges)) and vertices(edges, 502) == set(range(502))

    def decode(ids):
        assert len(set(ids)) == len(ids) and all(0 <= j < len(edges) for j in ids)
        return frozenset(edges[j] for j in ids)

    assert len(data["cuts"]) == 4
    for i, cut in enumerate(data["cuts"], 1):
        assert len(cut) == 3 and decode(cut) == {e for e in edges if e[0] <= 100*i < e[1]}
    seen, flips, lengths = set(), Counter(), Counter()
    start = current = decode(data["start"])
    goal = decode(data["goal"])
    for i, ids in enumerate(data["moves"]):
        assert parts(current) == [502] and current not in seen and (current == goal) == (i == 141)
        seen.add(current)
        move = decode(ids)
        assert parts(move) == [len(move)] and 0 < len(move) <= 14
        flips.update(ids)
        lengths[len(move)] += 1
        current ^= move
    assert current == start and len(seen) == 282 and max(lengths) == 14
    for i, cut in enumerate(data["cuts"], 1):
        assert all(flips[j] == 2**(i+1) for j in cut)
    a, b = map(decode, data["shortcut"])
    assert parts(a) == parts(b) == [6] and parts(start ^ goal) == [6, 6]
    assert start ^ a == goal ^ b and parts(start ^ a) == [32, 470]
    print(f"{path.name}: 502 vertices, 282 distinct tours, lengths {sorted(lengths.items())},"
          " antipodes at 0/141, shortcut 32 + 470")


def large():
    n = 512
    chain = Rotors(free(n))
    s, t = antipodes(n)
    d = chain.shortest(s, t).distance
    assert 2*d == chain.period == 9*2**n-6 and chain.components == 1
    lengths = chain.spectrum()
    assert lengths[13*n-1:13*n+1] == (26*n, 2*d) and lengths[-1] == 2*d+24*n
    mirror = Rotors(reflected(n))
    assert mirror.period == 15*2**n-12 and mirror.elementary_divisors() == (2**n,)
    x = (0,)*(2*n + mirror.cables)
    y = (0,)*(n-2) + (1, 6) + x[n:]
    assert mirror.shortest(x, y) is None
    print(f"512 rotors: antipodal distance {d}")
    print("1024 facing rotors: 2^512 components, unreachable pair; neither route expanded")


def invalid():
    pair = Rotors(free(2), core=True)
    for attempt in (
        lambda: ClockTree([], []),
        lambda: ClockTree([clock(2)], []),
        lambda: ClockTree([[(0,), (), (2,)]], []),
        lambda: ClockTree([[(0,), (1,), (2,), (1,)]], []),
        lambda: ClockTree([clock(3, 0)], []),
        lambda: ClockTree([RING]*2, [(1, X, Y, ID)]),
        lambda: ClockTree([RING]*2, [(0, X, Y, (1, 1, 2))]),
        lambda: ClockTree([RING]*3, [(0, X, Y, ID), (1, Y, X, ID)]),
        lambda: realize((1, 0)),
        lambda: pair.shortest((0, 4), (0, 0)),
        lambda: pair.locate((12, 0)),
        lambda: ClockTree([RING], [], 1).locate((1, 4)),
        lambda: list(Rotors(reflected(1), core=True).walk((0, 0), (0, 6))),
        lambda: list(ClockTree([clock(3)], [], 1).circle((0, 1), cables=1)),
        lambda: list(pair.flat_circle(3)),
        lambda: list(pair.flat_circle(6)),
    ):
        try:
            attempt()
        except ValueError:
            continue
        raise AssertionError("expected invalid input or unavailable route")


if __name__ == "__main__":
    invalid()
    mixed()
    wrapped()
    groups()
    for m in range(1, 4):
        physical(f"Free {m}", free(m))
    for m in range(1, 3):
        physical(f"Facing {m}", reflected(m))
    physical("Two independent bits", realize((1, 1)))
    physical("Reversed branch", BRANCH)
    longest()
    replay()
    large()
