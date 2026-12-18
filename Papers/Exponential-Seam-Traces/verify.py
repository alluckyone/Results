"""Independent matching, circuit and shortest path checks. Python 3.10+, no packages."""

import json
import sys
from collections import Counter, defaultdict, deque
from itertools import combinations, pairwise, product
from pathlib import Path

from chain import (CABLE, DOUBLER, DRIVER, PATHS, RING, START, chain, diagonal,
                   edge, heights, join, marked, mirror, route, tapped, witness)

HERE = Path(__file__).resolve().parent
from matching import connected, match

if not __debug__:
    sys.exit("Assertions must be enabled")


def vertices(graph, n):
    adj = defaultdict(set)
    for a, b in graph:
        assert a < b
        adj[a].add(b)
        adj[b].add(a)
    assert len(graph) == 3 * n // 2 and len(adj) == n and all(len(row) == 3 for row in adj.values())
    queue = [next(iter(adj))]
    color = {queue[0]: 0}
    for a in queue:
        for b in adj[a]:
            if b not in color:
                color[b] = 1 - color[a]
                queue.append(b)
            assert color[b] != color[a]
    assert len(color) == n
    return set(color)


def parts(edges):
    """Component orders on nonisolated vertices, requiring degree exactly two."""
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(row) == 2 for row in adj.values())
    sizes = []
    while adj:
        u = next(iter(adj))
        n = 0
        while u in adj:
            a, b = adj.pop(u)
            n += 1
            u = a if a in adj else b
        sizes.append(n)
    return sorted(sizes)


def omitted(tour, cut):
    (i,) = (i for i, e in enumerate(cut) if e not in tour)
    return i


def port_edges(port):
    u, ns = port
    return tuple(edge(u, v) for v in ns)


def census(graph, wires, table):
    """Find ALL tours first, using neither the proposed states nor the gluing rule."""
    assert wires <= graph
    names = {v: i for i, v in enumerate(sorted({v for e in graph for v in e}))}
    vertices(graph, len(names))
    edges = sorted(graph - wires) + sorted(wires)
    pairs = [(names[a], names[b]) for a, b in edges]
    inc, _ = match(len(names), pairs)
    _, matchings = match(len(names), pairs[:len(edges) - len(wires)])
    full = (1 << len(edges)) - 1
    tours = set()
    count = 0
    for m in matchings:
        count += 1
        if connected(inc, full ^ m):
            tours.add(m)
    ids = {e: 1 << i for i, e in enumerate(edges)}
    masks = {i: full ^ sum(ids[e] for e in t) for i, t in table.items()}
    assert len(table) == len(tours) and set(masks.values()) == tours
    adj = {i: set() for i in table}
    lengths = Counter()
    for i, j in combinations(table, 2):
        diff = masks[i] ^ masks[j]
        if connected(inc, diff):
            adj[i].add(j)
            adj[j].add(i)
            lengths[diff.bit_count()] += 1
    return count, adj, lengths


def check_cables():
    edges = sorted(CABLE)
    active = set()
    tally = Counter()
    for k in range(1 << len(edges)):
        inside = frozenset(e for i, e in enumerate(edges) if k >> i & 1)
        deg = Counter(v for e in inside for v in e)
        for l, r in product(range(2), repeat=2):
            if [deg[i] for i in range(6)] == [2-l, 2-r, 2, 2, 2, 2]:
                tally[l, r] += 1
                if l:
                    assert parts(inside | {(0, 1)}) == [6]
                    active.add(inside)
                else:
                    assert parts(inside) == [6]
    assert tally == {(0, 0): 2, (1, 1): 4} and active == set(PATHS)
    assert all(parts(a ^ b) in ([4], [6]) for a, b in combinations(active, 2))
    print("Cable: 1024 patterns, 2 inactive cycles, 4 active paths, all 6 exchanges")


def check_device(p, seq):
    graph = p.switches().union(p.wires)
    vertices(graph, p.order)
    table = {i: p.switches(q).union(p.wires) for i, q in enumerate(seq)}
    count, adj, lengths = census(graph, set(p.wires), table)
    assert count == (12 if p == DRIVER else 27)
    for i, row in enumerate(seq):
        assert omitted(table[i], port_edges(p.port(0))) == row[0 if p == DRIVER else 2]
        if p == DOUBLER:
            assert omitted(table[i], port_edges(p.port(1))) == row[0]
        assert adj[i] == {j for j in table if abs(i-j) == 1 or (p == DOUBLER and abs(i-j) == 11)}
    if p == DOUBLER:
        def changes(k):
            return [(b[k]-a[k]) % 3 for a, b in pairwise(seq + seq[:1]) if b[k] != a[k]]
        assert changes(0) == [1]*3 and changes(2) == [1]*6
        for i, ns in adj.items():
            for j in ns:
                dx, _, dy = ((b-a+1) % 3 - 1 for a, b in zip(seq[i], seq[j], strict=True))
                assert dy == 2*dx + (j%4+1)//2 - (i%4+1)//2
    # Expand each wire in turn. Its connectors are not marked compulsory.
    for w, old in enumerate(p.wires):
        rest = set(p.wires) - {old}
        lo = p.order + 6*w

        def block(q=None, k=0):
            choices = [0]*len(p.wires)
            choices[w] = k
            return {e for e in p.render(q, choices) if any(lo <= v < lo+6 for v in e)}

        single = (graph - {old}) | block()
        expected = {(i, k): (t - {old}) | block(seq[i], k)
                    for i, t in table.items() for k in range(4)}
        _, actual, _ = census(single, rest, expected)
        for (i, k), ns in actual.items():
            assert ns == {(j, k) for j in adj[i]} | {(i, a) for a in range(4) if a != k}
    print(f"Core {p.order}: {count} matchings, {len(table)} tours, {sum(lengths.values())} exchanges;"
          f" all {len(p.wires)} single-cable expansions agree")


def distances(adj, start, label=None):
    """Unit BFS, or 0/1 BFS on the observed physical cut changes."""
    result = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for y in adj[x]:
            cost = int(label is None or label[x] != label[y])
            d = result[x] + cost
            if y not in result or d < result[y]:
                result[y] = d
                (queue.append if cost else queue.appendleft)(y)
    return result


def l1(x, y):
    return sum(abs(a-b) for a, b in zip(x, y, strict=True))


def toggles(j, rank):
    return (2*rank + (j+1) % 3) // 3


def check_edges(adj, table, cut, rank):
    """Use only membership of the single observed edge for each 0/1 search."""
    for j, e in enumerate(cut):
        present = {x: e in t for x, t in table.items()}
        cost = {x: toggles(j, r) for x, r in rank.items()}
        for x in table:
            assert distances(adj, x, present) == {
                y: abs(cost[x]-cost[y]) for y in distances(adj, x)}


def core_wires(h):
    wires = set(DRIVER.wires)
    for j in range(h):
        s = DRIVER.order + j * DOUBLER.order
        wires.update((a+s, b+s) for a, b in DOUBLER.wires)
    return wires


def lattice(points):
    for x, y in combinations(points, 2):
        assert tuple(map(min, x, y)) in points
        assert tuple(map(max, x, y)) in points


def check_chain(h):
    graph, cuts, port = chain(h, core=True)
    vertices(graph, 20 + 28*h)
    states = list(product(range(6), *([range(4)]*h)))
    table = {i: chain(h, i, core=True)[0] for i in states}
    count, adj, lengths = census(graph, core_wires(h), table)
    assert count == 12 * 9**h and max(lengths) <= 14
    pos = {i: tuple(heights(i)[0]) for i in states}
    ranks = {i: heights(i)[1] for i in states}
    assert len(set(pos.values())) == len(states)
    lattice(set(pos.values()))
    labels = [{i: omitted(t, cut) for i, t in table.items()} for cut in cuts + [port_edges(port)]]
    for k, cut in enumerate(cuts + [port_edges(port)]):
        check_edges(adj, table, cut, {i: r[k] for i, r in ranks.items()})
    for i in states:
        assert [col[i] for col in labels] == [r % 3 for r in ranks[i]]
    last = {i: r[-1] for i, r in ranks.items()}
    span = 5*2**h-2
    assert set(last.values()) == set(range(span+1))
    assert {(last[i], last[j]) for i in states for j in adj[i] if last[i] != last[j]} == {
        (r, r+s) for r in range(span+1) for s in (-1, 1) if 0 <= r+s <= span}
    longest = 0
    for i in states:
        d = distances(adj, i)
        assert d == {j: l1(pos[i], pos[j]) for j in states}
        longest = max(longest, max(d.values()))
        for k, col in enumerate(labels):
            assert distances(adj, i, col) == {j: abs(ranks[i][k]-ranks[j][k]) for j in states}
    assert longest == 15*2**h-3*h-10
    print(f"Chain {h}: {count} matchings, {len(states)} tours, {sum(lengths.values())} exchanges,"
          f" max length {max(lengths)}, diameter {longest}, quotient {span+1}")
    return states, pos, last


def check_mirror(h, states, pos, rank):
    graph, cut = mirror(h, core=True)
    verts = vertices(graph, 38+56*h)
    shift = 21 + 30*h
    assert {e for e in graph if e[0] < shift <= e[1]} == set(cut)
    assert len([v for v in verts if v < shift]) * 2 == len(verts)
    wires = core_wires(h)
    wires |= {(a+shift, b+shift) for a, b in wires}
    table = {(a, b): mirror(h, (a, b), core=True)[0] for a, b in product(states, repeat=2)
             if rank[a] % 3 == rank[b] % 3}
    count, adj, lengths = census(graph, wires, table)
    assert max(lengths) <= 14
    label = {i: omitted(t, cut) for i, t in table.items()}
    check_edges(adj, table, cut, {i: rank[i[0]] for i in table})
    offset = {(a, b): rank[a]-rank[b] for a, b in table}
    embedding = {(a, b): pos[a] + pos[b][:-1] + (pos[b][-1]-rank[b],) for a, b in table}
    groups = defaultdict(set)
    for (a, b), delta in offset.items():
        assert label[a, b] == rank[a] % 3
        groups[delta].add(embedding[a, b])
    span = 5*2**h-2
    assert set(groups) == {3*k for k in range(-(span//3), span//3+1)}
    assert sum(map(len, groups.values())) == len(table)
    for points in groups.values():
        lattice(points)
    for a, b in table:
        d = distances(adj, (a, b))
        activity = distances(adj, (a, b), label)
        assert set(d) == {i for i in table if offset[i] == offset[a, b]}
        for x, y in d:
            assert activity[x, y] == abs(rank[x]-rank[a])
            assert d[x, y] + activity[x, y] == l1(pos[x], pos[a]) + l1(pos[y], pos[b])
            assert d[x, y] == l1(embedding[a, b], embedding[x, y])
    print(f"Mirror {h}: {count} matchings, {len(table)} tours, {sum(lengths.values())} exchanges,"
          f" max length {max(lengths)}, {len(groups)} components")


def check_tap(h, states, pos, rank):
    """Expand only the tapped cable; leave all its connectors unmarked."""
    s = 20 + 30*h
    port = (s+3, (s, s+2, s+4))
    wire = DRIVER.wires[0]

    def assemble(x=None, y=None, i=None):
        left, _, output = chain(h, x, core=True)
        right = chain(h, y, core=True)[0] - {wire}
        block = CABLE if i is None else PATHS[i]
        right |= {edge(wire[0], s+1), edge(wire[1], s)} | {(a+s, b+s) for a, b in block}
        return join(left, right, output, port, s)

    graph, cut = assemble()
    vertices(graph, 44+56*h)
    wires = core_wires(h)
    wires |= {(a+s, b+s) for a, b in wires - {wire}}
    tag = [omitted(p, port_edges((3, (0, 2, 4)))) for p in PATHS]
    assert tag == [2, 1, 0, 0]
    table = {(x, y, i): assemble(x, y, i)[0] for x, y, i in product(states, states, range(4))
             if rank[x] % 3 == tag[i]}
    count, adj, lengths = census(graph, wires, table)
    assert max(lengths) <= 14
    label = {u: omitted(t, cut) for u, t in table.items()}
    check_edges(adj, table, cut, {u: rank[u[0]] for u in table})
    for x, y, i in table:
        d = distances(adj, (x, y, i))
        activity = distances(adj, (x, y, i), label)
        assert label[x, y, i] == tag[i]
        for a, b, j in table:
            assert activity[a, b, j] == abs(rank[a]-rank[x])
            extra = int(rank[x] == rank[a] and i != j)
            assert d[a, b, j] == l1(pos[x], pos[a]) + l1(pos[y], pos[b]) + extra
    print(f"Tap {h}: {count} matchings, {len(table)} tours, {sum(lengths.values())} exchanges,"
          f" max length {max(lengths)}, connected")


def walk(graph, cuts, tours, moves, activity):
    n = 2*len(graph)//3
    first = prev = next(tours)
    assert first <= graph and parts(first) == [n]
    changes = [0]*len(cuts)
    flips = Counter()
    steps = 0
    for t in tours:
        steps += 1
        assert t <= graph and parts(t) == [n]
        delta = t ^ prev
        assert parts(delta) == [len(delta)] and 0 < len(delta) <= 14
        flips.update(delta)
        for i, cut in enumerate(cuts):
            changes[i] += omitted(t, cut) != omitted(prev, cut)
        prev = t
    assert steps == moves and changes == activity
    for cut, count in zip(cuts, changes, strict=True):
        assert omitted(first, cut) == 0
        assert all(flips[e] == toggles(j, count) for j, e in enumerate(cut))
    return first, prev


def check_physical(h):
    graph, cuts, port = chain(h)
    vertices(graph, 74 + 100*h)
    x, y = marked(h)
    first, last = walk(graph, cuts + [port_edges(port)], (chain(h, i)[0] for i in route(x, y)),
                       9*2**h-4, [3*2**i for i in range(h+1)])
    assert first == chain(h, x)[0] and last == chain(h, y)[0]
    assert parts(first ^ last) == [6, 6]
    for row in [(0, 0, 1), (0, 1, 0)]:
        flip = DRIVER.switches(START[0]) ^ DRIVER.switches(row)
        mid = first ^ flip
        assert mid <= graph and len(mid) == len(first) and len(parts(mid)) == 2
        assert parts(flip) == parts(mid ^ last) == [6]

    def farthest():
        end = (5,) + (3,)*h
        for i in route(x, end):
            yield chain(h, i)[0]
        choices = [0]*(9+12*h)
        for j in range(len(choices)):
            choices[j] = 1
            yield chain(h, end, choices=choices)[0]

    walk(graph, [port_edges(port)], farthest(), 15*2**h+9*h-1, [5*2**h-2])
    host, cut = mirror(h)
    verts = vertices(host, 146+200*h)
    split = 75 + 102*h
    assert {e for e in host if e[0] < split <= e[1]} == set(cut)
    assert sum(v < split for v in verts) == 73 + 100*h
    s, t = walk(host, [cut], (mirror(h, pair)[0] for pair in diagonal(h)),
                15*2**h-8, [3*2**h])
    assert omitted(s, cut) == omitted(t, cut) == 0 and parts(s ^ t) == [6]*4
    host, cut = tapped(h)
    verts = vertices(host, 146+200*h)
    split = 74 + 102*h
    assert {e for e in host if e[0] < split <= e[1]} == set(cut)
    assert sum(v < split for v in verts) == 73 + 100*h
    a, b = walk(host, [cut], (tapped(h, i)[0] for i in route(x, y)), 9*2**h-4, [3*2**h])
    assert omitted(a, cut) == omitted(b, cut) == 0 and a ^ b == first ^ last
    mid = a ^ DRIVER.switches(START[0]) ^ DRIVER.switches((0, 1, 0))
    assert mid <= host and parts(mid) == [24, len(verts)-24] and parts(mid ^ b) == [6]
    print(f"Expanded {h}: chain {74+100*h} vertices, {9*2**h-4} moves; balanced {len(verts)}"
          f" vertices, tap {9*2**h-4} moves, mirror {15*2**h-8} moves, {3*2**h} central changes,"
          f" {2*2**h} toggles each")


def replay(tap):
    path = HERE / ("tap-3.json" if tap else "mirror-3.json")
    text = path.read_bytes()
    assert text == (json.dumps(witness(3, tap=tap), separators=(",", ":")) + "\n").encode()
    data = json.loads(text)
    edges = list(map(tuple, data["edges"]))
    graph, size = set(edges), data["shore_size"]
    assert len(graph) == len(edges) and vertices(graph, 2*size) == set(range(2*size))

    def decode(ids):
        assert len(set(ids)) == len(ids) and all(0 <= i < len(edges) for i in ids)
        return {edges[i] for i in ids}

    cut = tuple(edges[i] for i in data["cut"])
    assert set(cut) == {e for e in graph if e[0] < size <= e[1]}

    def replayed():
        t = decode(data["start"])
        yield t
        for delta in data["moves"]:
            t = t ^ decode(delta)
            yield t

    a, b = walk(graph, [cut], replayed(), 68 if tap else 112, [24])
    assert b == decode(data["goal"]) and omitted(a, cut) == omitted(b, cut) == 0
    if tap:
        p, q = map(decode, data["shortcut"])
        assert parts(p) == parts(q) == [6] and parts(a ^ b) == [6, 6]
        assert all(v < size for _, v in a ^ b)
        assert parts(a ^ p) == [24, 2*size-24] and a ^ p == b ^ q
    print(f"{path.name}: exact regeneration and edge-only replay agree")


if __name__ == "__main__":
    check_cables()
    check_device(DRIVER, START)
    check_device(DOUBLER, RING)
    for height in range(4):
        model = check_chain(height)
        if height < 2:
            check_mirror(height, *model)
            check_tap(height, *model)
    for height in range(7):
        check_physical(height)
    replay(False)
    replay(True)
