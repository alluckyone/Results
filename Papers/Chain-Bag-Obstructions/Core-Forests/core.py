"""Recognize chain bags when the vertices of degree >= 3 span a biclique."""
from collections import defaultdict


def components(vertices, edges):
    """Return component labels and adjacency, or None for a cycle."""
    adj = {v: set() for v in vertices}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    labels = {}
    for root in adj:
        if root in labels:
            continue
        labels[root] = root
        stack = [(root, None)]
        while stack:
            x, parent = stack.pop()
            for y in adj[x] - {parent}:
                if y in labels:
                    return None
                labels[y] = root
                stack.append((y, x))
    return labels, adj


def cuts(adj, sites, owners, patch):
    """Each hull edge gives a split of the links in this patch."""
    result = []
    for u in adj:
        for v in adj[u]:
            if u >= v:
                continue
            seen = {u}
            stack = [u]
            while stack:
                x = stack.pop()
                for y in adj[x] - seen:
                    if (x, y) != (u, v):
                        seen.add(y)
                        stack.append(y)
            left = {i for i, x in enumerate(sites) if x in seen}
            if left and len(left) < len(sites):
                if owners.setdefault((u, v), patch) != patch:
                    return None
                result.append(left if 0 not in left else set(range(len(sites))) - left)
    return result


def port_test(x_ports, y_ports, x_edges, y_edges, links):
    """Classify two simple side graphs with arbitrary links between shores."""
    X = components(x_ports, x_edges)
    Y = components(y_ports, y_edges)
    if X is None or Y is None:
        return "side cycle"
    patches = defaultdict(list)
    for x, y in links:
        patches[X[0][x], Y[0][y]].append((x, y))
    quotient = [((0, a), (1, b)) for a, b in patches]
    if components({v for pair in quotient for v in pair}, quotient) is None:
        return "quotient cycle"
    x_owner, y_owner = {}, {}
    for patch, pairs in patches.items():
        xs, ys = zip(*pairs)
        A = cuts(X[1], xs, x_owner, patch)
        B = cuts(Y[1], ys, y_owner, patch)
        if A is None or B is None:
            return "shared hull edge"
        if any(a & b and a - b and b - a for a in A for b in B):
            return "crossing cuts"
    return "chain bags"


def classify(rows, n):
    """Read row masks, column zero low. Return the verdict or a failure type."""
    if n < 0 or any(r < 0 or r >= 1 << n for r in rows):
        raise ValueError("invalid matrix dimensions or row mask")
    m = len(rows)
    adj = {v: set() for v in range(m + n)}
    for i, row in enumerate(rows):
        for j in range(n):
            if row >> j & 1:
                adj[i].add(m + j)
                adj[m + j].add(i)
    X = {v for v in adj if v >= m and len(adj[v]) >= 3}
    Y = {v for v in adj if v < m and len(adj[v]) >= 3}
    if any(not X <= adj[y] for y in Y):
        raise ValueError("the high-degree core is not complete bipartite")
    if not X or not Y:
        # On the small-degree shore, distinct degree-two neighbourhoods
        # encode a simple graph. Its cycles are exactly the long holes.
        other = range(m) if not X else range(m, m + n)
        small = range(m, m + n) if not X else range(m)
        pairs = {tuple(sorted(adj[i])) for i in small if len(adj[i]) == 2}
        return "chain bags" if components(other, pairs) is not None else "side cycle"

    outside = set(adj) - X - Y
    x_edges, y_edges, links = set(), set(), set()
    while outside:
        v = outside.pop()
        part = {v}
        stack = [v]
        while stack:
            for w in adj[stack.pop()] & outside:
                part.add(w)
                outside.remove(w)
                stack.append(w)
        ends = [w for u in part for w in adj[u] - part]
        if not ends:
            if len(part) >= 6 and all(len(adj[u]) == 2 for u in part):
                return "peripheral hole"
            continue
        if len(ends) == 1:
            continue
        a, b = sorted(ends)
        if a == b:
            if len(part) > 3:
                return "peripheral hole"
        elif a in Y and b in X:
            if len(part) != 2:
                return "peripheral hole"
            links.add((b, a))
        else:
            if len(part) != 1:
                return "peripheral hole"
            (x_edges if a in X else y_edges).add((a, b))
    return port_test(X, Y, x_edges, y_edges, sorted(links))
