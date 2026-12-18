"""CNF to bipartite graphs of maximum degree three. Literals are signed integers."""
from dataclasses import dataclass
from itertools import pairwise, permutations

Edges = frozenset[tuple[int, int]]


def edge(u, v):
    return (u, v) if u < v else (v, u)


def path(base, vertices):
    return frozenset(edge(base + u, base + v) for u, v in pairwise(vertices))


@dataclass
class Assembly:
    edges: Edges
    connectors: Edges
    variables: list[tuple[Edges, Edges]]
    blocks: list[tuple[Edges, ...]]
    pads: list[tuple[Edges, Edges]]

    def factor(self, bits, *, dirty=False):
        """Realize even a nonsolution, using the first path in every cable block."""
        if len(bits) != len(self.variables) or not set(bits) <= {0, 1}:
            raise ValueError("expected one bit per variable")
        selected = set(self.connectors)
        for choices, bit in zip(self.variables, bits):
            selected.update(choices[bit])
        for block in self.blocks:
            selected.update(block[0])
        for pad in self.pads:
            selected.update(pad[int(dirty)])
        return frozenset(selected)


def build(clauses, *, depth=1, pads=0, marker=None):
    """Build G_depth; depth zero uses degree-two wires. A marker costs one cycle at zero."""
    if not clauses or not all(clauses):
        raise ValueError("need a nonempty list of nonempty clauses")
    if depth < 0 or pads < 0 or (not depth and pads):
        raise ValueError("depth and padding must be nonnegative; padding requires positive depth")
    names = {abs(lit) for clause in clauses for lit in clause}
    if names != set(range(1, len(names) + 1)):
        raise ValueError("variables must be numbered consecutively from 1")
    if marker is not None and marker not in names:
        raise ValueError("the marker must name an existing variable")
    occurrences = [[] for _ in names]
    wires = []
    size = 0

    def box(literal):
        nonlocal size
        # Offsets 0,2 are the main and side inputs; 1,3 are their outputs.
        a = size
        size += 4
        straight = [(a, a + 1), (a + 2, a + 3)]
        cross = [(a, a + 3), (a + 2, a + 1)]
        colors = (straight, cross) if literal > 0 else (cross, straight)
        occurrences[abs(literal) - 1].append(colors)
        return a

    backbone = []
    for clause in clauses:
        front = [box(lit) for lit in clause]
        back = [box(lit) for lit in clause]
        backbone.extend(front)
        for i, (a, b) in enumerate(zip(front, back)):
            wires.append((b + 1, back[i - 1]))
            wires.append((a + 3, b + 2))
            wires.append((b + 3, front[(i + 1) % len(front)] + 2))
    if marker is not None:
        mark = box(marker)
        backbone.append(mark)
        wires.append((mark + 3, mark + 2))
    wires.extend((a + 1, b) for a, b in pairwise(backbone + backbone[:1]))

    variables = []
    for boxes in occurrences:
        # Use opposite colors at successive boxes. Each original matching is
        # cut at most once, even when its box has a predecessor and a successor.
        for first, second in pairwise(boxes):
            a, b = first[0].pop()
            c, d = second[1].pop()
            u, v = size, size + 1
            size += 2
            first[0].extend([(a, v), (u, b)])
            second[1].extend([(c, v), (u, d)])
            wires.append((v, u))
        variables.append(tuple(frozenset(edge(a, b) for box in boxes for a, b in box[color])
                               for color in (0, 1)))

    edges = {e for choices in variables for matching in choices for e in matching}
    connectors = set()
    blocks, padding = [], []
    for i, (source, sink) in enumerate(wires):
        if depth == 0:
            connectors.update(path(0, (source, size, size + 1, sink)))
            size += 2
            continue
        for _ in range(depth):
            connectors.add(edge(source, size))
            edges.update(edge(size + a, size + b) for a in (0, 2, 4) for b in (1, 3, 5)
                         if (a, b) != (0, 1))
            blocks.append(tuple(path(size, (0, a, b, c, d, 1))
                                for a, c in permutations((3, 5))
                                for b, d in permutations((2, 4))))
            source = size + 1
            size += 6
        if i == 0:
            for _ in range(pads):
                connectors.add(edge(source, size))
                edges.update((size + a, size + b) for a in range(8) for b in range(a + 1, 8)
                             if (a ^ b) in (1, 2, 4) and (a, b) != (0, 1))
                clean = path(size, (0, 2, 6, 4, 5, 7, 3, 1))
                dirty = path(size, (0, 2, 3, 1)) | path(size, (4, 5, 7, 6, 4))
                padding.append((clean, dirty))
                source = size + 1
                size += 8
        connectors.add(edge(source, sink))
    return Assembly(frozenset(edges | connectors), frozenset(connectors), variables, blocks, padding)


def _gate(clauses, start, required, copies=1):
    u, v = len(start) + 1, len(start) + 2
    clauses.extend([(-u, v)] * copies)
    clauses.extend((u, -v, lit) for lit in required)
    return clauses, start + (0, 0), start + (1, 1)


def guarded_peak(clauses, start, target):
    """Put both endpoints over start, charging target errors once per occurrence."""
    names = [abs(lit) for clause in clauses for lit in clause]
    if len(start) != len(target) or set(names) != set(range(1, len(start) + 1)):
        raise ValueError("expected one bit per occurring variable at each endpoint")
    if not (set(start) | set(target)) <= {0, 1}:
        raise ValueError("expected bit strings")
    required = (i if target[i - 1] else -i for i in names)
    return _gate(list(clauses), start, required, copies=len(clauses))


def ladder(h):
    """The exponential path formula and its two endpoints."""
    if h < 1:
        raise ValueError("need at least one level")
    clauses = []
    for i in range(h):
        a, b, c, d = range(4 * i + 1, 4 * i + 5)
        clauses.extend([(a, -b), (b, -c), (c, -d)])
        if i:
            clauses.extend([(a, -(a - 4)), (-d, -(a - 4)), (-b, c, d - 4)])
    return _gate(clauses, (0,) * (4 * h), (4 * h,))


def guarded_word(q, arcs, start, target):
    """The guarded H-word formula on alphabet range(q), and the two bit strings."""
    arcs = set(arcs)
    if not start or len(start) != len(target):
        raise ValueError("need words of equal positive length")
    for word in (start, target):
        if not set(word) <= set(range(q)) or not set(pairwise(word)) <= arcs:
            raise ValueError("not an H-word")
    clauses, bits = [], []
    for i, (s, t) in enumerate(zip(start, target)):
        letters = tuple(range(i * (q + 1) + 1, (i + 1) * (q + 1)))
        flag = (i + 1) * (q + 1)
        clauses.append(letters)
        if i + 1 < len(start):
            clauses.extend((-x, -(flag + b + 1)) for a, x in enumerate(letters)
                           for b in range(q) if (a, b) not in arcs)
        if i:
            clauses.append((-flag, flag - (q + 1)))
        clauses.extend((-flag, -x) for a, x in enumerate(letters) if a != t)
        bits.extend(int(a == s) for a in range(q))
        bits.append(0)
    return _gate(clauses, tuple(bits), (len(bits),))
