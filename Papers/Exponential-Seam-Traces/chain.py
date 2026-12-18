"""Build the two cubic families and emit a balanced, edge-by-edge witness."""

import argparse
import json
from dataclasses import dataclass
from itertools import pairwise, permutations

Edge = tuple[int, int]
Edges = frozenset[Edge]


def edge(u, v):
    return (min(u, v), max(u, v))


@dataclass(frozen=True)
class Piece:
    # Vertices B_i=2*i, A_i=2*i+1; the two centres of each theta come last.
    arms: tuple[tuple[int, int, int], ...]
    wiring: tuple[int, ...]
    binary: int = 0

    @property
    def order(self):
        return 2 * (len(self.wiring) + len(self.arms))

    def centre(self, j, side):
        return 2 * (len(self.wiring) + j) + side

    def legs(self, j):
        k = sum(map(sum, self.arms[:j]))
        for r in self.arms[j]:
            yield (self.centre(j, 1), *range(2 * k, 2 * (k + r)), self.centre(j, 0))
            k += r

    def port(self, side):
        j = 0 if side else len(self.arms) - 1
        return self.centre(j, side), tuple(p[1 if side else -2] for p in self.legs(j))

    def switches(self, values=None):
        """All options, or just the selected options for the given coordinates."""
        selected = set()
        for j in range(len(self.arms)):
            for t, path in enumerate(self.legs(j)):
                for i, e in enumerate(pairwise(path)):
                    if values is None or i % 2 == (t == values[j]):
                        selected.add(edge(*e))
        for j in range(self.binary):
            k = sum(map(sum, self.arms)) + 3 * j
            for b in range(2):
                if values is None or b == values[len(self.arms) + j]:
                    selected.update(edge(2 * (k + i), 2 * (k + (i + b) % 3) + 1)
                                    for i in range(3))
        return frozenset(selected)

    @property
    def wires(self):
        return [edge(2 * i, 2 * j + 1) for i, j in enumerate(self.wiring)]

    def render(self, values=None, choices=None):
        """Replace every wire by K3,3 minus one edge, with two connectors."""
        result = set(self.switches(values))
        if choices is None:
            choices = [0] * len(self.wiring)
        if len(choices) != len(self.wiring) or any(i not in range(4) for i in choices):
            raise ValueError("one path index per cable required")
        for i, j in enumerate(self.wiring):
            s = self.order + 6 * i
            result.update([edge(2 * i, s + 1), edge(s, 2 * j + 1)])
            block = CABLE if values is None else PATHS[choices[i]]
            result.update((s + u, s + v) for u, v in block)
        return frozenset(result)


CABLE = frozenset(edge(i, j) for i in (0, 2, 4) for j in (1, 3, 5) if (i, j) != (0, 1))
PATHS = tuple(frozenset(edge(u, v) for u, v in pairwise((0, a, b, c, d, 1)))
              for a, c in permutations((3, 5)) for b, d in permutations((2, 4)))
DRIVER = Piece(((1, 1, 1),), (8, 4, 3, 7, 0, 6, 1, 2, 5), 2)
DOUBLER = Piece(((2, 1, 1), (1, 1, 2), (1, 2, 1)), (11, 5, 4, 6, 2, 3, 9, 0, 1, 7, 8, 10))
START = ((0, 0, 0), (1, 0, 0), (1, 1, 0), (2, 1, 0), (2, 1, 1), (0, 1, 1))
RING = tuple((x, (x + a) % 3, (2 * x + b) % 3)
             for x in range(3) for a, b in [(0, 0), (0, 1), (1, 1), (1, 2)])


def coordinates(state):
    """Read the driver index and one offset 0..3 per doubler."""
    if not state or state[0] not in range(6) or any(s not in range(4) for s in state[1:]):
        raise ValueError("expected a driver state and zero or more offsets")
    row = START[state[0]]
    yield row
    signal = row[0]
    for s in state[1:]:
        row = RING[4 * signal + s]
        yield row
        signal = row[2]


def heights(state):
    pos = [state[0]]
    ranks = [(state[0] + 1) // 2]
    for s in state[1:]:
        pos.append(3 * ranks[-1] + s)
        ranks.append(2 * ranks[-1] + (s + 1) // 2)
    return pos, ranks


def join(left, right, port, incoming, shift):
    """Delete the two ports and match their neighbours in the given order."""
    u, a = port
    v, b = incoming
    glued = {e for e in left if u not in e}
    glued.update((i + shift, j + shift) for i, j in right if v not in (i, j))
    cut = tuple(edge(i, j + shift) for i, j in zip(a, b, strict=True))
    for i, j, e in zip(a, b, cut, strict=True):
        if (edge(i, u) in left) != (edge(j, v) in right):
            raise ValueError("incompatible seam")
        if edge(i, u) in left:
            glued.add(e)
    return frozenset(glued), cut


def chain(h, state=None, *, core=False, choices=None):
    """Return edges, ordered three-edge cuts and the last output port.

    An omitted state builds the host. Tours use path index 0 by default.
    Deleted ports leave gaps in the vertex numbering.
    """
    if h < 0 or (state is not None and len(state) != h + 1):
        raise ValueError("wrong chain height")
    if choices is not None and (core or state is None or len(choices) != 9 + 12 * h):
        raise ValueError("path choices belong to the expanded tour, one per cable")
    rows = list(coordinates(state)) if state is not None else [None] * (h + 1)
    cuts = []
    for i, row in enumerate(rows):
        p = DOUBLER if i else DRIVER
        if choices is None:
            paths = None
        else:
            paths, choices = choices[:len(p.wiring)], choices[len(p.wiring):]
        part = p.switches(row).union(p.wires) if core else p.render(row, paths)
        if i:
            graph, cut = join(graph, part, output, p.port(1), shift)
            cuts.append(cut)
        else:
            graph, shift = part, 0
        v, ns = p.port(0)
        output = (v + shift, tuple(x + shift for x in ns))
        shift += p.order + (0 if core else 6 * len(p.wiring))
    return graph, cuts, output


def marked(h):
    return (0,) * (h + 1), (5,) + (0,) * h


def mirror(h, pair=None, *, core=False):
    """Join two outputs, reversing the right copy's bipartition by an odd shift."""
    x, y = (None, None) if pair is None else pair
    left, _, port = chain(h, x, core=core)
    right, _, incoming = chain(h, y, core=core)
    shift = (20 + 30 * h if core else 74 + 102 * h) + 1
    return join(left, right, port, incoming, shift)


def tapped(h, state=None):
    """Host, or a left tour extended by one representative per cut label.

    The right port is vertex 3 of the first driver cable. Its four path
    choices omit labels 2, 1, 0, 0 in neighbour order (0, 2, 4).
    """
    left, _, output = chain(h, state)
    if state is None:
        right = chain(h)[0]
    else:
        omitted = heights(state)[1][-1] % 3
        right = chain(h, marked(h)[0], choices=(2 - omitted,) + (0,) * (8 + 12*h))[0]
    s = DRIVER.order
    return join(left, right, output, (s+3, (s, s+2, s+4)), 74 + 102*h)


def route(x, y):
    """Geodesic with fixed cables; each carry waits for the appropriate endpoint."""
    if len(x) != len(y) or not x:
        raise ValueError("expected two states of the same nonempty chain")
    if len(x) == 1:
        direction = 1 if x[0] <= y[0] else -1
        for u in range(x[0], y[0] + direction, direction):
            yield (u,)
        return
    yield x
    s = x[-1]
    for left, right in pairwise(route(x[:-1], y[:-1])):
        change = heights(right)[1][-1] - heights(left)[1][-1]
        if change:
            end = 3 if change > 0 else 0
            while s != end:
                s += change
                yield left + (s,)
            s = 3 - end
        yield right + (s,)
    while s != y[-1]:
        s += 1 if s < y[-1] else -1
        yield y[:-1] + (s,)


def diagonal(h):
    """Walk both copies of the marked route, synchronizing only at the cut."""
    x, y = marked(h)
    yield x, x
    for a, b in pairwise(route(x, y)):
        if heights(a)[1][-1] == heights(b)[1][-1]:
            yield b, a
        yield b, b


def witness(h, *, tap=False):
    """Zero-based edge IDs, dense vertices, one symmetric difference per move."""
    if tap:
        graph, cut = tapped(h)
        steps = (tapped(h, x)[0] for x in route(*marked(h)))
    else:
        graph, cut = mirror(h)
        steps = (mirror(h, pair)[0] for pair in diagonal(h))
    edges = sorted(graph)
    ids = {e: i for i, e in enumerate(edges)}
    name = {v: i for i, v in enumerate(sorted({v for e in graph for v in e}))}
    first = prev = next(steps)
    moves = []
    for tour in steps:
        moves.append(sorted(map(ids.__getitem__, prev ^ tour)))
        prev = tour
    data = {
        "height": h,
        "shore_size": len(name) // 2,
        "edges": [[name[a], name[b]] for a, b in edges],
        "cut": [ids[e] for e in cut],
        "start": sorted(map(ids.__getitem__, first)),
        "goal": sorted(map(ids.__getitem__, prev)),
        "moves": moves,
    }
    if tap:
        flip = DRIVER.switches(START[0]) ^ DRIVER.switches((0, 1, 0))
        data["shortcut"] = [sorted(map(ids.__getitem__, d)) for d in (flip, first ^ flip ^ prev)]
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tap", action="store_true", help="attach to the right cable instead of the output")
    print(json.dumps(witness(3, tap=parser.parse_args().tap), separators=(",", ":")))
