"""Physical three-port assemblies and an edge-only isometric cycle witness."""

from collections import Counter
import json
from pathlib import Path
import sys

from clocks import ClockTree

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Exponential-Seam-Traces"))
from chain import DOUBLER, RING, join

ID = (0, 1, 2)
X, Z, Y = range(3)
PORTS = (DOUBLER.port(1), (DOUBLER.centre(1, 0), tuple(a[-2] for a in DOUBLER.legs(1))),
         DOUBLER.port(0))


def free(m):
    if m < 1:
        raise ValueError("a chain needs at least one rotor")
    return tuple((u, Y, X, ID) for u in range(m - 1))


def reflected(m):
    return (free(m) + ((m-1, Y, Y, ID),)
            + tuple((u, X, Y, ID) for u in range(m, 2*m - 1)))


def realize(exponents):
    """Minimum rotor tree with obstruction group the direct sum of Z/(2**h)."""
    exponents = tuple(exponents)
    if not exponents:
        return ()
    if any(type(h) is not int or h < 1 for h in exponents):
        raise ValueError("positive integer exponents required")
    counts = Counter(exponents)
    top = max(counts)
    # For threshold t, longer arms supply sum(max(h-t, 0)) extra ports.
    base = active = excess = 0
    for t in range(top, 0, -1):
        active += counts[t]
        base = max(base, t - 1 + active - excess)
        excess += active

    # The base leaves one port at each capacity 1..top-1; the rest have
    # capacity top. Attach longest first, saving new side ports for later.
    edges = list(free(top))
    edges.extend((u, Z, X, ID) for u in range(top - 1, base - 1))
    slots = [[] for _ in range(top + 1)]
    for u in range(1, top - 1):
        slots[u].append((u, Z))
    if top > 1:
        slots[top - 1].append((base - 1, Z))
    slots[top].extend((u, Y) for u in range(top - 1, base))
    ready = []
    for h in range(top, 0, -1):
        ready.extend(slots[h])
        for _ in range(counts[h]):
            u, port = ready.pop()
            edges.append((u, port, Y, ID))
            for t in range(h - 1, 0, -1):
                slots[t].append((len(edges), Z))
                edges.append((len(edges), X, Y, ID))
    return tuple(edges)


class Rotors(ClockTree):
    """Render a tree on physical rotors, or on cores with compulsory wires."""

    def __init__(self, joins, *, core=False):
        self.joins = tuple(joins)
        self.core = core
        self.block = DOUBLER.order + (0 if core else 6 * len(DOUBLER.wires))
        n = len(self.joins) + 1
        super().__init__([RING] * n, self.joins, cables=0 if core else n * len(DOUBLER.wires))

    def render(self, state=None):
        """Cubic host if state is omitted; otherwise its selected physical edges."""
        if state is not None:
            self.locate(state)
        cuts = []
        for v in range(len(self.lengths)):
            row = None if state is None else RING[state[v]]
            if self.core:
                part = DOUBLER.switches(row).union(DOUBLER.wires)
            else:
                width = len(DOUBLER.wires)
                off = len(self.lengths) + width * v
                part = DOUBLER.render(row, None if state is None else state[off:off+width])
            if not v:
                graph = part
                continue
            u, i, j, wire = self.joins[v-1]
            a, left = PORTS[i]
            b, right = PORTS[j]
            upper = (a + self.block*u, tuple(x + self.block*u for x in left))
            lower = (b, tuple(right[k] for k in wire))
            graph, cut = join(graph, part, upper, lower, self.block*v)
            cuts.append(cut)
        return graph, cuts


def antipodes(m):
    start = (4, 8) * (m // 2) + (4,) * (m % 2) + (0,) * (12*m)
    return start, (10, *start[1:])


def witness(m):
    tree = Rotors(free(m))
    graph, cuts = tree.render()
    names = {v: i for i, v in enumerate(sorted({v for e in graph for v in e}))}
    edges = sorted(graph)
    index = {e: i for i, e in enumerate(edges)}

    def ids(selected):
        return sorted(map(index.__getitem__, selected))

    start, goal = antipodes(m)
    tours = (tree.render(s)[0] for s in tree.circle(start))
    first = prev = next(tours)
    moves = []
    for tour in tours:
        moves.append(ids(prev ^ tour))
        prev = tour
    middle = DOUBLER.switches((2, 1, 2))
    return {
        "edges": [[names[a], names[b]] for a, b in edges],
        "cuts": [[index[e] for e in cut] for cut in cuts],
        "start": ids(first),
        "goal": ids(tree.render(goal)[0]),
        "moves": moves,
        "shortcut": [ids(DOUBLER.switches(RING[i]) ^ middle) for i in (4, 10)],
    }


if __name__ == "__main__":
    print(json.dumps(witness(5), separators=(",", ":")))
