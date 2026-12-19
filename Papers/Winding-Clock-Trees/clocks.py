"""Components, exact distances and isometric cycles on trees of labelled clocks."""

from itertools import pairwise
from math import gcd
from typing import NamedTuple


def _index(x, n):
    return type(x) is int and 0 <= x < n


def _dial(column):
    """One lifted period, including the first sample of the next period."""
    if any(not _index(x, 3) for x in column):
        raise ValueError("port labels must be 0, 1 or 2")
    r = [column[0]]
    for a, b in pairwise(column + column[:1]):
        if (b - a) % 3 == 2:
            raise ValueError("a forward tick cannot decrease a port")
        r.append(r[-1] + (a != b))
    if r[-1] == r[0]:
        raise ValueError("zero-winding port")
    return tuple(r)


class _Seam(NamedTuple):
    parent: int
    upper: tuple[int, ...]  # already translated into the child's label names
    lower: tuple[int, ...]

    @property
    def a(self):
        return (self.upper[-1] - self.upper[0]) // 3

    @property
    def b(self):
        return (self.lower[-1] - self.lower[0]) // 3


def _normal(seams, defects):
    """Reduce x + D k to canonical digits, with all shifts k + Z h."""
    digits, index = [], 1
    base, step = [0], [1]
    root, stride = [0], [1]

    def current(v):
        # The root parameterizes both the prefix at insertion and today's
        # prefix. Read the current coefficients without rewriting old rows.
        k = base[v] + step[v] * ((root[-1] - root[v]) // stride[v])
        h = step[v] * (stride[-1] // stride[v])
        return k, h

    for e, x in zip(seams, defects, strict=True):
        k, h = current(e.parent)
        c, m = x + e.a * k, e.a * h
        d = gcd(m, e.b)
        r, q = c % d, e.b // d
        # c + m*j - b*k_child = r. All j are j0 modulo q.
        j0 = (r - c) // d * pow(m // d, -1, q) % q
        digits.append(r)
        index *= d
        base.append((c + m * j0 - r) // e.b)
        step.append(m // d)
        root.append(root[-1] + stride[-1] * j0)
        stride.append(stride[-1] * q)
    shifts, turns = zip(*(current(v) for v in range(len(base))))
    return tuple(digits), shifts, turns, index


def _minimum(gaps, slopes):
    """An integer minimizer of sum |gap + slope*j|, with a nonzero root slope."""
    events = []
    for c, h in zip(gaps, slopes, strict=True):
        if h:
            q = abs(h)
            b, r = divmod(-c if h > 0 else c, q)
            # Split a fractional breakpoint between its two integer neighbors.
            events.append((b, q - r))
            if r:
                events.append((b + 1, r))
    remaining = sum(w for _, w in events)
    for j, weight in sorted(events):
        remaining -= 2 * weight
        if remaining <= 0:
            return j
    raise ArithmeticError("missing root breakpoint")


class Position(NamedTuple):
    component: tuple[int, ...]
    shifts: tuple[int, ...]
    coords: tuple[int, ...]


class Plan(NamedTuple):
    distance: int
    target: tuple[int, ...]  # lifted clock times from the unshifted start


class ClockTree:
    """One row of visible labels per phase. For child v=1,2,... give
    (earlier parent, parent port, child port, parent-to-child permutation).
    A state lists phases, then one choice in 0..3 per independent cable.
    """

    def __init__(self, tables, joins, cables=0):
        if not tables or len(joins) != len(tables) - 1 or type(cables) is not int or cables < 0:
            raise ValueError("expected a nonempty tree and a nonnegative cable count")
        self.lengths = tuple(map(len, tables))
        self.cables = cables
        ports = []
        for table in tables:
            if len(table) < 3:
                raise ValueError("a simple cycle needs at least three phases")
            ports.append(tuple(_dial(col) for col in zip(*table, strict=True)))
        used, edges = set(), []
        for v, (u, i, j, wire) in enumerate(joins, 1):
            if not _index(u, v) or not _index(i, len(ports[u])) or not _index(j, len(ports[v])):
                raise ValueError(f"invalid parent or port at child {v}")
            if (u, i) in used:
                raise ValueError(f"reused port {u}:{i}")
            used.update(((u, i), (v, j)))
            if len(wire) != 3 or not all(_index(x, 3) for x in wire) or len(set(wire)) != 3:
                raise ValueError("wiring must permute 0, 1, 2")
            sign = 1 if (wire[1] - wire[0]) % 3 == 1 else -1
            edges.append(_Seam(u, tuple(sign * t + wire[0] for t in ports[u][i]), ports[v][j]))
        self.seams = tuple(edges)
        _, _, self.turns, self.components = _normal(edges, [0] * len(edges))
        widths = (self.lengths[0], *(self.lengths[v] - 3 * e.b for v, e in enumerate(edges, 1)))
        self.slopes = tuple(h * width for h, width in zip(self.turns, widths, strict=True))
        self.period = sum(map(abs, self.slopes))

    def elementary_divisors(self):
        """Orders of the nontrivial prime-power summands of the defect group."""
        remaining = self.components
        factors = []
        # Every prime here divides a child winding, at most L/3 in an
        # explicit table. Never trial-divide up to the size of the group.
        for p in range(2, max(self.lengths) // 3 + 1):
            if remaining == 1:
                break
            if remaining % p:
                continue

            def valuation(x):
                a = 0
                while x % p == 0:
                    x //= p
                    a += 1
                return a

            parent = list(range(len(self.lengths)))

            def find(x):
                while x != parent[x]:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            birth = list(map(valuation, self.turns))
            edges = sorted((birth[v] + valuation(e.b), e.parent, v)
                           for v, e in enumerate(self.seams, 1))
            for level, u, v in edges:
                i, j = find(u), find(v)
                if birth[i] > birth[j]:
                    i, j = j, i
                parent[j] = i
                if level > birth[j]:
                    factors.append(p ** (level - birth[j]))
            while remaining % p == 0:
                remaining //= p
        return tuple(sorted(factors))

    def locate(self, state):
        n = len(self.lengths)
        if (len(state) != n + self.cables
                or any(not _index(state[v], length) for v, length in enumerate(self.lengths))
                or any(not _index(c, 4) for c in state[n:])):
            raise ValueError("invalid clock phase, cable value or state length")
        defects = []
        for v, e in enumerate(self.seams, 1):
            x, r = divmod(e.upper[state[e.parent]] - e.lower[state[v]], 3)
            if r:
                raise ValueError(f"incompatible labels at child {v}")
            defects.append(x)
        digits, k, _, _ = _normal(self.seams, defects)
        z = [state[0] + self.lengths[0] * k[0]]
        for v, e in enumerate(self.seams, 1):
            z.append(state[v] - e.lower[state[v]] + (self.lengths[v] - 3 * e.b) * k[v])
        return Position(digits, k, tuple(z))

    def shortest(self, start, goal):
        """Return None precisely for different components; never expand the route."""
        x, y = self.locate(start), self.locate(goal)
        if x.component != y.component:
            return None
        n = len(self.lengths)
        gaps = [y.coords[v] - x.coords[v] for v in range(n)]
        j = _minimum(gaps, self.slopes)
        cost = sum(abs(gaps[v] + j * self.slopes[v]) for v in range(n))
        cost += sum(a != b for a, b in zip(start[n:], goal[n:], strict=True))
        target = tuple(goal[v] + self.lengths[v] * (y.shifts[v] - x.shifts[v] + j * self.turns[v])
                       for v in range(n))
        return Plan(cost, target)

    def _route(self, start, target):
        """Join decreasing moves one child at a time, keeping only a single move."""
        n = len(self.lengths)
        t = list(start[:n])
        yield tuple(start)

        def crosses(v, port):
            if t[v] == target[v]:
                return False
            i = (t[v] - (t[v] > target[v])) % self.lengths[v]
            return port[i] != port[i + 1]

        while any(a != b for a, b in zip(t, target, strict=True)):
            move = {0} if t[0] != target[0] else set()
            for v, e in enumerate(self.seams, 1):
                if e.parent in move and crosses(e.parent, e.upper):
                    if crosses(v, e.lower):
                        move.add(v)
                    else:
                        move = {v}  # child must take a private step first
                elif not move and t[v] != target[v]:
                    move = {v}
            for v in move:
                t[v] += 1 if t[v] < target[v] else -1
            yield tuple(t[v] % self.lengths[v] for v in range(n)) + tuple(start[n:])

    def walk(self, start, goal):
        """Stream a shortest walk, including both endpoints."""
        plan = self.shortest(start, goal)
        if plan is None:
            raise ValueError("endpoints in different components")
        yield from self._route(start, plan.target)
        n = len(self.lengths)
        for i in range(n, n + self.cables):
            if start[i] != goal[i]:
                yield tuple(goal[:i+1]) + tuple(start[i+1:])

    def circle(self, start, *, cables=0):
        """Stream a winding-one isometric cycle, with the closing copy of start.

        For an even period, the first `cables` choices can each change twice.
        """
        self.locate(start)
        if not _index(cables, self.cables + 1) or (cables and self.period % 2):
            raise ValueError("cable pairs require an even period and enough cables")
        target = tuple(start[v] + length * self.turns[v] for v, length in enumerate(self.lengths))
        if not cables:
            yield from self._route(start, target)
            return
        n = len(self.lengths)
        choices = list(start[n:])
        for i, state in enumerate(self._route(start, target)):
            if i in (0, self.period // 2):
                for j in range(cables):
                    yield state[:n] + tuple(choices)
                    choices[j] ^= 1
            yield state[:n] + tuple(choices)

    def _packing(self):
        """Find a maximum set of simultaneously available disjoint phase moves."""
        # A row is a stay or tick. Its score counts ticking vertices minus
        # changing seams, hence connected blocks in the active forest.
        scores = [{(a, (a + j) % size): int(j != 0) for a in range(size) for j in (0, 1, -1)}
                  for size in self.lengths]
        choices = {}

        def labels(port, pair):
            a, b = pair
            return port[a] % 3, port[b] % 3

        for v in range(len(scores)-1, 0, -1):
            e = self.seams[v-1]
            best = {}
            for pair, score in scores[v].items():
                key = labels(e.lower, pair)
                if key not in best or score > best[key][0]:
                    best[key] = score, pair
            choices[v] = best
            # Positive winding makes all nine ordered label pairs available.
            for pair in scores[e.parent]:
                key = labels(e.upper, pair)
                scores[e.parent][pair] += best[key][0] - (key[0] != key[1])

        pairs = [max(scores[0], key=scores[0].get)]
        top = [0]
        for v, e in enumerate(self.seams, 1):
            key = labels(e.upper, pairs[e.parent])
            pairs.append(choices[v][key][1])
            top.append(top[e.parent] if key[0] != key[1] else v)
        blocks = {}
        for v, (a, b) in enumerate(pairs):
            if a != b:
                blocks.setdefault(top[v], []).append(v)
        return pairs, list(blocks.values())

    def spectrum(self):
        """Sorted distinct isometric cycle lengths, over all components."""
        _, blocks = self._packing()
        lengths = set(range(4, 2 * (len(blocks) + self.cables) + 1, 2))
        if self.cables:
            lengths.add(3)
        pairs = self.cables if self.period % 2 == 0 else 0
        lengths.update(self.period + 2*j for j in range(pairs + 1))
        return tuple(sorted(lengths))

    def flat_circle(self, length):
        """Stream a zero-winding isometric cycle somewhere in the tree product."""
        pairs, blocks = self._packing()
        n = len(pairs)
        state = [a for a, _ in pairs] + [0]*self.cables
        if type(length) is int and length == 3 and self.cables:
            for choice in (0, 1, 2, 0):
                state[n] = choice
                yield tuple(state)
            return
        if (type(length) is not int or length % 2
                or not 4 <= length <= 2 * (len(blocks) + self.cables)):
            raise ValueError("unavailable zero-winding cycle length")
        half = length // 2
        moves = blocks[:half]
        for i, block in enumerate(moves):
            # Alternate directions relative to the period. The topmost
            # tick is the block's only changing residual coordinate.
            v = block[0]
            a, b = pairs[v]
            forward = (b - a) % self.lengths[v] == 1
            if (forward == (self.turns[v] > 0)) != (i % 2 == 0):
                for u in block:
                    state[u] = pairs[u][1]
        for j in range(half - len(moves)):
            moves.append([n + j])
            pairs.append((0, 1))
        yield tuple(state)
        for block in moves * 2:
            for u in block:
                a, b = pairs[u]
                state[u] = b if state[u] == a else a
            yield tuple(state)
