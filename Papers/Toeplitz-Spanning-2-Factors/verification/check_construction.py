"""Reproduce the article's arithmetic construction over exact integers."""
from collections import Counter
from functools import lru_cache
from math import gcd

from check_thresholds import data, threshold


@lru_cache(None)
def distance(a, b, d, parity):
    """The two candidates bracketing the continuous minimum."""
    m = a + b
    h0 = pow(a, -1, m) * d % m
    if h0 % 2 != parity:
        h0 += m
    low = h0 + 2 * m * ((-d - b * h0) // (2 * m * b))
    vals = []
    for h in (low, low + 2 * m):
        s, rem = divmod(2 * d + (b - a) * h, m)
        assert rem == 0 and s % 2 == h % 2 == parity
        vals.append(max(abs(h), abs(s)))
    return min(vals)


def construct(a, b, n):
    m = a + b
    end = n - m
    bottom, top = data(a, b, n % m)
    pins = {u: bottom[u % m] for u in range(-m, 0)}
    pins.update({u: top[u % m] for u in range(end, n)})
    attachments = [(u + step, p) for u, p in pins.items()
                   for step in (-b, -a, a, b) if 0 <= u + step < end]
    assert len(attachments) == 2 * m
    for z in {z for z, _ in attachments}:
        # Independently check the article's parity-distance formula.
        queue = [(z, 0)]
        seen = {queue[0]: 0}
        for u, e in queue:
            for step in (-b, -a, a, b):
                v = u + step
                node = (v, 1 - e)
                if 0 <= v < end and node not in seen:
                    seen[node] = 1 + seen[u, e]
                    queue.append(node)
        assert len(seen) == 2 * end
        assert all(d == distance(a, b, u - z, e) for (u, e), d in seen.items())

    def raw(u, sign):
        if u in pins:
            return sign * pins[u]
        return min(sign * (-1 if parity == 0 else 1) * pin
                   + 2 * (1 + distance(a, b, u - z, parity))
                   for z, pin in attachments for parity in (0, 1))

    def rounded(u):
        center4 = -bottom[u % m]
        # Eight times X(u)-k after antisymmetrizing the extension.
        y = 2 * center4 + raw(u, 1) - raw(u, -1)
        val, rem = divmod(y, 8)
        if rem > 4 or (rem == 4 and 2 * center4 > y):
            val += 1
        return 4 * val - center4

    F = {u: rounded(u) for u in range(-m, n)}
    assert all(F[u] == p for u, p in pins.items())
    weights = {}
    for x in range(-m, end):
        for delta in (a, b):
            y = x + delta
            if y < 0:
                continue
            edge = (y, x + m)
            signed_sum = (-1 if delta == a else 1) * (F[x] + F[y])
            assert signed_sum in (-2, 2) and edge not in weights
            weights[edge] = (2 + signed_sum) // 4
    assert set(weights) == {(u, u + d) for d in (a, b) for u in range(n - d)}
    degree = Counter(v for e, w in weights.items() if w for v in e)
    assert set(degree) == set(range(n)) and set(degree.values()) == {2}
    return sorted(e for e, w in weights.items() if w)
    return sorted(e for e, w in weights.items() if w)


if __name__ == '__main__':
    count = 0
    for b in range(2, 10):
        for a in range(1, b):
            m = a + b
            if gcd(a, b) != 1 or m % 2 == 0:
                continue
            th = [threshold(a, b, r) for r in range(m)]
            for n in range(2 * m, max(th) + m + 1):
                if n >= th[n % m]:
                    construct(a, b, n)
                    count += 1
    print(f'Exact arithmetic constructions and parity-distance cross-checks passed: {count} feasible graphs.')
