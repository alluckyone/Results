"""Theorem 40: 3b + (b mod 2a) is a gap order of T_n(a,b) whenever b > 2a and b is not +-1 mod 2a.

Run from this directory:
    python3 -B classes.py            # check both halves of the proof, print classes.log
    python3 -B classes.py --lean     # print ../ClassGaps.lean

Write b = 2am + r with m >= 1, 2 <= r <= 2a - 2, gcd(a, r) = 1, n = 3b + r and L = a + b.

Obstruction (Theorem 13).  Along x -> x + a (mod L) the residues form a columns: column x < a is
x, x + a, ... below L, and from its top the cycle continues at column tau(x) = (x - rho) mod a, where
rho = b mod a.  The window is the top entry of the column before x_0, the columns x_0, ..., x_{K-1}
and column x_K up to its first entry >= s = n - 2L.  `window` chooses x_0 and K exactly as in the
README proof; `check_window` checks it as a residue certificate (Theorem 12), and that it is tight.

2-factor.  `two_factor` builds the cycles of the README proof on Theorem 1's ladders (residues of
the column x mod b modulo a) and inserts each deficient ladder's corner pair into the ladder whose
top column is b - a + s; `check_two_factor` checks it edge by edge.  `lean_edges` evaluates the
edge indicators `A40c` and `B40c` of ../ClassTwoFactors.lean, and `main` checks that they are exactly
the edges of these cycles.
"""
import sys
from math import gcd


def params(a, m, r):
    b = 2 * a * m + r
    return b, a + b, 3 * b + r


def classes(a):
    return [r for r in range(2, 2 * a - 1) if gcd(a, r) == 1]


def window(a, m, r):
    """The window of the proof as a list of residues (odd places form R, even places N)."""
    b, L, n = params(a, m, r)
    rho = b % a
    s = n - 2 * L
    tau = lambda x: (x - rho) % a
    col = lambda x: list(range(x, L, a))
    if r < a:   # odd columns are x >= r; x_0 < r with floor((x_0 + a)/r) even
        odd = lambda x: x >= r
        x0 = next(x for x in range(r) if ((x + a) // r) % 2 == 0)
    else:       # d = r - a; odd columns are x < d; x_1 = x_0 - d < min(d, a - d) with an odd run
        d = r - a
        odd = lambda x: x < d
        def run(x1):
            t = 0
            while x1 + t * (a - d) < d:
                t += 1
            return t
        x0 = next(x1 + d for x1 in range(min(d, a - d)) if run(x1) % 2 == 1)
    xs = [x0]
    while True:                       # x_1, ..., x_{K+1}: stop after the first even column
        xs.append(tau(xs[-1]))
        if not odd(xs[-1]) and len(xs) > 1:
            break
    K = len(xs) - 2
    assert not odd(xs[0]) and sum(odd(x) for x in xs[1:K + 1]) % 2 == 1 and not odd(xs[K + 1])
    prev = next(x for x in range(a) if tau(x) == x0)
    W = [col(prev)[-1]]
    for x in xs[:K]:
        W += col(x)
    last = col(xs[K])
    first_high = next(i for i, v in enumerate(last) if v >= s)
    W += last[:first_high + 1]
    assert K + 2 <= a and len({prev, *xs[:K + 1]}) == K + 2
    return W


def check_window(a, m, r, W):
    """Theorem 12's hypotheses for R = odd places, N = even places; returns |P| - |M|."""
    b, L, n = params(a, m, r)
    R, N = set(W[1::2]), set(W[0::2])
    assert len(W) % 2 == 1 and len(set(W)) == len(W) < L and all(0 <= v < L for v in W)
    for v in R:
        assert (v + a) % L in N and (v + b) % L in N
    mult = lambda v: len(range(v, n, L))
    gain = sum(mult(v) for v in R) - sum(mult(v) for v in N)
    assert gain >= 0
    return gain


def two_factor(a, m, r):
    """The cycles of the README proof, as lists of vertices."""
    b, L, n = params(a, m, r)
    small = r < a
    d = r if small else r - a

    def snake(c, start):              # rows 1, 2 of columns c[start:], ending at row 1
        out = []
        for j in range(start, len(c)):
            out += [(1, c[j]), (2, c[j])] if (j - start) % 2 == 0 else [(2, c[j]), (1, c[j])]
        return out

    cyc = {}
    deficient = []
    for s in range(a):
        c = list(range(s, b, a))
        k = len(c)
        if (s < d) == small:           # corner (2, c_0) goes to a detour; k odd
            assert k % 2 == 1 and k >= 3
            cy = [(0, c[j]) for j in range(k - 1, -1, -1)] + [(1, c[0])] + snake(c, 1)
            deficient.append(s)
        elif small:                    # full 3 x k, k even
            assert k % 2 == 0 and k >= 2
            cy = [(0, c[j]) for j in range(k - 1, -1, -1)] + snake(c, 0)
        else:                          # 3 x k plus row 3 at c_0, c_1; k even
            assert k % 2 == 0 and k >= 4
            cy = [(0, c[0]), (1, c[0]), (2, c[0]), (3, c[0]), (3, c[1]), (2, c[1]), (1, c[1])]
            cy += snake(c, 2) + [(0, c[j]) for j in range(k - 1, 0, -1)]
        assert cy[-2:] == [(2, c[-1]), (1, c[-1])] or cy.index((2, c[-1])) + 1 == cy.index((1, c[-1]))
        cyc[s] = cy
    for s in deficient:                # insert (2, s), (3, s) between (2, t) and (1, t)
        t = b - a + s
        cy = cyc[t % a]
        i = cy.index((2, t))
        assert cy[(i + 1) % len(cy)] == (1, t)
        cy[i + 1:i + 1] = [(3, s), (2, s)]
    return [[row * b + col for row, col in cy] for cy in cyc.values()]


def check_two_factor(a, m, r, cycles):
    b, L, n = params(a, m, r)
    assert sorted(v for cy in cycles for v in cy) == list(range(n))
    for cy in cycles:
        assert len(cy) >= 4
        for u, v in zip(cy, cy[1:] + cy[:1]):
            assert abs(u - v) in (a, b)


def lean_edges(a, m, r):
    """The edges of ClassTwoFactors.lean: A40c (a-edges) and B40c (b-edges) at row i, ladder s, height p."""
    b, L, n = params(a, m, r)
    D = lambda s: (r < a and s < r) or (a < r and r - a <= s)
    Q = lambda s: a < r and s < r - a

    def A(i, s, p):
        j = a * p + s
        top = b <= j + a
        ins = top and D(j + a - b)
        return ((i == 0 and not top)
                or (i == 1 and ((not top and ((D(s) and p % 2 == 0) or (not D(s) and p % 2 == 1)))
                                or ins))
                or (i == 2 and ((not top and ((D(s) and p % 2 == 1)
                                              or (not D(s) and p % 2 == 0 and (p >= 2 or not Q(s)))))
                                or ins))
                or (i == 3 and Q(s) and p == 0))

    def B(i, s, p):
        j = a * p + s
        top = b <= j + a
        ins = top and D(j + a - b)
        return ((i == 0 and (p == 0 or top))
                or (i == 1 and (not D(s) or p >= 1) and not ins)
                or (i == 2 and ((Q(s) and p <= 1) or (D(s) and p == 0))))

    edges = set()
    for x in range(n):
        i, j = divmod(x, b)
        p, s = divmod(j, a)
        if A(i, s, p):
            edges.add((x, x + a))
        if B(i, s, p):
            edges.add((x, x + b))
    return edges


def cycle_edges(cycles):
    return {(min(u, v), max(u, v)) for cy in cycles for u, v in zip(cy, cy[1:] + cy[:1])}


def main(amax=30, mmax=4):
    print("Theorem 40: n = 3b + r, b = 2am + r, 2 <= r <= 2a-2, gcd(a, r) = 1")
    total = 0
    for a in range(3, amax + 1):
        for r in classes(a):
            for m in range(1, mmax + 1):
                W = window(a, m, r)
                assert check_window(a, m, r, W) == 0
                cycles = two_factor(a, m, r)
                check_two_factor(a, m, r, cycles)
                assert cycle_edges(cycles) == lean_edges(a, m, r)
                total += 1
    print(f"a <= {amax}, m <= {mmax}: {total} cases; every window is a tight residue certificate "
          f"and every 2-factor is valid and equals the edge sets of ClassTwoFactors.lean")
    print("examples (a, b, n, |window|):")
    for a, r, m in [(3, 2, 1), (3, 4, 1), (4, 3, 1), (5, 2, 1), (5, 3, 1), (5, 7, 1), (5, 8, 1),
                    (7, 2, 2), (7, 12, 2), (11, 2, 1), (11, 20, 1)]:
        b, L, n = params(a, m, r)
        print(f"  T_{n}({a},{b}): window of {len(window(a, m, r))} residues, "
              f"{len(two_factor(a, m, r))} cycles")


def lean(amax=7, mmax=2):
    out = ["-- Generated by classes/classes.py --lean; do not edit.", "import Residues", "",
           "set_option maxRecDepth 8192", "", "namespace TwoJump", ""]
    names = []
    for a in range(3, amax + 1):
        for r in classes(a):
            for m in range(1, mmax + 1):
                b, L, n = params(a, m, r)
                W = window(a, m, r)
                R, N = sorted(set(W[1::2])), sorted(set(W[0::2]))
                u = next(v for v in range(L) if v not in R and v not in N)
                name = f"class_gap_{a}_{r}_{m}"
                names.append((name, a, b, n))
                proofs = " ".join(["(by decide)"] * 10)
                out.append(f"/-- `T_{n}({a},{b})`: `b = 2am + {r}` with `m = {m}`. -/\n"
                           f"theorem {name} : ¬ Hamiltonian {a} {b} {n} :=\n"
                           f"  not_hamiltonian_of_residues {a} {b} {n} (fun v => {R}.elem v) "
                           f"(fun v => {N}.elem v) {R[0]} {u}\n    {proofs}\n")
    stmt = " ∧\n    ".join(f"¬ Hamiltonian {a} {b} {n}" for _, a, b, n in names)
    out.append(f"/-- All {len(names)} instances of Theorem 40 with `a ≤ {amax}`, `m ≤ {mmax}`. -/\n"
               f"theorem class_gaps :\n    {stmt} :=\n  ⟨{', '.join(nm for nm, *_ in names)}⟩\n")
    out.append("end TwoJump\n\n#print axioms TwoJump.class_gaps")
    print("\n".join(out))


if __name__ == "__main__":
    if "--lean" in sys.argv:
        lean()
    else:
        main()
