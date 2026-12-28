"""Column shapes extracted from b45only137.py."""
def letters(q, j):
    hi, lo = q + 1, q

    def lev(i, low):
        return hi if (i < j or (i == j and low)) else lo
    out = {}
    for X, low in (('L', True), ('H', False)):
        out['T' + X] = [(lev(0, low), False), (lev(1, low), False), (lev(2, low), True)]
        out['P' + X] = [(lev(0, low), False), (lev(1, low), True)]
    return out


def colword(a, b, n):
    L = a + b
    q, s = divmod(n, L)
    return [(q + 1 if c < s else q, c + a >= L) for c in ((a * i) % L for i in range(L))]


