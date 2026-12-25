"""Exact enumeration, matrix reconstruction, and pairwise separator checks for path cycles."""
import argparse
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "support"))
from core import classify

sys.path.insert(0, str(Path(__file__).resolve().parent / "support"))
from audit import bits, check_positive, chordal_bipartite, sandwich, submatrix


def necklace(word):
    """Canonical shore-preserving D_k representative (even shifts and shore-preserving reversals)."""
    m = len(word)
    return min(tuple(word[(i + d * j) % m] for j in range(m))
               for i in range(0, m, 2) for d in (-1, 1))


def encode_path_cycle(word):
    """Encode word = (l_0, m_0, ..., l_{k-1}, m_{k-1}) into its n x n path-cycle row masks."""
    k = len(word) // 2
    len_x = word[0::2]
    len_y = word[1::2]
    x_ports = []
    col_idx = 0
    for length in len_x:
        x_ports.append([col_idx + u for u in range(length + 1)])
        col_idx += length + 1
    base_mask = (1 << col_idx) - 1

    y_bridges = []
    for length in len_y:
        y_bridges.append([col_idx + v for v in range(length)])
        col_idx += length

    high = [[base_mask for _ in range(length + 1)] for length in len_y]
    for j, length in enumerate(len_y):
        for v in range(length):
            bridge = 1 << y_bridges[j][v]
            high[j][v] |= bridge
            high[j][v + 1] |= bridge

    rows = []
    for i, length in enumerate(len_x):
        for u in range(length):
            rows.append((1 << x_ports[i][u]) | (1 << x_ports[i][u + 1]))

    for i in range(k):
        prev_y = (i - 1) % k
        for x_col, (yj, yv) in (
            (x_ports[i][0], (prev_y, len_y[prev_y])),
            (x_ports[i][-1], (i, 0)),
        ):
            tag = 1 << col_idx
            col_idx += 1
            rows.append((1 << x_col) | tag)
            high[yj][yv] |= tag

    for h_run in high:
        rows.extend(h_run)
    assert len(rows) == col_idx == 3 * k + sum(word)
    return tuple(rows)


def dihedral_isomorphism(word):
    """Verify explicitly that every shore-preserving D_k move lifts to a row/column permutation."""
    m = len(word)
    k = m // 2
    target = necklace(word)
    move = next(
        (i // 2, d)
        for i in range(0, m, 2)
        for d in (-1, 1)
        if tuple(word[(i + d * j) % m] for j in range(m)) == target
    )
    shift, direction = move
    len_x = word[0::2]
    len_y = word[1::2]
    t_len_x = target[0::2]
    t_len_y = target[1::2]

    def layout(lx, ly):
        xp, col = [], 0
        for l in lx:
            xp.append([col + u for u in range(l + 1)])
            col += l + 1
        yb = []
        for l in ly:
            yb.append([col + v for v in range(l)])
            col += l
        tags = [(col + 2 * i, col + 2 * i + 1) for i in range(k)]
        col += 2 * k
        xr, row = [], 0
        for l in lx:
            xr.append([row + u for u in range(l)])
            row += l
        sr = [(row + 2 * i, row + 2 * i + 1) for i in range(k)]
        row += 2 * k
        hr = []
        for l in ly:
            hr.append([row + v for v in range(l + 1)])
            row += l + 1
        return xp, yb, tags, xr, sr, hr

    xp1, yb1, tg1, xr1, sr1, hr1 = layout(t_len_x, t_len_y)
    xp2, yb2, tg2, xr2, sr2, hr2 = layout(len_x, len_y)
    n = 3 * k + sum(word)
    col_map = [None] * n
    row_map = [None] * n

    for ti in range(k):
        wi = (shift + direction * ti) % k
        wj = (shift + ti) % k if direction == 1 else (shift - 1 - ti) % k
        l_x = t_len_x[ti]
        l_y = t_len_y[ti]
        for u in range(l_x + 1):
            col_map[xp1[ti][u]] = xp2[wi][u if direction == 1 else l_x - u]
        for u in range(l_x):
            row_map[xr1[ti][u]] = xr2[wi][u if direction == 1 else l_x - 1 - u]
        for v in range(l_y + 1):
            row_map[hr1[ti][v]] = hr2[wj][v if direction == 1 else l_y - v]
        for v in range(l_y):
            col_map[yb1[ti][v]] = yb2[wj][v if direction == 1 else l_y - 1 - v]
        if direction == 1:
            col_map[tg1[ti][0]], col_map[tg1[ti][1]] = tg2[wi][0], tg2[wi][1]
            row_map[sr1[ti][0]], row_map[sr1[ti][1]] = sr2[wi][0], sr2[wi][1]
        else:
            col_map[tg1[ti][0]], col_map[tg1[ti][1]] = tg2[wi][1], tg2[wi][0]
            row_map[sr1[ti][0]], row_map[sr1[ti][1]] = sr2[wi][1], sr2[wi][0]

    assert sorted(col_map) == list(range(n)) and sorted(row_map) == list(range(n))
    r_target = encode_path_cycle(target)
    r_word = encode_path_cycle(word)
    for ti in range(n):
        mapped = sum(1 << col_map[tj] for tj in bits(r_target[ti]))
        assert mapped == r_word[row_map[ti]]


def _path_components(ports, side_masks):
    adj = {p: [] for p in ports}
    for mask in side_masks:
        u, v = bits(mask)
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(adj[p]) <= 2 for p in ports)
    unseen = set(ports)
    comp_of = {}
    comp_len = {}
    cid = 0
    for start in sorted(ports, key=lambda p: (len(adj[p]), p)):
        if start not in unseen:
            continue
        assert len(adj[start]) <= 1
        walk = [start]
        unseen.remove(start)
        while True:
            nxt = [w for w in adj[walk[-1]] if w in unseen]
            if not nxt:
                break
            w, = nxt
            unseen.remove(w)
            walk.append(w)
        for p in walk:
            comp_of[p] = cid
        comp_len[cid] = len(walk) - 1
        cid += 1
    assert not unseen
    return comp_of, comp_len


def recover(rows):
    """Reconstruct the canonical shore-preserving D_k path-cycle necklace from binary incidence."""
    n = len(rows)
    cols = [sum(1 << i for i, r in enumerate(rows) if (r >> j) & 1) for j in range(n)]
    base_ports = [j for j, c in enumerate(cols) if c.bit_count() > 2]
    high_rows = [i for i, r in enumerate(rows) if r.bit_count() > 2]
    base_mask = sum(1 << j for j in base_ports)
    high_mask = sum(1 << i for i in high_rows)
    assert len(base_ports) >= 2 and len(high_rows) >= 2
    assert all(cols[j].bit_count() == len(high_rows) + 2 for j in base_ports)
    assert all(rows[i].bit_count() == len(base_ports) + 2 for i in high_rows)
    assert all((rows[i] & base_mask) == base_mask for i in high_rows)

    x_side = [r for i, r in enumerate(rows) if i not in high_rows and (r & base_mask) == r]
    y_side = [c for j, c in enumerate(cols) if j not in base_ports and (c & high_mask) == c]
    assert all(r.bit_count() == 2 for r in x_side)
    assert all(c.bit_count() == 2 for c in y_side)
    x_comp, x_len = _path_components(base_ports, x_side)
    y_comp, y_len = _path_components(high_rows, y_side)

    adj = {}
    for i, r in enumerate(rows):
        if i not in high_rows and (r & ~base_mask):
            assert r.bit_count() == 2
            p, = bits(r & base_mask)
            tag, = bits(r & ~base_mask)
            assert cols[tag].bit_count() == 2
            q, = bits(cols[tag] & high_mask)
            u, v = (0, x_comp[p]), (1, y_comp[q])
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)

    assert len(adj) == len(x_len) + len(y_len)
    assert all(len(vs) == 2 for vs in adj.values())
    start = (0, 0)
    walk = [start, adj[start][0]]
    while walk[-1] != start:
        nxt, = (w for w in adj[walk[-1]] if w != walk[-2])
        walk.append(nxt)
    assert len(walk) - 1 == len(adj)
    return necklace([x_len[idx] if shore == 0 else y_len[idx] for shore, idx in walk[:-1]])


def phi(m):
    return sum(1 for x in range(1, m + 1) if gcd(x, m) == 1)


def burnside_rot_k(k, n):
    total = 0
    for d in range(1, k + 1):
        if k % d == 0:
            r = k // d
            if n % r == 0:
                s = n // r
                if s >= 3 * d:
                    total += phi(r) * comb(s - d - 1, 2 * d - 1)
    return total


def burnside_ref_k(k, n):
    rem = n - 3 * k
    if rem < 0:
        return 0
    return k * sum(comb(j + k - 2, k - 2) * (rem - 2 * j + 1)
                   for j in range(rem // 2 + 1))


def path_cycle_count(n):
    """Exact number M_n of n x n path-cycle matrices up to independent row/column permutations."""
    total = 0
    for k in range(2, n // 3 + 1):
        num = burnside_rot_k(k, n) + burnside_ref_k(k, n)
        assert num % (2 * k) == 0
        total += num // (2 * k)
    return total


def split_cycle_count(n):
    """Exact number N_n of n x n split-cycle matrices up to independent row/column permutations."""
    total = 0
    for k in range(2, n // 3 + 1):
        s = n - 3 * k
        if s > 2 * k:
            continue
        rot = sum(
            comb(2 * k // (k // gcd(k, i)), s // (k // gcd(k, i)))
            for i in range(k)
            if s % (k // gcd(k, i)) == 0
        )
        ref = k * sum(
            comb(2, f) * comb(k - 1, (s - f) // 2)
            for f in range(3)
            if s >= f and (s - f) % 2 == 0
        )
        assert (rot + ref) % (2 * k) == 0
        total += (rot + ref) // (2 * k)
    return total


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def inspect_separators(rows, k, len_x, len_y):
    """Compute intents, cover cycle, maximal chains, and unseparated incomparable pairs."""
    n = len(rows)
    top = (1 << n) - 1
    intents = {top}
    for row in rows:
        intents.update(v & row for v in tuple(intents))

    lx, ly = sum(len_x), sum(len_y)
    assert len(intents) == 4 * k + 3 + 2 * lx + 2 * ly
    middle = (1 << (k + lx)) - 1
    assert 0 in intents and middle in intents

    upward = {v: [] for v in intents}
    adjacent = {v: set() for v in intents}
    for a in intents:
        for b in intents:
            if a != b and (a & b) == a:
                if not any(z != a and z != b and (a & z) == a and (z & b) == z
                           for z in intents):
                    upward[a].append(b)
                    adjacent[a].add(b)
                    adjacent[b].add(a)

    cycle = intents - {0, middle, top}
    assert len(cycle) == 4 * k + 2 * lx + 2 * ly
    assert all(len(adjacent[v] & cycle) == 2 for v in cycle)
    reached = {next(iter(cycle))}
    todo = list(reached)
    while todo:
        for nb in (adjacent[todo.pop()] & cycle) - reached:
            reached.add(nb)
            todo.append(nb)
    assert reached == cycle

    @lru_cache(None)
    def max_chains(v):
        if v == top:
            return ((v,),)
        return tuple((v,) + suf for s in upward[v] for suf in max_chains(s))

    chains = max_chains(0)
    expected_chains = 2 * k + (
        sum(max(1, 2 * l) for l in len_x) * sum(max(1, 2 * m) for m in len_y)
    )
    assert len(chains) == expected_chains

    verts = sorted(intents)
    idx = {v: i for i, v in enumerate(verts)}
    incomp = [0] * len(verts)
    for i, a in enumerate(verts):
        for j in range(i + 1, len(verts)):
            b = verts[j]
            if (a & b) not in (a, b):
                incomp[i] |= 1 << j
                incomp[j] |= 1 << i

    unres = incomp.copy()
    unres_mid = incomp.copy()
    for ch in chains:
        deleted = {idx[v] for v in ch}
        rem = set(range(len(verts))) - deleted
        conn = [0] * len(verts)
        unseen = rem.copy()
        while unseen:
            s = unseen.pop()
            comp = {s}
            q = [s]
            while q:
                for nb in adjacent[verts[q.pop()]]:
                    j = idx[nb]
                    if j in unseen:
                        unseen.remove(j)
                        comp.add(j)
                        q.append(j)
            mask = sum(1 << j for j in comp)
            for j in comp:
                conn[j] = mask
        for i in deleted:
            reach = 0
            for nb in adjacent[verts[i]]:
                j = idx[nb]
                if j in rem:
                    reach |= conn[j]
            conn[i] = reach
            for j in rem:
                if reach & (1 << j):
                    conn[j] |= 1 << i
        for i in range(len(verts)):
            unres[i] &= conn[i]
            if middle in ch:
                unres_mid[i] &= conn[i]

    def pairs_from(masks):
        return [
            (verts[i], verts[j])
            for i, mask in enumerate(masks)
            for j in range(i + 1, len(verts))
            if mask & (1 << j)
        ]

    failures = pairs_from(unres)
    mid_failures = pairs_from(unres_mid)
    assert failures == mid_failures
    pair_count = sum(m.bit_count() for m in incomp) // 2
    return len(intents), len(chains), pair_count, failures


def inspect_by_bfs(rows):
    """Independent BFS cross-check of pairwise chain separators."""
    n = len(rows)
    top = (1 << n) - 1
    intents = {top}
    for row in rows:
        intents.update(v & row for v in tuple(intents))

    upward = {v: [] for v in intents}
    adjacent = {v: set() for v in intents}
    for a in intents:
        for b in intents:
            if a != b and (a & b) == a:
                if not any(z != a and z != b and (a & z) == a and (z & b) == z
                           for z in intents):
                    upward[a].append(b)
                    adjacent[a].add(b)
                    adjacent[b].add(a)

    @lru_cache(None)
    def max_chains(v):
        if v == top:
            return ((v,),)
        return tuple((v,) + suf for s in upward[v] for suf in max_chains(s))

    chains = max_chains(0)
    failures = []
    for a, b in combinations(sorted(intents), 2):
        if (a & b) in (a, b):
            continue
        separated = False
        for ch in chains:
            allowed = (intents - set(ch)) | {a, b}
            seen = {a}
            todo = [a]
            while todo:
                cur = todo.pop()
                if cur == b:
                    break
                for nb in (adjacent[cur] & allowed) - seen:
                    seen.add(nb)
                    todo.append(nb)
            if b not in seen:
                separated = True
                break
        if not separated:
            failures.append((a, b))
    return failures


def check_enumeration_and_gf(max_gf_n=50):
    # Verify 2 * R(z) = z^6 / ((1 - z)^2 * (1 - z^2 - z^3))
    a = [0] * (max_gf_n + 1)
    a[0] = 1
    for m in range(2, max_gf_n + 1):
        a[m] = a[m - 2] + (a[m - 3] if m >= 3 else 0)
    for n in range(6, max_gf_n + 1):
        gf_coeff = sum((t + 1) * a[n - 6 - t] for t in range(n - 5))
        ref_num = sum(burnside_ref_k(k, n) // k for k in range(2, n // 3 + 1))
        assert ref_num == gf_coeff
        assert split_cycle_count(n) <= path_cycle_count(n)
        if n >= 8:
            assert split_cycle_count(n) < path_cycle_count(n)

    # Verify plastic-constant difference-of-squares identity and asymptotics
    psi = 1.324717957244746
    for _ in range(25):
        psi = (psi + 1.0) ** (1.0 / 3.0)
    rho = psi ** (-2)
    assert abs((1 - rho) ** 2 - rho ** 3) < 1e-15
    assert abs(psi - 1.0 - psi ** (-4)) < 1e-15

    c_ref = (psi ** 7) / (2.0 * (2.0 * psi + 3.0))
    m30 = path_cycle_count(30)
    m50 = path_cycle_count(50)
    lead50 = (psi ** 100) / 100.0
    second50 = c_ref * (psi ** 50)
    assert abs((m50 - lead50 - second50) / m50) < 1e-6

    table = [path_cycle_count(n) for n in range(6, 21)]
    split_table = [split_cycle_count(n) for n in range(6, 21)]
    print(f"Burnside M_n (n=6..20): {table}")
    print(f"Split-cycle N_n (n=6..20): {split_table}")
    print(
        f"Reflection GF verified n=6..{max_gf_n}; "
        f"M_30={m30}, M_50={m50} "
        f"(psi^(2n)/(2n)={lead50:.2f}, ref={second50:.2f})"
    )


def check_orbits_and_separators(max_n=14):
    # Check explicit 8x8 length-2 path witness and agreement with audit_core.py
    w8 = encode_path_cycle((0, 0, 2, 0))
    assert recover(w8) == (0, 0, 2, 0) == recover((95, 175, 3, 6, 17, 36, 72, 136))
    assert chordal_bipartite(w8, 8) and not sandwich(w8, 8)
    for i in range(8):
        check_positive(w8[:i] + w8[i + 1:], 8)
        check_positive(submatrix(w8, 255, 255 ^ (1 << i)), 7)
    print("8x8 length-2 path witness: chordal bipartite, negative, 16 bag certificates")

    rng = Random(20261221)
    total_words = 0
    total_orbits = 0
    total_deletions = 0
    total_pairs = 0
    for n in range(6, max_n + 1):
        orbits = set()
        words_n = 0
        for k in range(2, n // 3 + 1):
            for word in compositions(n - 3 * k, 2 * k):
                words_n += 1
                canon = necklace(word)
                orbits.add(canon)
                dihedral_isomorphism(word)
                assert recover(encode_path_cycle(word)) == canon
        orbits = sorted(orbits)
        assert len(orbits) == path_cycle_count(n)
        total_words += words_n
        total_orbits += len(orbits)

        fail_orbits = 0
        fail_pairs = 0
        pairs_n = 0
        full = (1 << n) - 1
        for word in orbits:
            rows = encode_path_cycle(word)
            rp = list(range(n))
            cp = list(range(n))
            rng.shuffle(rp)
            rng.shuffle(cp)
            permuted = tuple(
                sum(((rows[rp[i]] >> cp[j]) & 1) << j for j in range(n))
                for i in range(n)
            )
            assert recover(permuted) == word
            assert classify(rows, n) == "quotient cycle"
            if n <= 9:
                assert chordal_bipartite(rows, n)
                assert not sandwich(rows, n)
            for i in range(n):
                r_del = rows[:i] + rows[i + 1:]
                c_del = submatrix(rows, full, full ^ (1 << i))
                assert classify(r_del, n) == "chain bags"
                assert classify(c_del, n - 1) == "chain bags"
                if n <= 8:
                    assert sandwich(r_del, n) and sandwich(c_del, n - 1)
                total_deletions += 2

            k = len(word) // 2
            len_x = word[0::2]
            len_y = word[1::2]
            _, _, pair_count, failures = inspect_separators(rows, k, len_x, len_y)
            if n <= 10:
                assert failures == inspect_by_bfs(rows)
            expected_pass = (k >= 3) or (any(len_x) and any(len_y))
            assert (not failures) == expected_pass
            if failures:
                assert len(failures) == (2 if n == 6 else 1)
                fail_orbits += 1
                fail_pairs += len(failures)
            pairs_n += pair_count

        expected_fail_orbits = 1 if n == 6 else 2 * ((n - 4) // 2)
        assert fail_orbits == expected_fail_orbits
        total_pairs += pairs_n
        print(
            f"n={n:2d}: M_n={len(orbits):3d} ({words_n:3d} words), "
            f"pass={len(orbits) - fail_orbits:3d}, fail={fail_orbits:2d}, "
            f"pairs={pairs_n:6d}, unseparated={fail_pairs:2d}"
        )

    print(
        f"Summary n=6..{max_n}: {total_orbits} orbits from {total_words} labelled words, "
        f"{total_deletions} single deletions positive, {total_pairs} incomparable pairs checked"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=14)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check_enumeration_and_gf()
    check_orbits_and_separators(args.max_n)


if __name__ == "__main__":
    main()
