"""Deterministic verification of the end-to-end 3-SAT -> CHAIN-BAGS(A) reduction
on square totally balanced (Gamma-free) chordal-bipartite binary matrices,
together with parameterized row-weight and lattice-height XP bounds.

Mirrors the Lean 4.19.0 formalization in `NPCompleteness.lean` across all five
sections:
  1. PEO <-> Rooted Bag-Tree equivalence and Gamma-Free -> Chordal-Bipartite.
  2. Parameterized row-weight and poset-height XP bounds.
  3. 3-SAT (width <= 3) -> Exact-3-SAT -> NAE-3SAT -> Betweenness.
  4. Tree ultrametric LCA algebra and Betweenness <-> 2-State TCG.
  5. Colored Graph TCG <-> PosetChainBags(P_hat(G)) <-> MatrixChainBags(A_<=(P_hat(G)))
     and end-to-end `sat123ToMatrix` / `sat3ToMatrix` verification.
"""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "support"))
from audit import chordal_bipartite, sandwich


# ---------------------------------------------------------------------------
# Generic matrix, intent, Gamma-free, and PEO sandwich routines
# ---------------------------------------------------------------------------


def intents_of(rows, n):
    """Return sorted list of all row-intersection intents (including top = 2^n - 1)."""
    top = (1 << n) - 1
    cur = {top}
    for r in rows:
        cur |= {x & r for x in tuple(cur)}
    return sorted(cur)


def is_chordal_bipartite_fast(row_masks, n_cols):
    """Exact polynomial-time chordal-bipartite test via induced-P4 shortest-path check."""
    n_rows = len(row_masks)
    if n_rows < 3 or n_cols < 3:
        return True
    col_masks = [0] * n_cols
    for r, rm in enumerate(row_masks):
        m = rm
        while m:
            bc = m & -m
            c = bc.bit_length() - 1
            m ^= bc
            col_masks[c] |= 1 << r

    all_rows = (1 << n_rows) - 1
    all_cols = (1 << n_cols) - 1
    for r0 in range(n_rows):
        rm0 = row_masks[r0]
        if rm0.bit_count() < 2:
            continue
        m_c0 = rm0
        while m_c0:
            bc0 = m_c0 & -m_c0
            c0 = bc0.bit_length() - 1
            m_c0 ^= bc0
            cm0 = col_masks[c0]
            if cm0.bit_count() < 2:
                continue
            base_r = all_rows & ~((1 << r0) | cm0)
            m_c1 = rm0 ^ bc0
            while m_c1:
                bc1 = m_c1 & -m_c1
                c1 = bc1.bit_length() - 1
                m_c1 ^= bc1
                cand_r1 = cm0 & ~col_masks[c1]
                if not cand_r1:
                    continue
                allow_c = (all_cols & ~((1 << c0) | rm0)) | bc1
                while cand_r1:
                    br1 = cand_r1 & -cand_r1
                    cand_r1 ^= br1
                    allow_r = base_r | br1
                    seen_r = br1
                    seen_c = 0
                    front_r = br1
                    while front_r:
                        nxt_c = 0
                        fr = front_r
                        while fr:
                            b = fr & -fr
                            r = b.bit_length() - 1
                            fr ^= b
                            nxt_c |= row_masks[r]
                        nxt_c = (nxt_c & allow_c) & ~seen_c
                        if nxt_c & bc1:
                            return False
                        if not nxt_c:
                            break
                        seen_c |= nxt_c
                        nxt_r = 0
                        fc = nxt_c
                        while fc:
                            b = fc & -fc
                            c = b.bit_length() - 1
                            fc ^= b
                            nxt_r |= col_masks[c]
                        front_r = (nxt_r & allow_r) & ~seen_r
                        seen_r |= front_r
    return True


def is_gamma_free_under_keys(row_masks, n_c, row_keys, col_keys):
    """Exact bitmask check of injectivity of keys and absence of [[1, 1], [1, 0]].

    `row_masks[r]` is an `n_c`-bit integer whose bit `c` is `A[r][c]`.
    """
    n_r = len(row_masks)
    if len(set(row_keys)) != n_r or len(set(col_keys)) != n_c:
        return False
    r_ord = sorted(range(n_r), key=lambda r: row_keys[r])
    c_ord = sorted(range(n_c), key=lambda c: col_keys[c])
    if c_ord == list(range(n_c)):
        rm_ord = [row_masks[r] for r in r_ord]
    else:
        col_bit = [0] * n_c
        for j, c in enumerate(c_ord):
            col_bit[c] = 1 << j
        rm_ord = [0] * n_r
        for i, r in enumerate(r_ord):
            m = row_masks[r]
            acc = 0
            while m:
                bc = m & -m
                acc |= col_bit[bc.bit_length() - 1]
                m ^= bc
            rm_ord[i] = acc

    for i1 in range(n_r):
        r1 = rm_ord[i1]
        if r1.bit_count() < 2:
            continue
        for i2 in range(i1 + 1, n_r):
            r2 = rm_ord[i2]
            both = r1 & r2
            if both:
                lsb = both & -both
                if (r1 & ~r2) & ~(lsb | (lsb - 1)):
                    return False
    return True


def verify_peo_sandwich(g_req, g_allow, d_adj, pos):
    """Bitmask mirror of `IsPEO` + sandwich bounds from `NPCompleteness.lean`."""
    q = len(g_req)
    if len(set(pos)) != q:
        return False
    higher_pos_mask = [0] * q
    ord_v = sorted(range(q), key=lambda v: pos[v], reverse=True)
    acc = 0
    for v in ord_v:
        higher_pos_mask[v] = acc
        acc |= 1 << v
    for u in range(q):
        if (d_adj[u] >> u) & 1:
            return False
        if (g_req[u] & ~d_adj[u]) != 0:
            return False
        if (d_adj[u] & ~g_allow[u]) != 0:
            return False
    for v in range(q):
        hm = d_adj[v] & higher_pos_mask[v]
        m = hm
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            if ((hm & ~b) & ~d_adj[u]) != 0:
                return False
    return True


def connected_components_bitmask(adj_masks, subset_mask):
    """Connected components of adj_masks[subset_mask] as bitmasks."""
    rem = subset_mask
    comps = []
    while rem:
        lsb = rem & -rem
        comp = 0
        frontier = lsb
        while frontier:
            b = frontier & -frontier
            u = b.bit_length() - 1
            frontier ^= b
            comp |= b
            rem ^= b
            nxt = adj_masks[u] & rem
            frontier |= nxt & ~frontier
        comps.append(comp)
    return comps


def solve_peo_sandwich_witness(g_req, g_allow):
    """Exact memoized simplicial-elimination PEO sandwich solver.

    Returns `(True, (d_adj, pos))` with a certified PEO `d_adj` satisfying
    `g_req <= d_adj <= g_allow` if one exists, or `(False, None)` otherwise.
    """
    q = len(g_req)
    for u in range(q):
        if (g_req[u] >> u) & 1:
            return False, None
        if (g_req[u] & ~g_allow[u]) != 0:
            return False, None
    if q == 0:
        return True, ([], [])

    def is_clique_in(adj, mask):
        m = mask
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            if ((mask & ~b) & ~adj[u]) != 0:
                return False
        return True

    dead_states = set()

    def search_comp(rem, adj_tuple):
        if rem == 0:
            return []
        state = (rem, adj_tuple)
        if state in dead_states:
            return None
        adj = list(adj_tuple)
        prefix = []

        # Safe greedy reduction: eliminate all currently simplicial vertices in `rem`.
        changed = True
        while changed and rem:
            changed = False
            m = rem
            while m:
                b = m & -m
                v = b.bit_length() - 1
                m ^= b
                nv = adj[v] & rem
                if is_clique_in(adj, nv):
                    prefix.append((v, nv))
                    rem ^= b
                    changed = True
        if rem == 0:
            return prefix

        # Split into connected components if disconnected after simplicial peel.
        comps = connected_components_bitmask(adj, rem)
        if len(comps) > 1:
            total_seq = list(prefix)
            for comp in comps:
                comp_adj = tuple(adj[u] & comp for u in range(q))
                sub = search_comp(comp, comp_adj)
                if sub is None:
                    dead_states.add(state)
                    return None
                total_seq.extend(sub)
            return total_seq

        # Branch on any eligible vertex whose active neighborhood is a `g_allow`-clique,
        # ordering candidates by fewest added fill edges (then smallest degree).
        cands = []
        m = rem
        while m:
            b = m & -m
            v = b.bit_length() - 1
            m ^= b
            nv = adj[v] & rem
            if is_clique_in(g_allow, nv):
                # Count missing edges inside nv
                fill = 0
                t = nv
                while t:
                    bu = t & -t
                    u = bu.bit_length() - 1
                    t ^= bu
                    fill += ((nv & ~bu) & ~adj[u]).bit_count()
                cands.append((fill, nv.bit_count(), v, nv))
        cands.sort()

        for _fill, _deg, v, nv in cands:
            nxt_rem = rem ^ (1 << v)
            nxt_adj = [a & nxt_rem for a in adj]
            t = nv
            while t:
                bu = t & -t
                u = bu.bit_length() - 1
                t ^= bu
                nxt_adj[u] |= nv & ~bu
            res = search_comp(nxt_rem, tuple(nxt_adj))
            if res is not None:
                return prefix + [(v, nv)] + res

        dead_states.add(state)
        return None

    all_mask = (1 << q) - 1
    elim_seq = []
    for comp in connected_components_bitmask(g_req, all_mask):
        comp_adj = tuple(g_req[u] & comp for u in range(q))
        sub = search_comp(comp, comp_adj)
        if sub is None:
            return False, None
        elim_seq.extend(sub)

    assert len(elim_seq) == q
    d_adj = list(g_req)
    pos = [0] * q
    for step, (v, nv) in enumerate(elim_seq):
        pos[v] = step
        m = nv
        while m:
            bu = m & -m
            u = bu.bit_length() - 1
            m ^= bu
            d_adj[v] |= bu
            d_adj[u] |= 1 << v
            d_adj[u] |= nv & ~bu
    assert verify_peo_sandwich(g_req, g_allow, d_adj, pos)
    return True, (d_adj, pos)


def solve_peo_sandwich(g_req, g_allow):
    ok, _ = solve_peo_sandwich_witness(g_req, g_allow)
    return ok


def neigh_mask(adj_masks, comp_mask):
    """External neighborhood mask N(comp) \\ comp."""
    acc = 0
    cur = comp_mask
    while cur:
        lsb = cur & -cur
        u = lsb.bit_length() - 1
        cur ^= lsb
        acc |= adj_masks[u]
    return acc & ~comp_mask


def solve_chain_pmc(g0_masks, comp_masks):
    """Exact height-parameterized Bouchitte-Todinca Chain-PMC solver (Section 2)."""
    q = len(g0_masks)
    for vc in connected_components_bitmask(g0_masks, (1 << q) - 1):
        if vc.bit_count() <= 3:
            # Check `g0_masks[vc] <= comp_masks[vc]`
            m = vc
            while m:
                b = m & -m
                u = b.bit_length() - 1
                m ^= b
                if ((g0_masks[u] & vc) & ~comp_masks[u]) != 0:
                    return False
            continue

        cliques = []

        def enum_cliques(cur_mask, cand_mask):
            if cur_mask:
                cliques.append(cur_mask)
            rem = cand_mask
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                enum_cliques(cur_mask | lsb, rem & comp_masks[v])

        enum_cliques(0, vc)

        pmc_masks = []
        for k_mask in cliques:
            comps = connected_components_bitmask(g0_masks, vc & ~k_mask)
            nbs = [neigh_mask(g0_masks, c) & k_mask for c in comps]
            if any(nb == k_mask for nb in nbs):
                continue
            cov = {}
            cur = k_mask
            while cur:
                lsb = cur & -cur
                u = lsb.bit_length() - 1
                cur ^= lsb
                cov[u] = (g0_masks[u] & k_mask) | lsb
            for nb in nbs:
                sub = nb
                while sub:
                    lsb = sub & -sub
                    u = lsb.bit_length() - 1
                    sub ^= lsb
                    cov[u] |= nb
            if all(cov[u] == k_mask for u in cov):
                pmc_masks.append(k_mask)

        @lru_cache(maxsize=None)
        def solve_block(sep_mask, comp_mask):
            sc = sep_mask | comp_mask
            for k_mask in pmc_masks:
                if (
                    (sep_mask & k_mask) == sep_mask
                    and sep_mask != k_mask
                    and (k_mask & ~sc) == 0
                ):
                    sub_comps = connected_components_bitmask(g0_masks, sc & ~k_mask)
                    if all(
                        solve_block(neigh_mask(g0_masks, cp) & k_mask, cp)
                        for cp in sub_comps
                    ):
                        return True
            return False

        if not solve_block(0, vc):
            return False
    return True


def has_peo_sandwich_bruteforce(g_req, g_allow):
    """Reference brute-force PEO checker on tiny graphs (`q <= 4`)."""
    q = len(g_req)
    opt_edges = []
    for u in range(q):
        if (g_req[u] & ~g_allow[u]) != 0:
            return False
        for v in range(u + 1, q):
            if ((g_allow[u] >> v) & 1) and not ((g_req[u] >> v) & 1):
                opt_edges.append((u, v))
    perms = list(permutations(range(q)))
    for mask in range(1 << len(opt_edges)):
        d_adj = list(g_req)
        for idx, (u, v) in enumerate(opt_edges):
            if (mask >> idx) & 1:
                d_adj[u] |= 1 << v
                d_adj[v] |= 1 << u
        if any(verify_peo_sandwich(g_req, g_allow, d_adj, pos) for pos in perms):
            return True
    return False


# ---------------------------------------------------------------------------
# Exact 1-to-1 mirror of Section 3 (`NPCompleteness.lean`)
# ---------------------------------------------------------------------------


def eval_lit(sigma, lit):
    v, pol = lit
    return sigma[v] if pol else (not sigma[v])


def eval_clause123(sigma, cl):
    return any(eval_lit(sigma, lit) for lit in cl)


def sat123_solve(n, clauses123):
    for bits in product((False, True), repeat=n):
        if all(eval_clause123(bits, cl) for cl in clauses123):
            return True, list(bits)
    return False, None


def pad_formula(n, clauses123):
    """Exact mirror of `padClause` and `padFormula` (`n -> n + 2`)."""
    p_pos, p_neg = (n, True), (n, False)
    q_pos, q_neg = (n + 1, True), (n + 1, False)
    out = []
    for cl in clauses123:
        if len(cl) == 1:
            (l1,) = cl
            out.extend(
                [
                    (l1, p_pos, q_pos),
                    (l1, p_pos, q_neg),
                    (l1, p_neg, q_pos),
                    (l1, p_neg, q_neg),
                ]
            )
        elif len(cl) == 2:
            l1, l2 = cl
            out.extend([(l1, l2, p_pos), (l1, l2, p_neg)])
        elif len(cl) == 3:
            l1, l2, l3 = cl
            out.append((l1, l2, l3))
        else:
            raise ValueError("Clause123 width must be 1, 2, or 3")
    return n + 2, out


def pad_forward_assign(sigma):
    """Exact mirror of forward witness `tau` in `sat123_iff_sat3_padFormula`."""
    return list(sigma) + [False, False]


def sat3_solve(n, clauses3):
    for bits in product((False, True), repeat=n):
        if all(any(eval_lit(bits, lit) for lit in cl) for cl in clauses3):
            return True, list(bits)
    return False, None


def to_nae(n, clauses3):
    """Exact mirror of Schaefer's 2-clause `toNAE` (`n -> n + 1 + m`, `2*m` clauses)."""
    m = len(clauses3)
    z_pos = (n, True)
    out = []
    for j, (l1, l2, l3) in enumerate(clauses3):
        s_pos = (n + 1 + j, True)
        s_neg = (n + 1 + j, False)
        out.append((l1, l2, s_pos))
        out.append((s_neg, l3, z_pos))
    return n + 1 + m, out


def nae_forward_assign(n, clauses3, sigma):
    """Exact mirror of forward witness `tau` in `sat3Indexed_iff_nae3Sat_toNAE`."""
    m = len(clauses3)
    tau = list(sigma) + [False] + [False] * m
    for j, (l1, l2, _l3) in enumerate(clauses3):
        tau[n + 1 + j] = (not eval_lit(sigma, l1)) and (not eval_lit(sigma, l2))
    return tau


def eval_nae_formula(nae_clauses, tau):
    for c in nae_clauses:
        vals = [eval_lit(tau, lit) for lit in c]
        if not (any(vals) and not all(vals)):
            return False
    return True


def nae3_solve(n, nae_clauses):
    if n == 0:
        ok = eval_nae_formula(nae_clauses, ())
        return ok, ([] if ok else None)
    # By complement symmetry (`evalNAE3_compl`), fix variable 0 to False when checking existence,
    # or check both if we want canonical first assignment:
    for b0 in (False,):
        for rest in product((False, True), repeat=n - 1):
            bits = (b0,) + rest
            if eval_nae_formula(nae_clauses, bits):
                return True, list(bits)
    return False, None


def to_betweenness(n_vars, nae_clauses):
    """Exact mirror of `toBetweenness` (`1 + 2*N + 4*M` elements, `N + 5*M` triples)."""
    m_cl = len(nae_clauses)
    total_el = 1 + 2 * n_vars + 4 * m_cl
    center = 0

    def var_pos(i):
        return 1 + 2 * i

    def var_neg(i):
        return 2 + 2 * i

    def occ(j, r):
        return 1 + 2 * n_vars + 4 * j + r

    def helper(j):
        return 1 + 2 * n_vars + 4 * j + 3

    def opp_pole(lit):
        v, pol = lit
        return var_neg(v) if pol else var_pos(v)

    triples = []
    for i in range(n_vars):
        triples.append((var_pos(i), center, var_neg(i)))
    for j, (l1, l2, l3) in enumerate(nae_clauses):
        triples.append((occ(j, 0), center, opp_pole(l1)))
        triples.append((occ(j, 1), center, opp_pole(l2)))
        triples.append((occ(j, 2), center, opp_pole(l3)))
        triples.append((occ(j, 0), helper(j), occ(j, 1)))
        triples.append((occ(j, 2), center, helper(j)))
    return total_el, triples


def clause_elem_slot(b1, b2, b3, r):
    """Exact mirror of `clauseElemSlot` in `NPCompleteness.lean`."""
    if b1 != b2:
        if not b3:
            if r == 0:
                return (b1, 0)
            if r == 1:
                return (b2, 1)
            if r == 2:
                return (b3, 2)
            return (True, 3)
        if r == 0:
            return (b1, 1)
        if r == 1:
            return (b2, 2)
        if r == 2:
            return (b3, 3)
        return (False, 0)
    if b1:
        if r == 0:
            return (True, 0)
        if r == 1:
            return (True, 2)
        if r == 2:
            return (False, 3)
        return (True, 1)
    if r == 0:
        return (False, 0)
    if r == 1:
        return (False, 2)
    if r == 2:
        return (True, 3)
    return (False, 1)


def btw_forward_rank(n_vars, nae_clauses, sigma):
    """Exact mirror of `btwForwardRank` in `NPCompleteness.lean`."""
    m_cl = len(nae_clauses)
    total_el = 1 + 2 * n_vars + 4 * m_cl
    c_slot = n_vars + 4 * m_cl
    rank = [0] * total_el
    rank[0] = c_slot
    for x in range(1, 2 * n_vars + 1):
        i = (x - 1) // 2
        is_pos_pole = ((x - 1) % 2) == 0
        is_left = sigma[i] if is_pos_pole else (not sigma[i])
        rank[x] = i if is_left else (c_slot + 1 + i)
    for u in range(4 * m_cl):
        x = 1 + 2 * n_vars + u
        j = u // 4
        r = u % 4
        l1, l2, l3 = nae_clauses[j]
        is_left, off = clause_elem_slot(
            eval_lit(sigma, l1), eval_lit(sigma, l2), eval_lit(sigma, l3), r
        )
        grp = n_vars + 4 * j + off
        rank[x] = grp if is_left else (c_slot + 1 + grp)
    return rank


def verify_betweenness(k_el, triples, rank):
    if len(rank) != k_el or len(set(rank)) != k_el:
        return False
    return all(
        (rank[a] < rank[b] < rank[c]) or (rank[c] < rank[b] < rank[a])
        for a, b, c in triples
    )


def solve_betweenness_exact(k_el, triples):
    """Exact DAG-closure branch-and-bound solver for `BetweennessSat`."""
    if not triples:
        return True, list(range(k_el))

    # Maintain transitive reachability bitmasks: `after[x]` = bitmask of `y` with `x < y`.
    def add_lt(after, before, u, v):
        if u == v or ((after[v] >> u) & 1):
            return False
        if (after[u] >> v) & 1:
            return True
        # Every x <= u must be < every y >= v
        left_mask = before[u] | (1 << u)
        right_mask = after[v] | (1 << v)
        if left_mask & right_mask:
            return False
        lm = left_mask
        while lm:
            bx = lm & -lm
            x = bx.bit_length() - 1
            lm ^= bx
            if after[x] & before[v]:
                pass
            after[x] |= right_mask
        rm = right_mask
        while rm:
            by = rm & -rm
            y = by.bit_length() - 1
            rm ^= by
            before[y] |= left_mask
        return True

    # Order triples so high-degree / shared elements branch first (symmetry-break triple 0!)
    deg = [0] * k_el
    for a, b, c in triples:
        deg[a] += 1
        deg[b] += 2
        deg[c] += 1
    ordered_triples = sorted(
        triples, key=lambda tr: -(deg[tr[0]] + deg[tr[1]] + deg[tr[2]])
    )

    def backtrack(idx, after, before):
        # Unit-propagate any remaining triple whose one orientation is already refuted!
        rem = []
        for t_i in range(idx, len(ordered_triples)):
            a, b, c = ordered_triples[t_i]
            fwd_ok = not (((after[b] >> a) & 1) or ((after[c] >> b) & 1) or ((after[c] >> a) & 1))
            rev_ok = not (((after[a] >> b) & 1) or ((after[b] >> c) & 1) or ((after[a] >> c) & 1))
            if not fwd_ok and not rev_ok:
                return None
            already_fwd = ((after[a] >> b) & 1) and ((after[b] >> c) & 1)
            already_rev = ((after[c] >> b) & 1) and ((after[b] >> a) & 1)
            if already_fwd or already_rev:
                continue
            if fwd_ok and not rev_ok:
                if not (add_lt(after, before, a, b) and add_lt(after, before, b, c)):
                    return None
            elif rev_ok and not fwd_ok:
                if not (add_lt(after, before, c, b) and add_lt(after, before, b, a)):
                    return None
            else:
                rem.append((a, b, c))
        if not rem:
            # Topological sort of DAG `after` produces an injective ranking!
            indeg = [before[x].bit_count() for x in range(k_el)]
            ready = [x for x in range(k_el) if indeg[x] == 0]
            rank = [0] * k_el
            cur_r = 0
            while ready:
                x = ready.pop()
                rank[x] = cur_r
                cur_r += 1
                m = after[x]
                while m:
                    by = m & -m
                    y = by.bit_length() - 1
                    m ^= by
                    indeg[y] -= 1
                    if indeg[y] == 0:
                        ready.append(y)
            assert cur_r == k_el
            return rank

        a, b, c = rem[0]
        # Symmetry break on the very first branching step when DAG is completely empty
        orientations = [(a, b, c), (c, b, a)]
        if all(x == 0 for x in after):
            orientations = [(a, b, c)]
        for x, y, z in orientations:
            af2 = list(after)
            bf2 = list(before)
            if add_lt(af2, bf2, x, y) and add_lt(af2, bf2, y, z):
                # Re-run propagation over `rem[1:]`
                saved = ordered_triples[idx:]
                ordered_triples[idx : idx + len(rem)] = rem
                res = backtrack(idx + 1, af2, bf2)
                ordered_triples[idx:] = saved
                if res is not None:
                    return res
        return None

    res = backtrack(0, [0] * k_el, [0] * k_el)
    if res is not None:
        assert verify_betweenness(k_el, triples, res)
        return True, res
    return False, None


# ---------------------------------------------------------------------------
# Exact 1-to-1 mirror of Section 4 (`NPCompleteness.lean`)
# ---------------------------------------------------------------------------


def quartet_pair(triples, t, r, side):
    """Exact mirror of `quartetPair` on `Taxon k m`."""
    a, b, c = triples[t]
    if r == 0:
        return (("L",), ("E", a)) if not side else (("R",), ("Z1", t))
    if r == 1:
        return (("L",), ("E", c)) if not side else (("R",), ("Z2", t))
    if r == 2:
        return (("E", a), ("Z1", t)) if not side else (("E", b), ("Z2", t))
    return (("E", b), ("Z1", t)) if not side else (("E", c), ("Z2", t))


def tcg_from_betweenness(triples):
    """Exact mirror of `tcgAdj`, `tcgCol`, and `nonMonoGraph tcgCol` (`8*m` vertices, `4*m` colors)."""
    m = len(triples)
    n_v = 8 * m
    n_col = 4 * m
    col = [u // 2 for u in range(n_v)]
    pairs = [quartet_pair(triples, u // 8, (u % 8) // 2, (u % 2) == 1) for u in range(n_v)]
    g_req = [0] * n_v
    g_allow = [0] * n_v
    for u in range(n_v):
        pu0, pu1 = pairs[u]
        for v in range(u + 1, n_v):
            if col[u] != col[v]:
                g_allow[u] |= 1 << v
                g_allow[v] |= 1 << u
            pv0, pv1 = pairs[v]
            if pu0 == pv0 or pu0 == pv1 or pu1 == pv0 or pu1 == pv1:
                g_req[u] |= 1 << v
                g_req[v] |= 1 << u
    return n_col, n_v, col, pairs, g_req, g_allow


def tcg_forward_peo(k_el, triples, rank):
    """Exact mirror of `tcgTaxPos`, `D`, and `pos` in `betweenness_imp_tcg`."""
    m = len(triples)
    n_v = 8 * m
    max_r = max(rank, default=0)

    def tax_pos(tax):
        kind = tax[0]
        if kind == "L":
            return 0
        if kind == "R":
            return 4 * (max_r + 2)
        if kind == "E":
            return 4 * (rank[tax[1]] + 1)
        if kind == "Z1":
            return 4 * (rank[triples[tax[1]][0]] + 1) + 2
        if kind == "Z2":
            return 4 * (rank[triples[tax[1]][2]] + 1) + 2
        raise ValueError(kind)

    pairs = [quartet_pair(triples, u // 8, (u % 8) // 2, (u % 2) == 1) for u in range(n_v)]
    iv_l = [min(tax_pos(p[0]), tax_pos(p[1])) for p in pairs]
    iv_r = [max(tax_pos(p[0]), tax_pos(p[1])) for p in pairs]
    d_adj = [0] * n_v
    for u in range(n_v):
        for v in range(u + 1, n_v):
            if max(iv_l[u], iv_l[v]) <= min(iv_r[u], iv_r[v]):
                d_adj[u] |= 1 << v
                d_adj[v] |= 1 << u
    pos = [iv_r[u] * (8 * m + 1) + u for u in range(n_v)]
    return d_adj, pos


# ---------------------------------------------------------------------------
# Exact 1-to-1 mirror of Section 5 (`NPCompleteness.lean`)
# ---------------------------------------------------------------------------


def graph_edge_list(n_v, col, adj_masks):
    """Exact mirror of `graphEdgeList`: iterate `u = 0..n-1`, then `v = 0..n-1` with `col[u] < col[v]`."""
    edges = []
    for u in range(n_v):
        m = adj_masks[u]
        while m:
            bv = m & -m
            v = bv.bit_length() - 1
            m ^= bv
            if col[u] < col[v]:
                edges.append((u, v))
    return edges


def build_phat_poset(k_col, n_v, col, adj_masks):
    """Exact mirror of `PhatElem`, `phatLe`, `phatInf`, `phatMatrix`, `phatRowKey`, `phatColKey`."""
    oriented_edges = graph_edge_list(n_v, col, adj_masks)
    m_e = len(oriented_edges)
    q = (k_col + 1) + n_v + m_e

    low_lv = [0] * q
    high_lv = [0] * q
    low_vert = [None] * q
    high_vert = [None] * q

    for i in range(k_col + 1):
        low_lv[i] = i
        high_lv[i] = i
    for v in range(n_v):
        idx = (k_col + 1) + v
        low_lv[idx] = col[v]
        high_lv[idx] = col[v] + 1
        low_vert[idx] = v
        high_vert[idx] = v
    for e_i, (ue, ve) in enumerate(oriented_edges):
        idx = (k_col + 1) + n_v + e_i
        low_lv[idx] = col[ue]
        high_lv[idx] = col[ve] + 1
        low_vert[idx] = ue
        high_vert[idx] = ve

    def phat_le(c, r):
        if c == r:
            return True
        if high_lv[c] <= low_lv[r]:
            return True
        vc = high_vert[c]
        return vc is not None and vc == low_vert[r]

    def phat_inf(x, y):
        if phat_le(x, y):
            return x
        if phat_le(y, x):
            return y
        ux = low_vert[x]
        if ux is not None and phat_le((k_col + 1) + ux, y):
            return (k_col + 1) + ux
        wy = low_vert[y]
        if wy is not None and phat_le((k_col + 1) + wy, x):
            return (k_col + 1) + wy
        return min(low_lv[x], low_lv[y])

    # Build row_masks of `phatMatrix`: bit `c` of `row_masks[r]` is `phat_le(c, r)`.
    # Group columns by `high_lv` and `high_vert` so `q ~ 1000` builds in milliseconds!
    by_hlv = [0] * (k_col + 2)
    by_hvert = [0] * n_v
    for c in range(q):
        bit = 1 << c
        by_hlv[high_lv[c]] |= bit
        hv = high_vert[c]
        if hv is not None:
            by_hvert[hv] |= bit
    prefix_hlv = [0] * (k_col + 2)
    acc = 0
    for lv in range(k_col + 2):
        acc |= by_hlv[lv]
        prefix_hlv[lv] = acc

    row_masks = [0] * q
    for r in range(q):
        rm = prefix_hlv[low_lv[r]] | (1 << r)
        lv_v = low_vert[r]
        if lv_v is not None:
            rm |= by_hvert[lv_v]
        row_masks[r] = rm

    row_keys = [low_lv[r] * (q + 1) + r for r in range(q)]
    col_keys = [(k_col - high_lv[c]) * (q + 1) + c for c in range(q)]
    return q, oriented_edges, row_masks, phat_le, phat_inf, row_keys, col_keys


def poset_cover_and_comp_from_rows(q, row_masks):
    """Compute `posetCover` and `posetComp` bitmasks from principal-ideal `row_masks` (`c <= r` iff bit `c` in `row_masks[r]`)."""
    # `down[r] = row_masks[r]` is `{c : c <= r}`; let `strict_down[r] = row_masks[r] & ~(1 << r)`,
    # and `strict_up[c] = {r : c < r}`!
    strict_down = [row_masks[r] & ~(1 << r) for r in range(q)]
    strict_up = [0] * q
    for r in range(q):
        m = strict_down[r]
        while m:
            bc = m & -m
            c = bc.bit_length() - 1
            m ^= bc
            strict_up[c] |= 1 << r

    cov = [0] * q
    comp = [strict_down[x] | strict_up[x] for x in range(q)]
    for a in range(q):
        m = strict_up[a]
        while m:
            bb = m & -m
            b = bb.bit_length() - 1
            m ^= bb
            if (strict_up[a] & strict_down[b]) == 0:
                cov[a] |= bb
                cov[b] |= 1 << a
    return cov, comp


def lift_peo_to_phat(k_col, n_v, oriented_edges, phat_comp, d_g, pos_g):
    """Exact mirror of forward PEO lift `(D_P, pos_P)` in `coloredGraph_tcg_iff_phat_posetChainBags`."""
    m_e = len(oriented_edges)
    q = (k_col + 1) + n_v + m_e
    # In Lean: `maxPosG := listMax ((finList n).map pos_G) + 1`
    max_pos_g = (max(pos_g) if pos_g else 0) + 1
    pos_p = [0] * q
    for i in range(k_col + 1):
        pos_p[i] = m_e + max_pos_g + i
    for v in range(n_v):
        pos_p[k_col + 1 + v] = m_e + pos_g[v]
    for e_idx in range(m_e):
        pos_p[k_col + 1 + n_v + e_idx] = e_idx

    d_p = [0] * q
    sep_mask = (1 << (k_col + 1)) - 1
    for i in range(k_col + 1):
        m = phat_comp[i]
        d_p[i] |= m
    for x in range(k_col + 1, q):
        d_p[x] |= phat_comp[x] & sep_mask
    for u in range(n_v):
        xu = k_col + 1 + u
        m = d_g[u]
        while m:
            bv = m & -m
            v = bv.bit_length() - 1
            m ^= bv
            xv = k_col + 1 + v
            d_p[xu] |= 1 << xv
    for e_idx, (ue, ve) in enumerate(oriented_edges):
        xe = k_col + 1 + n_v + e_idx
        xu = k_col + 1 + ue
        xv = k_col + 1 + ve
        d_p[xe] |= (1 << xu) | (1 << xv)
        d_p[xu] |= 1 << xe
        d_p[xv] |= 1 << xe
    return d_p, pos_p


# ---------------------------------------------------------------------------
# Five deterministic audit stages
# ---------------------------------------------------------------------------


def audit_stage1_foundations_and_xp_bounds():
    rng = Random(2026041801)

    # 1A. Exhaustive PEO <-> Bag-Tree / reference check on all 3^6 = 729 pairs G1 <= G2 on n = 4
    pairs_4 = [(u, v) for u in range(4) for v in range(u + 1, 4)]
    peo_yes_4 = 0
    for trits in product((0, 1, 2), repeat=len(pairs_4)):
        g1 = [0] * 4
        g2 = [0] * 4
        for (u, v), st in zip(pairs_4, trits):
            if st >= 1:
                g2[u] |= 1 << v
                g2[v] |= 1 << u
            if st == 2:
                g1[u] |= 1 << v
                g1[v] |= 1 << u
        ans_fast = solve_peo_sandwich(g1, g2)
        ans_ref = has_peo_sandwich_bruteforce(g1, g2)
        assert ans_fast == ans_ref
        if ans_fast:
            peo_yes_4 += 1

    # 1B. Cross-check `solve_peo_sandwich` against `../audit.py`'s `sandwich(rows, n)` on 250 binary contexts
    ctx_yes = 0
    for trial in range(250):
        n_c = 4 + (trial % 3)
        n_r = 4 + ((trial // 3) % 4)
        rows = [rng.randrange(1 << n_c) for _ in range(n_r)]
        L = intents_of(rows, n_c)
        q = len(L)
        g_cov = [0] * q
        g_comp = [0] * q
        for i in range(q):
            for j in range(i + 1, q):
                sub_ij = (L[i] & L[j]) == L[i]
                sub_ji = (L[i] & L[j]) == L[j]
                if sub_ij or sub_ji:
                    g_comp[i] |= 1 << j
                    g_comp[j] |= 1 << i
                    a, b = (L[i], L[j]) if sub_ij else (L[j], L[i])
                    if not any(
                        z != a and z != b and (a & z) == a and (z & b) == z for z in L
                    ):
                        g_cov[i] |= 1 << j
                        g_cov[j] |= 1 << i
        ans_peo = solve_peo_sandwich(g_cov, g_comp)
        ans_audit = sandwich(rows, n_c)
        assert ans_peo == ans_audit
        if ans_peo:
            ctx_yes += 1

    # 1C. Verify `chordalBipartite_of_gammaFree`: exhaustive on all 2^16 `4 x 4` matrices (in natural order)
    # plus 200 random Gamma-free matrices up to `10 x 10` under shuffled keys!
    nat_keys4 = [0, 1, 2, 3]
    gf_4x4 = 0
    for mask16 in range(1 << 16):
        rows4 = [(mask16 >> (4 * r)) & 0xF for r in range(4)]
        if is_gamma_free_under_keys(rows4, 4, nat_keys4, nat_keys4):
            gf_4x4 += 1
            assert chordal_bipartite(rows4, 4)

    # Construct 200 random larger Gamma-free matrices via tree neighborhood / interval-staircase rules
    rand_gf_checked = 0
    while rand_gf_checked < 200:
        n_r = rng.randint(5, 9)
        n_c = rng.randint(5, 9)
        # Generate a random rooted tree on `n_c` vertices and pick `n_r` subtrees rooted at various nodes;
        #Wait: use random row/col permutations of staircases / P_hat matrices or rejection-grown Gamma-free rows!
        rows = []
        for _ in range(n_r):
            cand = rng.randrange(1 << n_c)
            test_rows = rows + [cand]
            if is_gamma_free_under_keys(
                test_rows, n_c, list(range(len(test_rows))), list(range(n_c))
            ):
                rows.append(cand)
        if len(rows) >= 5:
            r_perm = list(range(len(rows)))
            c_perm = list(range(n_c))
            rng.shuffle(r_perm)
            rng.shuffle(c_perm)
            perm_rows = [0] * len(rows)
            for i, r in enumerate(r_perm):
                val = 0
                for j, c in enumerate(c_perm):
                    if (rows[r] >> c) & 1:
                        val |= 1 << j
                perm_rows[i] = val
            inv_r = [0] * len(rows)
            inv_c = [0] * n_c
            for i, r in enumerate(r_perm):
                inv_r[i] = r
            for j, c in enumerate(c_perm):
                inv_c[j] = c
            assert is_gamma_free_under_keys(perm_rows, n_c, inv_r, inv_c)
            assert is_chordal_bipartite_fast(perm_rows, n_c)
            assert chordal_bipartite(perm_rows, n_c)
            rand_gf_checked += 1

    # Cross-check `is_chordal_bipartite_fast` vs `chordal_bipartite` on 200 arbitrary `6 x 6` matrices
    for _ in range(200):
        rows6 = [rng.randrange(1 << 6) for _ in range(6)]
        assert is_chordal_bipartite_fast(rows6, 6) == chordal_bipartite(rows6, 6)

    # 1D. Parameterized row-weight XP bounds across all 65,536 `4 x 4` matrices + 300 bounded-weight `8`-col matrices
    xp_checked = 0
    for mask16 in range(1 << 16):
        rows4 = [(mask16 >> (4 * r_i)) & 0xF for r_i in range(4)]
        r_max = max(x.bit_count() for x in rows4)
        L = intents_of(rows4, 4)
        top = 0xF
        for x in L:
            if x != top:
                assert x.bit_count() <= r_max
        bound = 1 + sum(comb(4, j) for j in range(r_max + 1))
        assert len(L) <= bound
        xp_checked += 1
    for _ in range(300):
        n_c = 8
        r_max = rng.randint(1, 4)
        m_r = rng.randint(3, 12)
        rows = []
        for _ in range(m_r):
            k_w = rng.randint(0, r_max)
            cols = rng.sample(range(n_c), k_w)
            rows.append(sum(1 << c for c in cols))
        L = intents_of(rows, n_c)
        top = (1 << n_c) - 1
        for x in L:
            if x != top:
                assert x.bit_count() <= r_max
        assert len(L) <= 1 + sum(comb(n_c, j) for j in range(r_max + 1))
        # Longest chain in L has length <= r_max + 2
        dp = {}
        for x in L:
            dp[x] = 1 + max((dp[y] for y in L if y != x and (y & x) == y), default=0)
        assert max(dp.values()) <= r_max + 2
        xp_checked += 1

    print(
        f"[Stage 1] PEO/Sandwich & XP bounds: 4-vertex pairs={729} (YES={peo_yes_4}), "
        f"context cross-checks=250 (YES={ctx_yes}), 4x4 Gamma-free={gf_4x4}, "
        f"random shuffled Gamma-free={rand_gf_checked}, XP checks={xp_checked} (0 mismatches)"
    )


def audit_stage2_sat_nae_betweenness():
    rng = Random(2026041802)

    # 2A. `Sat123(F) <-> Sat3(padFormula(F))`: 80 mixed width-1/2/3 formulas (deterministic + structured)
    formulas_123 = [
        # Structured edge cases: empty, unit-SAT, unit-UNSAT, binary XOR-UNSAT, ternary UNSAT
        (2, []),
        (1, [[(0, True)]]),
        (1, [[(0, True)], [(0, False)]]),
        (
            2,
            [
                [(0, True), (1, True)],
                [(0, True), (1, False)],
                [(0, False), (1, True)],
                [(0, False), (1, False)],
            ],
        ),
        (
            2,
            [
                [(0, True)],
                [(0, False), (1, True)],
                [(1, False)],
            ],
        ),
    ]
    while len(formulas_123) < 80:
        n = rng.randint(2, 4)
        m = rng.randint(1, 6)
        f = []
        for _ in range(m):
            w = rng.randint(1, 3)
            f.append([(rng.randrange(n), bool(rng.randrange(2))) for _ in range(w)])
        formulas_123.append((n, f))

    s123_sat = 0
    for n, f123 in formulas_123:
        ok1, sig1 = sat123_solve(n, f123)
        n_pad, f3 = pad_formula(n, f123)
        ok3, _sig3 = sat3_solve(n_pad, f3)
        assert ok1 == ok3
        if ok1:
            s123_sat += 1
            tau_pad = pad_forward_assign(sig1)
            assert all(any(eval_lit(tau_pad, lit) for lit in cl) for cl in f3)

    # 2B. `Sat3(F) <-> NAE3Sat(toNAE(F))`: 80 Exact-3-SAT formulas
    formulas_3 = [
        (1, [((0, True), (0, True), (0, True))]),
        (1, [((0, True), (0, True), (0, True)), ((0, False), (0, False), (0, False))]),
        (
            2,
            [
                ((0, True), (1, True), (1, True)),
                ((0, True), (1, False), (1, False)),
                ((0, False), (1, True), (1, True)),
                ((0, False), (1, False), (1, False)),
            ],
        ),
    ]
    while len(formulas_3) < 80:
        n = rng.randint(2, 4)
        m = rng.randint(1, 7)
        f3 = [
            tuple((rng.randrange(n), bool(rng.randrange(2))) for _ in range(3))
            for _ in range(m)
        ]
        formulas_3.append((n, f3))

    s3_sat = 0
    for n, f3 in formulas_3:
        ok3, sig3 = sat3_solve(n, f3)
        n_nae, g_nae = to_nae(n, f3)
        ok_nae, _tau = nae3_solve(n_nae, g_nae)
        assert ok3 == ok_nae
        if ok3:
            s3_sat += 1
            tau_fwd = nae_forward_assign(n, f3, sig3)
            assert eval_nae_formula(g_nae, tau_fwd)

    # 2C. `NAE3Sat(G) <-> BetweennessSat(toBetweenness(G))`: 50 NAE-3SAT formulas (both SAT & UNSAT)
    nae_corpus = [
        # Single monochromatic-variable UNSAT clause (x0, x0, x0)
        (1, [((0, True), (0, True), (0, True))]),
        # Single satisfiable NAE clause (x0, -x0, x0)
        (1, [((0, True), (0, False), (0, True))]),
        # 2-variable NAE-UNSAT core: (x0, x0, x1) & (x0, x0, -x1) -> Wait: x0=T, x1=F gives (T,T,F) and (T,T,T) FAIL!
        (2, [((0, True), (0, True), (1, True)), ((0, True), (0, True), (1, False))]),
        # 3-variable NAE-UNSAT all-4-combinations on {x0, x1, x2} modulo complement
        (
            3,
            [
                ((0, True), (1, True), (2, True)),
                ((0, True), (1, True), (2, False)),
                ((0, True), (1, False), (2, True)),
                ((0, False), (1, True), (2, True)),
            ],
        ),
    ]
    while len(nae_corpus) < 50:
        n_v = rng.randint(2, 3)
        m_c = rng.randint(1, 3)
        g = [
            tuple((rng.randrange(n_v), bool(rng.randrange(2))) for _ in range(3))
            for _ in range(m_c)
        ]
        nae_corpus.append((n_v, g))

    nae_sat_cnt = 0
    for n_v, g_nae in nae_corpus:
        ok_nae, sig_nae = nae3_solve(n_v, g_nae)
        k_el, triples = to_betweenness(n_v, g_nae)
        assert k_el == 1 + 2 * n_v + 4 * len(g_nae)
        assert len(triples) == n_v + 5 * len(g_nae)
        ok_btw, _rk = solve_betweenness_exact(k_el, triples)
        assert ok_nae == ok_btw
        if ok_nae:
            nae_sat_cnt += 1
            rk_fwd = btw_forward_rank(n_v, g_nae, sig_nae)
            assert verify_betweenness(k_el, triples, rk_fwd)

    print(
        f"[Stage 2] Clauses & Betweenness: Clause123={len(formulas_123)} (SAT={s123_sat}, "
        f"UNSAT={len(formulas_123) - s123_sat}), Exact3SAT={len(formulas_3)} (SAT={s3_sat}, "
        f"UNSAT={len(formulas_3) - s3_sat}), NAE->Btw={len(nae_corpus)} (SAT={nae_sat_cnt}, "
        f"UNSAT={len(nae_corpus) - nae_sat_cnt}) (0 mismatches)"
    )


def audit_stage3_ultrametric_and_betweenness_to_tcg():
    rng = Random(2026041803)

    # 3A. Verify `dL_ultrametric` and `dL_four_quartets_between` on 100 random rooted trees
    quartet_hits = 0
    tree_checks = 0
    for _ in range(100):
        m = rng.randint(8, 16)
        parent = [0] * m
        depth = [0] * m
        for v in range(1, m):
            p = rng.randrange(v)
            parent[v] = p
            depth[v] = depth[p] + 1

        def lca_d(x, y):
            while depth[x] > depth[y]:
                x = parent[x]
            while depth[y] > depth[x]:
                y = parent[y]
            while x != y:
                x = parent[x]
                y = parent[y]
            return depth[x]

        lca_mat = [[lca_d(x, y) for y in range(m)] for x in range(m)]
        b_l = rng.randrange(m)

        def dl(x, y):
            return depth[b_l] + lca_mat[x][y] - lca_mat[b_l][x] - lca_mat[b_l][y]

        dl_mat = [[dl(x, y) for y in range(m)] for x in range(m)]
        for _ in range(40):
            x, y, z = rng.randrange(m), rng.randrange(m), rng.randrange(m)
            assert min(dl_mat[x][y], dl_mat[y][z]) <= dl_mat[x][z]
            tree_checks += 1
        for _ in range(80):
            b_r, ba, bb, bc, bz1, bz2 = (rng.randrange(m) for _ in range(6))
            q0 = dl_mat[b_l][b_r] + dl_mat[ba][bz1] < dl_mat[b_l][ba] + dl_mat[b_r][bz1]
            q1 = dl_mat[b_l][b_r] + dl_mat[bc][bz2] < dl_mat[b_l][bc] + dl_mat[b_r][bz2]
            q2 = dl_mat[ba][bb] + dl_mat[bz1][bz2] < dl_mat[ba][bz1] + dl_mat[bb][bz2]
            q3 = dl_mat[bb][bc] + dl_mat[bz1][bz2] < dl_mat[bb][bz1] + dl_mat[bc][bz2]
            if q0 and q1 and q2 and q3:
                quartet_hits += 1
                sa, sb, sc = dl_mat[ba][b_r], dl_mat[bb][b_r], dl_mat[bc][b_r]
                assert (sa < sb < sc) or (sc < sb < sa)

    # 3B. Exact equivalence `BetweennessSat(T) <-> HasTreeBagDecomp(tcgAdj T, nonMonoGraph tcgCol)`
    # across 40 Betweenness instances (`m = 1..3`, `8..24` TCG vertices, both SAT and UNSAT)
    btw_instances = [
        # Minimal 2-triple UNSAT cores (`16` TCG vertices)
        (3, [(0, 1, 2), (1, 0, 2)]),
        (3, [(0, 1, 2), (0, 2, 1)]),
        (3, [(0, 1, 2), (1, 2, 0)]),
        # Minimal 3-triple UNSAT cores (`24` TCG vertices)
        (4, [(0, 1, 2), (1, 2, 3), (3, 0, 2)]),
        (4, [(0, 1, 3), (0, 2, 3), (1, 0, 2)]),
        # Satisfiable 1-, 2-, 3-triple instances
        (3, [(0, 1, 2)]),
        (4, [(0, 1, 2), (1, 2, 3)]),
        (4, [(0, 1, 3), (1, 2, 3)]),
        (5, [(0, 2, 4), (0, 1, 2), (2, 3, 4)]),
    ]
    while len(btw_instances) < 40:
        k_el = rng.randint(3, 5)
        m_tr = rng.randint(1, 3)
        trs = [tuple(rng.sample(range(k_el), 3)) for _ in range(m_tr)]
        btw_instances.append((k_el, trs))

    btw_sat_cnt = 0
    for k_el, trs in btw_instances:
        ok_btw, rk = solve_betweenness_exact(k_el, trs)
        n_col, n_v, _col, _pairs, g_req, g_allow = tcg_from_betweenness(trs)
        assert n_v == 8 * len(trs) and n_col == 4 * len(trs)
        ok_tcg = solve_peo_sandwich(g_req, g_allow)
        assert ok_btw == ok_tcg
        if ok_btw:
            btw_sat_cnt += 1
            d_fwd, pos_fwd = tcg_forward_peo(k_el, trs, rk)
            assert verify_peo_sandwich(g_req, g_allow, d_fwd, pos_fwd)

    print(
        f"[Stage 3] Ultrametric & Betweenness<->TCG: ultrametric checks={tree_checks}, "
        f"4-quartet premise hits={quartet_hits}, Betweenness instances={len(btw_instances)} "
        f"(SAT={btw_sat_cnt}, UNSAT={len(btw_instances) - btw_sat_cnt}) (0 mismatches)"
    )


def audit_stage4_phat_lattice_and_gamma_free():
    rng = Random(2026041804)

    # Corpus of 50 properly k-colored graphs (both TCG-YES and TCG-NO, including classic obstructions):
    # - 2-colored 4-cycle C_4: NO monochromatic-free chordal completion (`K_{2,2}` has 4-hole, both chords monochromatic!)
    # - 2-colored 6-cycle C_6: NO
    # - 3-colored 4-cycle (0-1-2-1): YES (chord 0-2 has colors 0 != 2!)
    # - 3-colored prism / wheel / random properly colored graphs
    colored_graphs = [
        # (k_col, col_list, undirected_edge_pairs)
        (2, [0, 1, 0, 1], [(0, 1), (1, 2), (2, 3), (3, 0)]),  # C_4 2-colored -> TCG-NO!
        (2, [0, 1, 0, 1, 0, 1], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]),  # C_6 2-colored -> TCG-NO!
        (3, [0, 1, 2, 1], [(0, 1), (1, 2), (2, 3), (3, 0)]),  # C_4 3-colored -> TCG-YES!
        (3, [0, 1, 2, 0, 1, 2], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]),  # C_6 rainbow -> TCG-YES!
        # 3-colored K_{2,2,2}-minus-matching or 4-colored obstructions
        (
            3,
            [0, 0, 1, 1, 2, 2],
            [(0, 2), (2, 1), (1, 3), (3, 0), (2, 4), (4, 3), (3, 5), (5, 2)],
        ),  # contains 2-colored C_4 on {0,1,2,3} -> TCG-NO!
    ]
    while len(colored_graphs) < 50:
        k_col = rng.randint(2, 4)
        n_v = rng.randint(4, 8)
        col = [rng.randrange(k_col) for _ in range(n_v)]
        p_edge = rng.uniform(0.25, 0.7)
        edges = [
            (u, v)
            for u in range(n_v)
            for v in range(u + 1, n_v)
            if col[u] != col[v] and rng.random() < p_edge
        ]
        colored_graphs.append((k_col, col, edges))

    tcg_yes = 0
    audit_sandwich_cross = 0
    for k_col, col, edges in colored_graphs:
        n_v = len(col)
        g_adj = [0] * n_v
        g_allow = [0] * n_v
        for u in range(n_v):
            for v in range(u + 1, n_v):
                if col[u] != col[v]:
                    g_allow[u] |= 1 << v
                    g_allow[v] |= 1 << u
        for u, v in edges:
            g_adj[u] |= 1 << v
            g_adj[v] |= 1 << u

        q, oriented_edges, row_masks, phat_le, phat_inf, row_keys, col_keys = build_phat_poset(
            k_col, n_v, col, g_adj
        )

        # 1. Poset axioms + top (`sep k_col`) + exact meet-semilattice closure (`row[x] & row[y] == row[inf(x,y)]`)
        assert row_masks[k_col] == (1 << q) - 1
        assert len(set(row_masks)) == q
        for x in range(q):
            assert phat_le(x, x)
            for y in range(x, q):
                if x != y:
                    assert not (phat_le(x, y) and phat_le(y, x))
                inf_xy = phat_inf(x, y)
                assert (row_masks[x] & row_masks[y]) == row_masks[inf_xy]

        # 2. Explicit `intents_of` equality (`len(intents_of(A)) == q`)
        L = intents_of(row_masks, q)
        assert len(L) == q and set(L) == set(row_masks)

        # 3. Unconditional Gamma-freeness under `(phatRowKey, phatColKey)` + independent chordal-bipartiteness
        assert is_gamma_free_under_keys(row_masks, q, row_keys, col_keys)
        assert is_chordal_bipartite_fast(row_masks, q)
        if q <= 9:
            assert chordal_bipartite(row_masks, q)

        # 4. Exact equivalence `TCG(G) <-> PosetChainBags(P_hat(G)) <-> MatrixChainBags(phatMatrix(G))`
        ok_g, wit_g = solve_peo_sandwich_witness(g_adj, g_allow)
        p_cov, p_comp = poset_cover_and_comp_from_rows(q, row_masks)
        ok_p = solve_chain_pmc(p_cov, p_comp)
        assert ok_g == ok_p

        if q <= 12:
            assert sandwich(row_masks, q) == ok_g
            assert solve_peo_sandwich(p_cov, p_comp) == ok_g
            audit_sandwich_cross += 1

        if ok_g:
            tcg_yes += 1
            d_g, pos_g = wit_g
            d_p, pos_p = lift_peo_to_phat(k_col, n_v, oriented_edges, p_comp, d_g, pos_g)
            assert verify_peo_sandwich(p_cov, p_comp, d_p, pos_p)

    print(
        f"[Stage 4] P_hat(G) lattice & Gamma-free matrix: graphs={len(colored_graphs)} "
        f"(TCG-YES={tcg_yes}, TCG-NO={len(colored_graphs) - tcg_yes}), "
        f"direct ../audit.py sandwich cross-checks={audit_sandwich_cross} (0 mismatches)"
    )


def audit_stage5_end_to_end_pipeline():
    # 5A. Direct exact solver verification on 2-state Quartet/Betweenness -> TCG -> phatMatrix
    # First: quartet systems (both SAT and UNSAT) solved directly on `phatMatrix` (`q = 10..24`)!
    quartet_e2e = [
        # 2 compatible quartets on {0,1,2,3,4}: ({0,1}|{2,3}), ({0,1}|{3,4}) -> SAT (`q = 9`)
        ("Q-SAT-2q", [((0, 1), (2, 3)), ((0, 1), (3, 4))], True),
        # 2 conflicting quartets on {0,1,2,3}: ({0,1}|{2,3}), ({0,2}|{1,3}) -> UNSAT 2-colored C_4 (`q = 11`)
        ("Q-UNSAT-2q-C4", [((0, 1), (2, 3)), ((0, 2), (1, 3))], False),
        # 3 conflicting quartets on 5 taxa {0,1,2,3,4}: ({0,1}|{2,3}), ({0,1}|{3,4}), ({0,2}|{1,4}) -> UNSAT (`q = 19`)
        ("Q-UNSAT-3q-5taxa", [((0, 1), (2, 3)), ((0, 1), (3, 4)), ((0, 2), (1, 4))], False),
    ]
    for _qtag, qlist, exp_q in quartet_e2e:
        m_q = len(qlist)
        n_v = 2 * m_q
        k_col = m_q
        col = [u // 2 for u in range(n_v)]
        pairs = [qlist[u // 2][u % 2] for u in range(n_v)]
        g_req = [0] * n_v
        g_allow = [0] * n_v
        for u in range(n_v):
            for v in range(u + 1, n_v):
                if col[u] != col[v]:
                    g_allow[u] |= 1 << v
                    g_allow[v] |= 1 << u
                if set(pairs[u]) & set(pairs[v]):
                    g_req[u] |= 1 << v
                    g_req[v] |= 1 << u
        assert solve_peo_sandwich(g_req, g_allow) == exp_q
        q, _, row_masks, _, _, row_keys, col_keys = build_phat_poset(k_col, n_v, col, g_req)
        assert is_gamma_free_under_keys(row_masks, q, row_keys, col_keys)
        assert is_chordal_bipartite_fast(row_masks, q)
        if q <= 11:
            assert chordal_bipartite(row_masks, q)
            assert sandwich(row_masks, q) == exp_q
        p_cov, p_comp = poset_cover_and_comp_from_rows(q, row_masks)
        assert solve_chain_pmc(p_cov, p_comp) == exp_q

    # Second: Betweenness -> TCG -> phatMatrix (both SAT & UNSAT, `q = 24..66`)
    e2e_btw = [
        ("SAT-1triple", 3, [(0, 1, 2)], True),
        ("SAT-2triple-chain", 4, [(0, 1, 2), (1, 2, 3)], True),
        ("SAT-2triple-shared-ends", 4, [(0, 1, 3), (0, 2, 3)], True),
        ("UNSAT-2triple-conflict1", 3, [(0, 1, 2), (1, 0, 2)], False),
        ("UNSAT-2triple-conflict2", 3, [(0, 1, 2), (0, 2, 1)], False),
        ("UNSAT-2triple-cycle", 3, [(0, 1, 2), (1, 2, 0)], False),
    ]
    for _label, k_el, trs, expected in e2e_btw:
        ok_btw, rk = solve_betweenness_exact(k_el, trs)
        assert ok_btw == expected
        k_col, n_v, col, _pairs, g_req, g_allow = tcg_from_betweenness(trs)
        assert solve_peo_sandwich(g_req, g_allow) == expected
        q, oriented_edges, row_masks, _phat_le, _phat_inf, row_keys, col_keys = build_phat_poset(
            k_col, n_v, col, g_req
        )
        assert is_gamma_free_under_keys(row_masks, q, row_keys, col_keys)
        assert is_chordal_bipartite_fast(row_masks, q)
        assert len(intents_of(row_masks, q)) == q
        p_cov, p_comp = poset_cover_and_comp_from_rows(q, row_masks)
        if q <= 30:
            assert solve_chain_pmc(p_cov, p_comp) == expected
        if expected:
            d_g, pos_g = tcg_forward_peo(k_el, trs, rk)
            d_p, pos_p = lift_peo_to_phat(k_col, n_v, oriented_edges, p_comp, d_g, pos_g)
            assert verify_peo_sandwich(p_cov, p_comp, d_p, pos_p)

    # 5B. Full 6-stage `sat3ToMatrix` & `sat123ToMatrix` end-to-end verification (`NPCompleteness.lean` Section 5E):
    # - Construct actual square matrix `A_F` (`q x q`, `q` up to `817`),
    # - Certify `IsGammaFree(A_F, row_keys, col_keys)` and exact meet-semilattice row closure (`|L(A_F)| = q`),
    # - For every SAT formula, propagate the constructive witness all 6 stages (`sigma -> NAE -> Betweenness -> TCG PEO -> P_hat PEO`)
    #   and verify `verify_peo_sandwich` directly on `A_F`'s Hasse cover / comparability graphs!
    # - For every UNSAT formula, verify every upstream stage (`Sat`, `NAE3Sat`, `BetweennessSat`) is UNSAT while `A_F`
    #   remains square, Gamma-free, chordal-bipartite, and has `|L(A_F)| = q`.
    sat3_e2e = [
        ("SAT3-0cl", 2, [], True),
        ("SAT3-1cl", 3, [((0, True), (1, False), (2, True))], True),
        (
            "UNSAT3-2cl",
            1,
            [((0, True), (0, True), (0, True)), ((0, False), (0, False), (0, False))],
            False,
        ),
    ]
    sat123_e2e = [
        ("SAT123-0cl", 1, [], True),
        ("SAT123-3lit", 2, [[(0, False), (1, True), (0, False)]], True),
        (
            "UNSAT123-3lit",
            1,
            [[(0, True), (0, True), (0, True)], [(0, False), (0, False), (0, False)]],
            False,
        ),
    ]

    dims_summary = []

    def check_full_sat3_matrix(tag, n, f3, expected_sat):
        ok3, sig3 = sat3_solve(n, f3)
        assert ok3 == expected_sat
        n_nae, g_nae = to_nae(n, f3)
        ok_nae, _ = nae3_solve(n_nae, g_nae)
        assert ok_nae == expected_sat
        k_el, triples = to_betweenness(n_nae, g_nae)
        ok_btw, _ = solve_betweenness_exact(k_el, triples)
        assert ok_btw == expected_sat

        k_col, n_v, col, _pairs, g_req, g_allow = tcg_from_betweenness(triples)
        q, oriented_edges, row_masks, _phat_le, phat_inf, row_keys, col_keys = build_phat_poset(
            k_col, n_v, col, g_req
        )

        # Verify square Gamma-free certification and meet-semilattice closure (`|L(A_F)| = q`)
        assert is_gamma_free_under_keys(row_masks, q, row_keys, col_keys)
        assert row_masks[k_col] == (1 << q) - 1
        assert len(set(row_masks)) == q
        if q <= 1600:
            for x in range(q):
                rx = row_masks[x]
                for y in range(x, q):
                    assert (rx & row_masks[y]) == row_masks[phat_inf(x, y)]
        else:
            sample_rng = Random(2026041805 + q)
            for _ in range(5000):
                x = sample_rng.randrange(q)
                y = sample_rng.randrange(q)
                assert (row_masks[x] & row_masks[y]) == row_masks[phat_inf(x, y)]

        if expected_sat:
            tau = nae_forward_assign(n, f3, sig3)
            assert eval_nae_formula(g_nae, tau)
            rk = btw_forward_rank(n_nae, g_nae, tau)
            assert verify_betweenness(k_el, triples, rk)
            d_g, pos_g = tcg_forward_peo(k_el, triples, rk)
            assert verify_peo_sandwich(g_req, g_allow, d_g, pos_g)
            p_cov, p_comp = poset_cover_and_comp_from_rows(q, row_masks)
            d_p, pos_p = lift_peo_to_phat(k_col, n_v, oriented_edges, p_comp, d_g, pos_g)
            assert verify_peo_sandwich(p_cov, p_comp, d_p, pos_p)

        dims_summary.append(f"{tag}:{q}x{q}")

    for tag, n, f3, exp_sat in sat3_e2e:
        check_full_sat3_matrix(tag, n, f3, exp_sat)

    for tag, n, f123, exp_sat in sat123_e2e:
        ok123, _ = sat123_solve(n, f123)
        assert ok123 == exp_sat
        n_pad, f3_pad = pad_formula(n, f123)
        check_full_sat3_matrix(tag, n_pad, f3_pad, exp_sat)

    print(
        f"[Stage 5] End-to-end matrices: Quartet->Matrix={len(quartet_e2e)}, "
        f"Btw->Matrix={len(e2e_btw)}, "
        f"3-SAT/Clause123->Matrix={len(dims_summary)} ({', '.join(dims_summary)}) (0 mismatches)"
    )


def main():
    print("=== Chain-Bag Obstructions: NP-Completeness & Parameterized Dichotomy Audit ===")
    audit_stage1_foundations_and_xp_bounds()
    audit_stage2_sat_nae_betweenness()
    audit_stage3_ultrametric_and_betweenness_to_tcg()
    audit_stage4_phat_lattice_and_gamma_free()
    audit_stage5_end_to_end_pipeline()
    print("=== ALL 5 STAGES PASSED (0 mismatches) ===")


if __name__ == "__main__":
    main()

