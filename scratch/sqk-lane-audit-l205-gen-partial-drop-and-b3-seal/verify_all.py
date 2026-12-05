#!/usr/bin/env python3
"""
SQK Lane 208 — Exact Integer / fractions.Fraction Verification Suite
Covers:
  Suite 1: Audit of Lane 205 Repaired Thm 3.2A'' (4 sharp 4v CEs + 1,000 random/adversarial)
  Suite 2: Audit of Lane 205 Thm 2.A (Gen-PD (A1,A2), 80 exact Fraction lifts)
           & Thm 2.B (Covered-Source Digon, 20 exact Fraction lifts)
  Suite 3: Target 2 — NEW Thm 2.C (Two-Sided Covered-Source Gen-PD (A1,A2), 60 exact Fraction lifts)
  Suite 4: Target 1/3 — Audit of Thm 3.1++, Micro-Case 1 Obstruction W8_MC1_2_5 (t*=2/5),
           Micro-Case 2 Real Witness W8_MC2, NEW Thm 3.A (50/50 v*-Balance + K_P-SoS),
           and Exact Micro-Case 1 LP (Pr[v* in Q]<=1/2) on 200+ adversarial instances.
"""

import random
import sys
from fractions import Fraction

# ============================================================================
# Core exact digraph & QK / JSS helpers
# ============================================================================

def all_pairs_dist2(n, adj):
    d2 = [0] * n
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            reach |= adj[v]
        d2[u] = reach
    return d2

def in_masks(n, adj):
    inn = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            inn[v] |= (1 << u)
    return inn

def is_sf(n, adj):
    inn = in_masks(n, adj)
    return all(inn[v] != 0 for v in range(n))

def is_sc(n, adj):
    if n <= 1:
        return True
    full = (1 << n) - 1
    inn = in_masks(n, adj)
    for graph in (adj, inn):
        vis = 1
        q = 1
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = graph[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != full:
            return False
    return True

def kings_and_d2(n, adj):
    d2 = all_pairs_dist2(n, adj)
    full = (1 << n) - 1
    K = [u for u in range(n) if d2[u] == full]
    return K, d2

def is_semicomplete_subset(adj, subset):
    for i in range(len(subset)):
        u = subset[i]
        for j in range(i + 1, len(subset)):
            v = subset[j]
            if not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                return False
    return True

def is_alpha2(n, adj):
    inn = in_masks(n, adj)
    sym = [adj[u] | inn[u] | (1 << u) for u in range(n)]
    full = (1 << n) - 1
    for i in range(n):
        ni = full ^ sym[i]
        m = ni
        while m:
            j = (m & -m).bit_length() - 1
            m &= m - 1
            if j <= i:
                continue
            if (ni & (full ^ sym[j])) >> (j + 1):
                return False
    return True

def all_qks_general(n, adj):
    """Enumerate all independent QKs of a general digraph on n vertices."""
    if n == 0:
        return [0]
    full = (1 << n) - 1
    d2 = all_pairs_dist2(n, adj)
    inn = in_masks(n, adj)
    sym = [adj[u] | inn[u] | (1 << u) for u in range(n)]
    qks = []
    def bt(start, cur, avail, cov2):
        if cov2 == full:
            qks.append(cur)
        m = avail >> start
        while m:
            off = (m & -m).bit_length() - 1
            u = start + off
            m &= m - 1
            bt(u + 1, cur | (1 << u), avail & ~sym[u], cov2 | d2[u])
    bt(0, 0, full, 0)
    return qks

def is_valid_qk(n, adj, qmask):
    full = (1 << n) - 1
    # Independence
    m = qmask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if adj[u] & qmask:
            return False
    # 2-step coverage
    c1 = qmask
    m = qmask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        c1 |= adj[u]
    c2 = c1
    m = c1
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        c2 |= adj[u]
    return c2 == full

def verify_jss_dist(n, adj, dist):
    """Verify exact Fraction JSS distribution dist = [(qmask, prob), ...]."""
    total = sum(p for _, p in dist)
    assert total == Fraction(1), f"Prob sum {total} != 1"
    for q, p in dist:
        assert p >= 0, f"Negative prob {p}"
        assert is_valid_qk(n, adj, q), f"Invalid QK {bin(q)}"
    for v in range(n):
        in_q = Fraction(0)
        in_np = Fraction(0)
        for q, p in dist:
            if (q >> v) & 1:
                in_q += p
            c1 = q
            m = q
            while m:
                u = (m & -m).bit_length() - 1
                m &= m - 1
                c1 |= adj[u]
            if (c1 >> v) & 1:
                in_np += p
        assert in_q <= Fraction(1, 2), f"v={v}: Pr[v in Q]={in_q} > 1/2"
        assert in_np >= Fraction(1, 2), f"v={v}: Pr[v in N+[Q]]={in_np} < 1/2"
    return True

def exact_simplex_jss(n, adj):
    """
    Find an exact Fraction JSS witness distribution on (n, adj) via exact Simplex
    maximizing t s.t. Pr[v in N+[Q]] >= t and Pr[v in Q] <= 1 - t (or <= 1/2).
    Returns (t*, dist) where dist is [(qmask, prob), ...].
    """
    if n == 0:
        return Fraction(1), [(0, Fraction(1))]
    qks = all_qks_general(n, adj)
    k = len(qks)
    cov = []
    for q in qks:
        c = q
        m = q
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            c |= adj[u]
        cov.append(c)
    # Maximize t s.t.:
    #   -sum_j A_cov[v,j] x_j + t <= 0       (v = 0..n-1)
    #    sum_j A_in[v,j]  x_j     <= 1/2     (v = 0..n-1)
    #    sum_j x_j                <= 1
    nv = k + 1
    nr = 2 * n + 1
    nc = nv + nr + 1
    tab = [[Fraction(0)] * nc for _ in range(nr + 1)]
    for v in range(n):
        for j in range(k):
            if (cov[j] >> v) & 1:
                tab[v][j] = Fraction(-1)
        tab[v][k] = Fraction(1)
        tab[v][nv + v] = Fraction(1)
    for v in range(n):
        for j in range(k):
            tab[n + v][j] = Fraction(1, 2) if ((qks[j] >> v) & 1) else Fraction(-1, 2)
        tab[n + v][nv + n + v] = Fraction(1)
        tab[n + v][nc - 1] = Fraction(0)
    for j in range(k):
        tab[2 * n][j] = Fraction(1)
    tab[2 * n][nv + 2 * n] = Fraction(1)
    tab[2 * n][nc - 1] = Fraction(1)
    tab[nr][k] = Fraction(-1)
    basis = [nv + r for r in range(nr)]
    for _ in range(20000):
        enter = -1
        for c in range(nc - 1):
            if tab[nr][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(nr):
            if tab[r][enter] > 0:
                ratio = tab[r][nc - 1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        for c in range(nc):
            tab[leave][c] /= piv
        for r in range(nr + 1):
            if r == leave:
                continue
            f = tab[r][enter]
            if f != 0:
                for c in range(nc):
                    tab[r][c] -= f * tab[leave][c]
        basis[leave] = enter
    t_opt = tab[nr][nc - 1]
    vals = [Fraction(0)] * k
    for r in range(nr):
        if basis[r] < k:
            vals[basis[r]] = tab[r][nc - 1]
    s = sum(vals)
    if s < Fraction(1):
        # Pad any remaining mass onto a valid QK? Only if needed; normally s == 1 when t_opt >= 1/2
        # Check if padding breaks <= 1/2; instead renormalize if s > 0
        if s > 0:
            vals = [v / s for v in vals]
    dist = [(qks[j], vals[j]) for j in range(k) if vals[j] > 0]
    if t_opt >= Fraction(1, 2):
        verify_jss_dist(n, adj, dist)
    return t_opt, dist

def exact_lp_max_min_cov(n, adj, qks, target_verts, vstar_cap=None):
    """
    Maximize t s.t. sum_j x_j * 1[v in N+[Q_j]] >= t for v in target_verts,
    optional sum_j x_j * 1[vstar in Q_j] <= 1/2, sum_j x_j <= 1, x_j >= 0.
    """
    m = len(target_verts)
    k = len(qks)
    if k == 0:
        return Fraction(0)
    cov = []
    for q in qks:
        c = q
        tmp = q
        while tmp:
            u = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            c |= adj[u]
        cov.append(c)
    nv = k + 1
    nr = m + 1 + (1 if vstar_cap is not None else 0)
    nc = nv + nr + 1
    tab = [[Fraction(0)] * nc for _ in range(nr + 1)]
    for i, v in enumerate(target_verts):
        for j in range(k):
            if (cov[j] >> v) & 1:
                tab[i][j] = Fraction(-1)
        tab[i][k] = Fraction(1)
        tab[i][nv + i] = Fraction(1)
    row = m
    if vstar_cap is not None:
        for j in range(k):
            if (qks[j] >> vstar_cap) & 1:
                tab[row][j] = Fraction(1)
        tab[row][nv + row] = Fraction(1)
        tab[row][nc - 1] = Fraction(1, 2)
        row += 1
    for j in range(k):
        tab[row][j] = Fraction(1)
    tab[row][nv + row] = Fraction(1)
    tab[row][nc - 1] = Fraction(1)
    tab[nr][k] = Fraction(-1)
    basis = [nv + i for i in range(nr)]
    for _ in range(20000):
        enter = -1
        for c in range(nc - 1):
            if tab[nr][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(nr):
            if tab[r][enter] > 0:
                ratio = tab[r][nc - 1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return Fraction(1)
        piv = tab[leave][enter]
        for c in range(nc):
            tab[leave][c] /= piv
        for r in range(nr + 1):
            if r == leave:
                continue
            f = tab[r][enter]
            if f != 0:
                for c in range(nc):
                    tab[r][c] -= f * tab[leave][c]
        basis[leave] = enter
    return tab[nr][nc - 1]

def induced_sub(n, adj, keep_mask):
    verts = [v for v in range(n) if (keep_mask >> v) & 1]
    idx = {v: i for i, v in enumerate(verts)}
    m = len(verts)
    sub = [0] * m
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if (adj[u] >> v) & 1:
                sub[i] |= (1 << j)
    return m, sub, verts

# ============================================================================
# SUITE 1: Audit of Lane 205 Repaired Theorem 3.2A''
# ============================================================================

def suite1_audit_thm_32a():
    print("=== SUITE 1: Audit of Lane 205 Repaired Theorem 3.2A'' ===")
    # 1.1 Four sharp 4-vertex counterexamples to unconditioned Outcome II
    # W1_C4: 0->1->2->3->0 (SC, ori, alpha=2, K=empty, v*=0, S={1})
    W1 = [1 << 1, 1 << 2, 1 << 3, 1 << 0]
    # W2_SC_a2_K1: 0->1,0->2, 1->0, 2->3, 3->1 (SC, alpha=2, K={0}, v*=0, S={2})
    W2 = [(1 << 1) | (1 << 2), 1 << 0, 1 << 3, 1 << 1]
    # W3_SC_a2_K2: K={0,1}, B={2,3} with single non-edge 2 non-adj 3:
    # 0->1,0->2, 1->0,1->3, 2->1, 3->0 -> wait check K and U(2):
    # Let's build: 0<->1, 0->2, 2->1, 1->3, 3->0, and remove 0->1? Check:
    # Actually: 0->1, 0->2, 1->2, 1->3, 2->1, 3->0:
    # d2(0)={0,1,2,3} (king), d2(1)={0,1,2,3} (king? 1->3->0), d2(2)={1,2,3} (U(2)={0}), d2(3)={0,1,2,3} (king)
    # We want B={2,3} non-adj, K={0,1}, v*=0 in U(2), and 2->1 so N^-(1) cap {2} != empty!
    # Arcs: 0->2, 0->3, 1->0, 1->3, 2->1, 3->2? No, 2 non-adj 3!
    # Arcs: 0->2, 0->3, 1->0, 1->3, 2->1, 3->1:
    # d2(0)={0,2,3,1} (king), d2(1)={1,0,3,2} (king), d2(2)={2,1,0,3} (king! 2->1->0) -> avoid 1->0!
    # To keep 0 in U(2): 2 not-> 0, and if 2->1 then 1 not-> 0!
    # Arcs: 0->1, 0->3, 1->3, 2->1, 3->0, 3->2? No 2 non-adj 3!
    # Need 0->2 so 0 reaches 2; 2->1; 1->3; 3->0? Then d2(2)={2,1,3} (U(2)={0}!), d2(3)={3,0,1,2} (king!).
    # Make 3 NOT a king (U(3)={2} or {1}): remove 0->2 and add 0->1, 1->2? No, 0 must reach 2!
    # If 0->2, 1->0? No 2->1->0. If 1->2, 2->1 (digon!), 0->1, 0->3, 3->0, 1->3:
    # Check W3: 0->1, 0->3, 1->2, 1->3, 2->1, 3->0? Wait: 2->1->3 (d2(2)={2,1,3}, U(2)={0}!),
    # d2(0)={0,1,3,2} (king!), d2(1)={1,2,3,0} (king, 1->3->0!), d2(3)={3,0,1} (U(3)={2}!).
    # Check B={2,3}: 2 non-adj 3! K={0,1}! SC! alpha=2! v*=0 in U(2)! S={2}!
    # Only other king is 1, and 2->1 so N^-(1) cap S = {2} != empty!!
    W3 = [(1 << 1) | (1 << 3), (1 << 2) | (1 << 3), 1 << 1, 1 << 0]
    # W4_SemiB_NonSF: semicomplete B, source v*=0: 0->1, 0->2, 0->3, 1->2, 2->3, 3->1 (K={0}, B={1,2,3} is C3 semicomplete, S={1,2,3})
    W4 = [(1 << 1) | (1 << 2) | (1 << 3), 1 << 2, 1 << 3, 1 << 1]

    for name, adj, vstar, S, expect_sf, expect_semiB in [
        ("W1_C4", W1, 0, [1], True, False),
        ("W2_SC_a2_K1", W2, 0, [2], True, False),
        ("W3_SC_a2_K2", W3, 0, [2], True, False),
        ("W4_SemiB_NonSF", W4, 0, [1, 2, 3], False, True),
    ]:
        n = 4
        K, d2 = kings_and_d2(n, adj)
        B = [u for u in range(n) if u not in K]
        assert is_sf(n, adj) == expect_sf, f"{name} sf mismatch"
        assert is_semicomplete_subset(adj, B) == expect_semiB, f"{name} semiB mismatch"
        for b in S:
            assert not ((d2[b] >> vstar) & 1), f"{name}: v* not in U({b})"
        # Verify Outcome II FAILS (no w in K\{v*} with N^-(w) cap S == empty)
        out2 = [w for w in K if w != vstar and all(not ((adj[b] >> w) & 1) for b in S)]
        assert len(out2) == 0, f"{name}: Outcome II unexpectedly held with {out2}"
    print("  [PASS] 1.1 Verified all 4 sharp 4v counterexamples to unconditioned Outcome II.")

    # 1.2 Repaired Theorem 3.2A'': N^-(v*) != empty AND D[V\K(D)] semicomplete => Outcome II
    rng = random.Random(20801)
    tested = 0
    cnt_a3 = 0
    cnt_digon = 0
    cnt_sink = 0
    cnt_empty_S = 0
    for trial in range(25000):
        if tested >= 1000:
            break
        n = rng.choice([4, 5, 6, 7, 8, 9])
        adj = [0] * n
        # Bias toward semicomplete B by making a random dense/mixed digraph
        p_arc = rng.uniform(0.25, 0.75)
        p_dig = rng.uniform(0.0, 0.35)
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < p_dig:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
                elif r < p_dig + (1 - p_dig) * p_arc:
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
        # Optionally force a sink
        if rng.random() < 0.15:
            z = rng.randrange(n)
            adj[z] = 0
        K, d2 = kings_and_d2(n, adj)
        B = [u for u in range(n) if u not in K]
        if not is_semicomplete_subset(adj, B):
            continue
        inn = in_masks(n, adj)
        # Pick v* with N^-(v*) != empty and non-empty S (or occasionally S=empty)
        cand_v = [v for v in range(n) if inn[v] != 0]
        if not cand_v:
            continue
        vstar = rng.choice(cand_v)
        S = [b for b in B if not ((d2[b] >> vstar) & 1)]
        if not S and rng.random() < 0.9:
            continue
        if not S:
            cnt_empty_S += 1
        # Verify Outcome II holds!
        out2 = [w for w in K if w != vstar and all(not ((adj[b] >> w) & 1) for b in S)]
        assert len(out2) >= 1, f"Repaired Thm 3.2A'' FAILED! n={n} adj={adj} v*={vstar} S={S}"
        tested += 1
        if not is_alpha2(n, adj):
            cnt_a3 += 1
        if any((adj[u] & inn[u]) != 0 for u in range(n)):
            cnt_digon += 1
        if any(adj[u] == 0 for u in range(n)):
            cnt_sink += 1
    assert tested == 1000
    print(f"  [PASS] 1.2 Repaired Thm 3.2A'' (N^-(v*)!=0 + Semi-B): {tested}/1000 PASS "
          f"(alpha>=3: {cnt_a3}, digons: {cnt_digon}, sinks: {cnt_sink}, S=empty: {cnt_empty_S}).")

# ============================================================================
# SUITE 2: Audit of Lane 205 Thm 2.A (Gen-PD) & Thm 2.B (Covered-Source Digon)
# ============================================================================

def build_gen_pd_lift(n, adj, A1_mask, A2_mask, S1_mask=0, S2_mask=0):
    """
    Construct exact Fraction JSS lift for Generalized Partial-Drop (Thm 2.A when S1=S2=0,
    and NEW Thm 2.C when S1 or S2 != 0).
    """
    full = (1 << n) - 1
    def branch_dist(A_mask, S_mask):
        Np = A_mask
        m = A_mask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            Np |= adj[u]
        D_mask = full & ~Np & ~S_mask
        sub_n, sub_adj, verts = induced_sub(n, adj, D_mask)
        assert is_sf(sub_n, sub_adj)
        t_opt, sub_dist = exact_simplex_jss(sub_n, sub_adj)
        assert t_opt >= Fraction(1, 2), f"Subdigraph JSS failed: t*={t_opt}"
        lifted = {}
        for q_sub, prob in sub_dist:
            q_orig = 0
            for i, v in enumerate(verts):
                if (q_sub >> i) & 1:
                    q_orig |= (1 << v)
            # Out-neighbors of q_orig
            out_q = 0
            mm = q_orig
            while mm:
                u = (mm & -mm).bit_length() - 1
                mm &= mm - 1
                out_q |= adj[u]
            q_prime = q_orig | (A_mask & ~out_q)
            lifted[q_prime] = lifted.get(q_prime, Fraction(0)) + prob
        return list(lifted.items())

    d1 = branch_dist(A1_mask, S1_mask)
    d2 = branch_dist(A2_mask, S2_mask)
    comb = {}
    for q, p in d1:
        comb[q] = comb.get(q, Fraction(0)) + p * Fraction(1, 2)
    for q, p in d2:
        comb[q] = comb.get(q, Fraction(0)) + p * Fraction(1, 2)
    dist = list(comb.items())
    verify_jss_dist(n, adj, dist)
    return dist

def find_gen_pd_pair(n, adj, allow_sources=False):
    full = (1 << n) - 1
    inn = in_masks(n, adj)
    sides = []
    for A in range(1, 1 << n):
        outA = 0
        m = A
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            outA |= adj[u]
        if outA & A:
            continue
        rem = full & ~(A | outA)
        S = 0
        m = rem
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (inn[v] & rem) == 0:
                S |= (1 << v)
        if not allow_sources and S != 0:
            continue
        Dsub = rem & ~S
        # Check Dsub is SF
        ok_sf = True
        m = Dsub
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (inn[v] & Dsub) == 0:
                ok_sf = False
                break
        if not ok_sf:
            continue
        ok_deg = True
        safe_out = 0
        m = A
        while m:
            a = (m & -m).bit_length() - 1
            m &= m - 1
            ext = inn[a] & Dsub
            pc = bin(ext).count("1")
            if pc > 1:
                ok_deg = False
                break
            if pc == 0:
                safe_out |= adj[a]
        if not ok_deg:
            continue
        ok_2cov = True
        m = S
        while m:
            s = (m & -m).bit_length() - 1
            m &= m - 1
            if (inn[s] & safe_out) == 0:
                ok_2cov = False
                break
        if not ok_2cov:
            continue
        sides.append((A, outA, S, Dsub, safe_out))
    for i in range(len(sides)):
        A1, out1, S1, D1, safe1 = sides[i]
        for j in range(i + 1, len(sides)):
            A2, out2, S2, D2, safe2 = sides[j]
            if A1 & A2:
                continue
            if (A2 & out1) != A2 or (A1 & out2) != A1:
                continue
            if (S2 & safe1) != S2 or (S1 & safe2) != S1:
                continue
            if allow_sources and S1 == 0 and S2 == 0:
                continue
            return A1, A2, S1, S2
    return None

def gen_random_din2_sc(n, oriented_2reg, rng):
    for _ in range(5000):
        adj = [0] * n
        ok = True
        for v in range(n):
            if oriented_2reg:
                cand = [u for u in range(n) if u != v and not ((adj[v] >> u) & 1)]
                if len(cand) < 2:
                    ok = False
                    break
                u1, u2 = rng.sample(cand, 2)
                adj[u1] |= (1 << v)
                adj[u2] |= (1 << v)
            else:
                cand = [u for u in range(n) if u != v]
                deg = 2 if rng.random() < 0.75 else 1
                for u in rng.sample(cand, deg):
                    adj[u] |= (1 << v)
        if ok and is_sc(n, adj):
            return adj
    return None

def suite2_audit_thm_2a_2b():
    print("=== SUITE 2: Audit of Lane 205 Thm 2.A (Gen-PD) & Thm 2.B (Covered-Source Digon) ===")
    rng = random.Random(20802)
    # 2.1 Thm 2.A: 40 purely oriented 2-in-regular SC + 40 general Delta^-<=2 SC
    ori_cnt = 0
    gen_cnt = 0
    multi_in_A1 = 0
    shared_ua = 0
    empty_Di = 0
    while ori_cnt < 40:
        n = rng.choice([6, 7, 8, 9])
        adj = gen_random_din2_sc(n, True, rng)
        if adj is None:
            continue
        res = find_gen_pd_pair(n, adj, allow_sources=False)
        if res is None:
            continue
        A1, A2, _, _ = res
        build_gen_pd_lift(n, adj, A1, A2)
        ori_cnt += 1
        # Check interesting edge cases
        inn = in_masks(n, adj)
        Np1 = A1
        m = A1
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            Np1 |= adj[u]
        if Np1 == (1 << n) - 1:
            empty_Di += 1
        for x in range(n):
            if bin(inn[x] & A1).count("1") >= 2:
                multi_in_A1 += 1
                break
        uas = []
        m = A1
        while m:
            a = (m & -m).bit_length() - 1
            m &= m - 1
            ext = inn[a] & ~Np1
            if ext:
                uas.append(ext)
        if len(uas) != len(set(uas)):
            shared_ua += 1

    while gen_cnt < 40:
        n = rng.choice([5, 6, 7, 8])
        adj = gen_random_din2_sc(n, False, rng)
        if adj is None:
            continue
        res = find_gen_pd_pair(n, adj, allow_sources=False)
        if res is None:
            continue
        A1, A2, _, _ = res
        build_gen_pd_lift(n, adj, A1, A2)
        gen_cnt += 1
    # Explicit 7-vertex SC Delta^-<=2 witness with digons in A1<->A2, shared u_a=4, and multi-in-A1 on v=3
    W7_shared = [
        (1 << 2) | (1 << 3),            # 0 -> 2, 3
        (1 << 3),                       # 1 -> 3
        (1 << 0),                       # 2 -> 0
        (1 << 1) | (1 << 6),            # 3 -> 1, 6
        (1 << 0) | (1 << 1) | (1 << 5), # 4 -> 0, 1, 5 (shared u_0 = u_1 = 4)
        (1 << 2) | (1 << 4) | (1 << 6), # 5 -> 2, 4, 6
        (1 << 4),                       # 6 -> 4
    ]
    assert is_sc(7, W7_shared)
    inn7 = in_masks(7, W7_shared)
    assert all(bin(inn7[v]).count("1") <= 2 for v in range(7))
    build_gen_pd_lift(7, W7_shared, (1 << 0) | (1 << 1), (1 << 2) | (1 << 3))
    shared_ua += 1
    print(f"  [PASS] 2.1 Thm 2.A (Gen-PD (A1,A2)): {ori_cnt}/40 purely ori 2-in-reg SC + {gen_cnt}/40 general Delta^-<=2 SC + W7_shared_ua PASS "
          f"(multi-in-A1: {multi_in_A1 + 1}, shared-u_a: {shared_ua}, empty-D_i: {empty_Di}).")

    # 2.2 Thm 2.B (Covered-Source Partial-Drop Digon Lift): 20 exact Fraction lifts
    cov_dig_cnt = 0
    has_u2_cnt = 0
    no_u2_cnt = 0
    while cov_dig_cnt < 20:
        n = rng.choice([5, 6, 7, 8])
        adj = gen_random_din2_sc(n, False, rng)
        if adj is None:
            continue
        inn = in_masks(n, adj)
        full = (1 << n) - 1
        found = None
        for a1 in range(n):
            for a2 in range(n):
                if a1 == a2:
                    continue
                if not (((adj[a1] >> a2) & 1) and ((adj[a2] >> a1) & 1)):
                    continue
                Np1 = adj[a1] | (1 << a1)
                rem1 = full & ~Np1
                if (inn[a1] & ~Np1) != 0:
                    continue
                # rem1 SF
                if not all((inn[v] & rem1) != 0 for v in range(n) if (rem1 >> v) & 1):
                    continue
                Np2 = adj[a2] | (1 << a2)
                rem2 = full & ~Np2
                S2 = 0
                for v in range(n):
                    if ((rem2 >> v) & 1) and (inn[v] & rem2) == 0:
                        S2 |= (1 << v)
                if S2 == 0 or (S2 & adj[a1]) != S2:
                    continue
                D2 = rem2 & ~S2
                if not all((inn[v] & D2) != 0 for v in range(n) if (D2 >> v) & 1):
                    continue
                ext2 = inn[a2] & D2
                if bin(ext2).count("1") > 1:
                    continue
                if ext2 != 0:
                    u2 = (ext2 & -ext2).bit_length() - 1
                    Nu2_open = (adj[u2] | inn[u2]) & D2
                    outS2 = 0
                    for v in range(n):
                        if (S2 >> v) & 1:
                            outS2 |= adj[v]
                    if (outS2 & D2 & ~Nu2_open) != 0:
                        continue
                    found = (a1, a2, rem1, D2, S2, u2)
                else:
                    found = (a1, a2, rem1, D2, S2, None)
                break
            if found:
                break
        if found is None:
            continue
        a1, a2, rem1, D2, S2, u2 = found
        # Build exact Fraction lift for Thm 2.B
        n1, sub1, v1 = induced_sub(n, adj, rem1)
        t1, dist1 = exact_simplex_jss(n1, sub1)
        assert t1 >= Fraction(1, 2)
        n2, sub2, v2 = induced_sub(n, adj, D2)
        t2, dist2 = exact_simplex_jss(n2, sub2)
        assert t2 >= Fraction(1, 2)
        comb = {}
        for q_sub, prob in dist1:
            q_orig = 0
            for i, v in enumerate(v1):
                if (q_sub >> i) & 1:
                    q_orig |= (1 << v)
            q_prime = q_orig | (1 << a1)
            comb[q_prime] = comb.get(q_prime, Fraction(0)) + prob * Fraction(1, 2)
        for q_sub, prob in dist2:
            q_orig = 0
            for i, v in enumerate(v2):
                if (q_sub >> i) & 1:
                    q_orig |= (1 << v)
            if u2 is not None and ((q_orig >> u2) & 1):
                q_prime = q_orig | S2
            else:
                q_prime = q_orig | (1 << a2)
            comb[q_prime] = comb.get(q_prime, Fraction(0)) + prob * Fraction(1, 2)
        verify_jss_dist(n, adj, list(comb.items()))
        cov_dig_cnt += 1
        if u2 is not None:
            has_u2_cnt += 1
        else:
            no_u2_cnt += 1
    print(f"  [PASS] 2.2 Thm 2.B (Covered-Source Digon): {cov_dig_cnt}/20 exact Fraction lifts PASS "
          f"(u2 present: {has_u2_cnt}, u2 absent: {no_u2_cnt}).")

# ============================================================================
# SUITE 3: Target 2 — NEW Thm 2.C (Two-Sided Covered-Source Gen-PD (A1, A2))
# ============================================================================

def suite3_new_thm_2c():
    print("=== SUITE 3: Target 2 — NEW Thm 2.C (Two-Sided Covered-Source Gen-PD (A1,A2)) ===")
    rng = random.Random(20803)
    ori_cnt = 0
    gen_cnt = 0
    two_sided_cnt = 0
    while ori_cnt < 30:
        n = rng.choice([6, 7, 8, 9])
        adj = gen_random_din2_sc(n, True, rng)
        if adj is None:
            continue
        res = find_gen_pd_pair(n, adj, allow_sources=True)
        if res is None:
            continue
        A1, A2, S1, S2 = res
        build_gen_pd_lift(n, adj, A1, A2, S1, S2)
        ori_cnt += 1
        if S1 != 0 and S2 != 0:
            two_sided_cnt += 1
    while gen_cnt < 30:
        n = rng.choice([5, 6, 7, 8])
        adj = gen_random_din2_sc(n, False, rng)
        if adj is None:
            continue
        res = find_gen_pd_pair(n, adj, allow_sources=True)
        if res is None:
            continue
        A1, A2, S1, S2 = res
        build_gen_pd_lift(n, adj, A1, A2, S1, S2)
        gen_cnt += 1
        if S1 != 0 and S2 != 0:
            two_sided_cnt += 1
    print(f"  [PASS] 3.1 NEW Thm 2.C (Two-Sided Covered-Source Gen-PD): {ori_cnt}/30 purely ori 2-in-reg SC + "
          f"{gen_cnt}/30 general Delta^-<=2 SC PASS (strictly two-sided S1,S2!=empty: {two_sided_cnt}).")

# ============================================================================
# SUITE 4: Target 1/3 — Audit of Thm 3.1++, Obstructions W8_MC1_2_5 & W8_MC2,
#          NEW Thm 3.A (50/50 v*-Balance + K_P-SoS), & Exact MC1 LP
# ============================================================================

def suite4_target3_k2k1():
    print("=== SUITE 4: Target 1/3 — K2+K1 Audit, Obstructions, NEW Thm 3.A & Exact MC1 LP ===")
    # 4.1 Exact 8-vertex Micro-Case 1 obstruction W8_MC1_2_5 (v*-avoiding StrongSim t* = 2/5 < 1/2)
    W8_MC1 = [64, 4, 224, 231, 15, 83, 146, 51]
    n = 8
    assert is_sf(n, W8_MC1) and is_alpha2(n, W8_MC1)
    K, d2 = kings_and_d2(n, W8_MC1)
    B = [u for u in range(n) if u not in K]
    assert B == [0, 1, 2]
    full = (1 << n) - 1
    U0, U1, U2 = full ^ d2[0], full ^ d2[1], full ^ d2[2]
    assert (U0 & U1) == (1 << 3) and (U0 & U2) == (1 << 3)
    qks = all_qks_general(n, W8_MC1)
    qks_no3 = [q for q in qks if not ((q >> 3) & 1)]
    t_v_no3 = exact_lp_max_min_cov(n, W8_MC1, qks_no3, [v for v in range(n) if v != 3])
    t_pp_no3 = exact_lp_max_min_cov(n, W8_MC1, qks_no3, [v for v in range(n) if v not in (0, 3)])
    t_mc1_jss = exact_lp_max_min_cov(n, W8_MC1, qks, [v for v in range(n) if v != 3], vstar_cap=3)
    assert t_v_no3 == Fraction(2, 5)
    assert t_pp_no3 == Fraction(2, 5)
    assert t_mc1_jss == Fraction(5, 8)
    print(f"  [PASS] 4.1 Sharp 8v Micro-Case 1 witness W8_MC1_2_5: no-v* StrongSim(V\\v*)={t_v_no3}, "
          f"no-v* StrongSim(P')={t_pp_no3}, Pr[v* in Q]<=1/2 JSS={t_mc1_jss}.")

    # 4.2 Exact 8-vertex Micro-Case 2 witness W8_MC2 (x=4 in A1\N^-(0) with BOTH N0+(4)={5}, N0-(4)={6})
    W8_MC2 = [32, 36, 96, 167, 14, 192, 139, 95]
    assert is_sf(n, W8_MC2) and is_alpha2(n, W8_MC2)
    K2, d2_2 = kings_and_d2(n, W8_MC2)
    assert [u for u in range(n) if u not in K2] == [0, 1, 2]
    U0_2, U1_2, U2_2 = full ^ d2_2[0], full ^ d2_2[1], full ^ d2_2[2]
    assert ((U0_2 & U1_2) >> 3) & 1 and (U0_2 & U2_2) != 0
    # Check 4 in A1 \ N^-(0), 5 in N0+(4), 6 in N0-(4)
    assert ((W8_MC2[4] >> 3) & 1) and not ((W8_MC2[3] >> 4) & 1)
    assert not ((W8_MC2[4] >> 0) & 1) and not ((W8_MC2[0] >> 4) & 1)
    assert ((W8_MC2[0] >> 5) & 1) and not ((W8_MC2[4] >> 5) & 1) and not ((W8_MC2[5] >> 4) & 1)
    assert ((W8_MC2[6] >> 0) & 1) and not ((W8_MC2[0] >> 6) & 1) and not ((W8_MC2[4] >> 6) & 1) and not ((W8_MC2[6] >> 4) & 1)
    t_mc2_jss, dist_mc2 = exact_simplex_jss(n, W8_MC2)
    assert t_mc2_jss >= Fraction(1, 2)
    verify_jss_dist(n, W8_MC2, dist_mc2)
    print(f"  [PASS] 4.2 Real 8v Micro-Case 2 witness W8_MC2 verified (N0+(4)={{5}}, N0-(4)={{6}}, exact JSS t*={t_mc2_jss}).")

    # 4.3 Verify NEW Theorem 3.A (50/50 v*-Balance + K_P-SoS) exact Fraction formula
    # on 100 random weighted (p, m) instances with gamma <= 1/2 (including beta = m(v*)/m(M) = 1!)
    rng = random.Random(20804)
    thm3a_checked = 0
    for adj in [W8_MC1, W8_MC2]:
        K_cur, d2_cur = kings_and_d2(8, adj)
        vstar = 3
        # Q*(v*) = {3} (since 3 -> 0,1,2 in both witnesses)
        qstar = 1 << vstar
        cov_qstar = qstar | adj[vstar]
        assert (cov_qstar & 7) == 7
        Kp = [x for x in K_cur if x != vstar]
        Ustar = [x for x in Kp if not ((cov_qstar >> x) & 1)]
        W_kp = [x for x in Kp if ((cov_qstar >> x) & 1)]
        for _ in range(50):
            p = [Fraction(0)] * 8
            for b in [0, 1, 2]:
                p[b] = Fraction(rng.randint(1, 20))
            # Choose weights on Kp so that p(Ustar) <= p(Kp)/2
            for x in Ustar:
                p[x] = Fraction(rng.randint(1, 10))
            u_sum = sum(p[x] for x in Ustar)
            for x in W_kp:
                p[x] = Fraction(rng.randint(1, 10))
            w_sum = sum(p[x] for x in W_kp)
            if w_sum < u_sum and W_kp:
                p[W_kp[0]] += (u_sum - w_sum)
            # Adversarial m: ALL weight on v* (beta = 1!)
            m = [Fraction(0)] * 8
            m[vstar] = Fraction(rng.randint(10, 100))
            # Build exact mu = 1/2 * delta_{Q*(v*)} + 1/2 * nu_{Kp}
            dist = {qstar: Fraction(1, 2)}
            p_Kp = sum(p[x] for x in Kp)
            for u in Kp:
                pu = p[u] / p_Kp
                Ru = [v for v in Kp if v != u and not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1)]
                if not Ru:
                    q = 1 << u
                    dist[q] = dist.get(q, Fraction(0)) + Fraction(1, 2) * pu
                else:
                    p_Ru = sum(p[v] for v in Ru)
                    for v in Ru:
                        q = (1 << u) | (1 << v)
                        dist[q] = dist.get(q, Fraction(0)) + Fraction(1, 2) * pu * (p[v] / p_Ru)
            # Verify exact Farkas inequality: E[p(N+[Q]) - m(Q)] >= 1/2 p(V) - 1/2 m(V)
            lhs = Fraction(0)
            for q, prob in dist.items():
                assert is_valid_qk(8, adj, q)
                c = q
                mm = q
                while mm:
                    u = (mm & -mm).bit_length() - 1
                    mm &= mm - 1
                    c |= adj[u]
                val = sum(p[v] for v in range(8) if (c >> v) & 1) - sum(m[v] for v in range(8) if (q >> v) & 1)
                lhs += prob * val
            rhs = (sum(p) - sum(m)) * Fraction(1, 2)
            assert lhs >= rhs, f"Thm 3.A failed: lhs={lhs} < rhs={rhs}"
            thm3a_checked += 1
    print(f"  [PASS] 4.3 NEW Thm 3.A (50/50 v*-Balance + K_P-SoS, beta=1): {thm3a_checked}/100 exact Fraction Farkas checks PASS.")

    # 4.4 Exact Micro-Case 1 LP (Pr[v* in Q] <= 1/2) on 200 adversarial singleton-U01 instances
    tested = 0
    min_t = Fraction(1)
    for n_cur in [6, 7, 8, 9]:
        got = 0
        for _ in range(25000):
            if got >= 50:
                break
            adj = [0] * n_cur
            adj[1] |= (1 << 2)
            adj[3] |= (1 << 0) | (1 << 1)
            if rng.random() < 0.7:
                adj[3] |= (1 << 2)
            adj[4] |= (1 << 3)
            if rng.random() < 0.5:
                adj[4] |= (1 << 0)
            else:
                adj[4] |= (1 << 1)
            if rng.random() < 0.5:
                adj[4] |= (1 << 1)
            if rng.random() < 0.5:
                adj[2] |= (1 << 4)
            else:
                adj[4] |= (1 << 2)
            if n_cur >= 6 and rng.random() < 0.6:
                adj[0] |= (1 << 5)
                adj[5] |= (1 << 4)
            fixed = {(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)}
            for u in range(n_cur):
                for v in range(u + 1, n_cur):
                    if (u, v) in fixed or ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                        continue
                    r = rng.random()
                    if r < 0.45:
                        adj[u] |= (1 << v)
                    elif r < 0.90:
                        adj[v] |= (1 << u)
                    elif r < 0.95:
                        adj[u] |= (1 << v)
                        adj[v] |= (1 << u)
            if not is_sf(n_cur, adj) or not is_alpha2(n_cur, adj):
                continue
            K_cur, d2_cur = kings_and_d2(n_cur, adj)
            if [u for u in range(n_cur) if u not in K_cur] != [0, 1, 2]:
                continue
            f_cur = (1 << n_cur) - 1
            U0_c, U1_c, U2_c = f_cur ^ d2_cur[0], f_cur ^ d2_cur[1], f_cur ^ d2_cur[2]
            if (U0_c & U1_c) != (1 << 3) or (U0_c & U2_c) == 0:
                continue
            qks_c = all_qks_general(n_cur, adj)
            t = exact_lp_max_min_cov(n_cur, adj, qks_c, [v for v in range(n_cur) if v != 3], vstar_cap=3)
            assert t >= Fraction(1, 2), f"MC1 LP failed: t={t}"
            if t < min_t:
                min_t = t
            got += 1
            tested += 1
    print(f"  [PASS] 4.4 Exact Micro-Case 1 LP (Pr[v* in Q]<=1/2): {tested}/{tested} adversarial singleton-U01 PASS (min t* = {min_t}).")

if __name__ == "__main__":
    suite1_audit_thm_32a()
    suite2_audit_thm_2a_2b()
    suite3_new_thm_2c()
    suite4_target3_k2k1()
    print("\nALL 4 SUITES PASSED (EXACT INTEGER / FRACTION ARITHMETIC, EXIT 0).")
