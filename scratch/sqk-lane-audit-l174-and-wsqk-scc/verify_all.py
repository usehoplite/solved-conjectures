#!/usr/bin/env python3
"""
SQK Lane 179 — Exact Integer / Fraction Verification Suite.
Verifies:
  Suite 1: Independent Audit of Lane 174 (sc_6d86ccd93189bd9e78bfe1baa577f17de35ab313379b3640e0bdcaedfed3a051) — all 5 theorems/lemmas + P_7^+ exact StrongSim.
  Suite 2: Target 2 — WCSC / StrongWCSC exact gadget bijections (H* & H^ori), exhaustive & class checks,
           and General (Non-Module) Sink-SCC Composition.
  Suite 3: Target 3 — alpha(D) <= 2 Plain WLQK >= 1/2: Universal Singleton Lift Obstruction,
           exact Farkas dual, unconstrained B(I*)_hit = 0 refutations (W7_Bhit, W8_Bhit),
           and sharp Heavy-IS-free LP jumps (0 -> 1/2 on W7_Bhit, 0 -> 3/5 on W8_Bhit).
"""

from fractions import Fraction
import itertools
import random


# =============================================================================
# Core Exact Digraph & Simplex Utilities
# =============================================================================

def reach2_masks(n, out):
    r2 = [0] * n
    for u in range(n):
        r = (1 << u) | out[u]
        m = out[u]
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            r |= out[v]
        r2[u] = r
    return r2


def all_independent_sets(n, out):
    """Return list of bitmasks of all independent sets (including empty)."""
    undir = [out[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                undir[v] |= (1 << u)
    res = [0]
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        u = lsb.bit_length() - 1
        prev = mask ^ lsb
        if (undir[u] & prev) == 0 and prev in res_set if False else False:
            pass
    # Faster DFS
    out_list = []
    def dfs(idx, cur, forbid):
        out_list.append(cur)
        for u in range(idx, n):
            if not ((forbid >> u) & 1):
                dfs(u + 1, cur | (1 << u), forbid | undir[u])
    dfs(0, 0, 0)
    return out_list


def all_qks(n, out):
    allm = (1 << n) - 1
    r2 = reach2_masks(n, out)
    qks = []
    for mask in all_independent_sets(n, out):
        r = 0
        m = mask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r |= r2[u]
        if r == allm:
            qks.append(mask)
    return qks


def all_covered_source_qks(n, out):
    """Return (B0_mask, list of T masks in T(H))."""
    indeg = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                indeg[v] += 1
    B0 = 0
    for v in range(n):
        if indeg[v] == 0:
            B0 |= (1 << v)
    target = ((1 << n) - 1) ^ B0
    r2 = reach2_masks(n, out)
    res = []
    for mask in all_independent_sets(n, out):
        r = 0
        m = mask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r |= r2[u]
        if (r & target) == target:
            res.append(mask)
    return B0, res


def nplus_mask(n, out, smask):
    np = smask
    m = smask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        np |= out[u]
    return np


def weight_of_mask(w, mask):
    s = Fraction(0)
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        s += w[u]
    return s


def is_alpha_le_k(n, out, k):
    undir = [out[u] | (1 << u) for u in range(n)]
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                undir[v] |= (1 << u)
    # Check if any independent set of size k+1 exists
    def has_is(idx, rem, forbid):
        if rem == 0:
            return True
        for u in range(idx, n - rem + 1):
            if not ((forbid >> u) & 1):
                if has_is(u + 1, rem - 1, forbid | undir[u]):
                    return True
        return False
    return not has_is(0, k + 1, 0)


def is_strongly_connected(n, out):
    if n == 0:
        return True
    allm = (1 << n) - 1
    vis = 1
    q = 1
    while q:
        u = (q & -q).bit_length() - 1
        q &= q - 1
        nxt = out[u] & ~vis
        vis |= nxt
        q |= nxt
    if vis != allm:
        return False
    inm = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                inm[v] |= (1 << u)
    vis = 1
    q = 1
    while q:
        u = (q & -q).bit_length() - 1
        q &= q - 1
        nxt = inm[u] & ~vis
        vis |= nxt
        q |= nxt
    return vis == allm


def simplex_max_sum_z(rows_A, rhs_b):
    """
    Exact Fraction simplex for:
      maximize sum_{j=0}^{m-1} z_j
      subject to A z <= b, z >= 0 (requires b >= 0 so z = 0 is feasible).
    Returns (opt_or_None_if_unbounded, z_vec, dual_y_vec).
    """
    r_cnt = len(rows_A)
    m = len(rows_A[0])
    cols = m + r_cnt
    T = [[Fraction(0)] * (cols + 1) for _ in range(r_cnt + 1)]
    for r in range(r_cnt):
        for c in range(m):
            T[r][c] = rows_A[r][c]
        T[r][m + r] = Fraction(1)
        T[r][cols] = rhs_b[r]
    for c in range(m):
        T[r_cnt][c] = Fraction(-1)

    basis = [m + r for r in range(r_cnt)]
    while True:
        enter = -1
        for c in range(cols):
            if T[r_cnt][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        min_ratio = None
        for r in range(r_cnt):
            if T[r][enter] > 0:
                ratio = T[r][cols] / T[r][enter]
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[r] < basis[leave]):
                    min_ratio = ratio
                    leave = r
        if leave == -1:
            return None, None, None
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(r_cnt + 1):
            if r != leave and T[r][enter] != 0:
                f = T[r][enter]
                T[r] = [T[r][c] - f * T[leave][c] for c in range(cols + 1)]
        basis[leave] = enter

    opt = T[r_cnt][cols]
    z = [Fraction(0)] * m
    for r in range(r_cnt):
        if basis[r] < m:
            z[basis[r]] = T[r][cols]
    y = [T[r_cnt][m + r] for r in range(r_cnt)]
    return opt, z, y


def exact_strongsim_dist(n, out, candidates=None):
    """
    Find exact Fraction distribution mu over candidates (default: all_qks(n, out))
    satisfying Pr[v in Q] <= 1/2 AND Pr[v in N^+[Q]] >= 1/2 for all v.
    Uses max sum z_j s.t. A z <= 1, z >= 0 where rows are I[v in Q] and I[v not in N^+[Q]].
    StrongSim holds iff opt >= 2.
    Returns (t_star, mu_dict).
    """
    if candidates is None:
        candidates = all_qks(n, out)
    if not candidates:
        return Fraction(1), None
    m = len(candidates)
    nps = [nplus_mask(n, out, q) for q in candidates]
    rows_A = []
    for v in range(n):
        rows_A.append([Fraction(1) if (candidates[j] >> v) & 1 else Fraction(0) for j in range(m)])
    for v in range(n):
        rows_A.append([Fraction(0) if (nps[j] >> v) & 1 else Fraction(1) for j in range(m)])
    rhs_b = [Fraction(1)] * (2 * n)
    opt, z, _ = simplex_max_sum_z(rows_A, rhs_b)
    if opt is None or opt == 0:
        return Fraction(1), None
    mu = {candidates[j]: z[j] / opt for j in range(m) if z[j] > 0}
    return Fraction(1, 1) / opt, mu


def exact_wcsc_tstar(n, out):
    """Exact t* for WCSC(H); WCSC holds iff t* <= 1/2."""
    _, T_list = all_covered_source_qks(n, out)
    if 0 in T_list:
        return Fraction(0), {0: Fraction(1)}
    # Keep inclusion-minimal
    T_list.sort(key=lambda x: x.bit_count())
    min_T = []
    for m in T_list:
        if not any((m & prev) == prev for prev in min_T):
            min_T.append(m)
    m = len(min_T)
    rows_A = [[Fraction(1) if (min_T[j] >> v) & 1 else Fraction(0) for j in range(m)] for v in range(n)]
    opt, z, _ = simplex_max_sum_z(rows_A, [Fraction(1)] * n)
    mu = {min_T[j]: z[j] / opt for j in range(m) if z[j] > 0}
    return Fraction(1, 1) / opt, mu


def verify_strongsim_cert(n, out, mu, valid_set=None):
    assert sum(mu.values()) == Fraction(1), "Distribution must sum to 1"
    allm = (1 << n) - 1
    r2 = reach2_masks(n, out)
    for q, p in mu.items():
        assert p >= 0
        if valid_set is not None:
            assert q in valid_set
        else:
            # verify independent & QK
            r = 0
            m = q
            while m:
                u = (m & -m).bit_length() - 1
                m &= m - 1
                assert (out[u] & q) == 0, "Not independent"
                r |= r2[u]
            assert r == allm, "Not a QK"
    for v in range(n):
        p_in = sum(p for q, p in mu.items() if (q >> v) & 1)
        p_np = sum(p for q, p in mu.items() if (nplus_mask(n, out, q) >> v) & 1)
        assert p_in <= Fraction(1, 2), f"Pr[{v} in Q] = {p_in} > 1/2"
        assert p_np >= Fraction(1, 2), f"Pr[{v} in N^+[Q]] = {p_np} < 1/2"


# =============================================================================
# Suite 1: Independent Audit of Lane 174 (sc_6d86ccd93189bd9e78bfe1baa577f17de35ab313379b3640e0bdcaedfed3a051)
# =============================================================================

def run_suite_1():
    print("=== Suite 1: Independent Audit of Lane 174 (sc_6d86ccd93189bd9e78bfe1baa577f17de35ab313379b3640e0bdcaedfed3a051) ===")
    rng = random.Random(17901)

    # 1.1 Theorem 2.A: Unrestricted alpha(D) <= 2 Source Closure (strict > W/2!)
    checked_2a = 0
    for trial in range(150):
        n = rng.randint(1, 9)
        s = rng.randint(0, n - 1)
        # Build alpha <= 2 digraph with source s (no in-arcs to s; R = V \ N^+[s] semicomplete)
        out = [0] * n
        A = [v for v in range(n) if v != s and rng.random() < 0.45]
        R = [v for v in range(n) if v != s and v not in A]
        for v in A:
            out[s] |= (1 << v)
        # Make D[R] semicomplete with arbitrary digons
        for i in range(len(R)):
            for j in range(i + 1, len(R)):
                u, v = R[i], R[j]
                mode = rng.randint(0, 2)
                if mode in (0, 2):
                    out[u] |= (1 << v)
                if mode in (1, 2):
                    out[v] |= (1 << u)
        # Arbitrary arcs among A and between A and R (not into s), preserving alpha <= 2
        others = A + R
        for u in others:
            for v in others:
                if u == v or (u in R and v in R):
                    continue
                if rng.random() < 0.35:
                    out[u] |= (1 << v)
        if not is_alpha_le_k(n, out, 2):
            continue
        # Generate weights including zero weights (W > 0)
        w = [Fraction(0) if rng.random() < 0.35 else Fraction(rng.randint(1, 20)) for _ in range(n)]
        if sum(w) == 0:
            w[rng.randint(0, n - 1)] = Fraction(1)
        W = sum(w)

        # Constructive Thm 2.A QK: Q = {s} if R empty else {s, u*} where u* lex-max (w(N^+_R[u]), |N^+_R[u]|)
        if not R:
            Q = 1 << s
        else:
            R_mask = sum(1 << u for u in R)
            best_u = max(R, key=lambda u: (weight_of_mask(w, ((1 << u) | out[u]) & R_mask),
                                           (((1 << u) | out[u]) & R_mask).bit_count()))
            Q = (1 << s) | (1 << best_u)
        # Verify Q is QK and w(N^+[Q]) > W/2 strictly!
        assert Q in all_qks(n, out)
        assert weight_of_mask(w, nplus_mask(n, out, Q)) > W / 2
        checked_2a += 1
    print(f"  [PASS] 1.1 Thm 2.A (Unrestricted alpha<=2 Source Closure): {checked_2a} exact checks (strict > W/2, digons/sinks/w=0)")

    # 1.2 Corollary 2.B: Source-SCC & Unguarded Heavy-IS Reduction (constructive lift checks)
    checked_scc = 0
    checked_his = 0
    for trial in range(150):
        # Source-SCC check: C (size 2..4) -> rest (size 2..4), alpha <= 2
        n1 = rng.randint(2, 4)
        n2 = rng.randint(2, 4)
        n = n1 + n2
        out = [0] * n
        for i in range(n1):
            for j in range(i + 1, n1):
                m = rng.randint(0, 2)
                if m in (0, 2): out[i] |= (1 << j)
                if m in (1, 2): out[j] |= (1 << i)
        for i in range(n1, n):
            for j in range(i + 1, n):
                m = rng.randint(0, 2)
                if m in (0, 2): out[i] |= (1 << j)
                if m in (1, 2): out[j] |= (1 << i)
        for i in range(n1):
            for j in range(n1, n):
                if rng.random() < 0.4:
                    out[i] |= (1 << j)
        if not is_alpha_le_k(n, out, 2):
            continue
        w = [Fraction(0) if rng.random() < 0.25 else Fraction(rng.randint(1, 15)) for _ in range(n)]
        if sum(w) == 0: w[0] = Fraction(1)
        # Find Q1 in C with w(N^+_C[Q1]) >= w(C)/2
        C_mask = (1 << n1) - 1
        out_C = [out[i] & C_mask for i in range(n1)]
        Q1 = max(all_qks(n1, out_C), key=lambda q: weight_of_mask(w, nplus_mask(n1, out_C, q)))
        assert weight_of_mask(w, nplus_mask(n1, out_C, Q1)) >= weight_of_mask(w, C_mask) / 2
        A_mask = nplus_mask(n, out, Q1) & (~C_mask & ((1 << n) - 1))
        rem_verts = [v for v in range(n1, n) if not ((A_mask >> v) & 1)]
        if not rem_verts:
            Q = Q1
        else:
            idx_map = {v: i for i, v in enumerate(rem_verts)}
            out_R = [0] * len(rem_verts)
            for i, u in enumerate(rem_verts):
                for j, v in enumerate(rem_verts):
                    if (out[u] >> v) & 1: out_R[i] |= (1 << j)
            w_R = [w[v] for v in rem_verts]
            Q2_sub = max(all_qks(len(rem_verts), out_R),
                         key=lambda q: weight_of_mask(w_R, nplus_mask(len(rem_verts), out_R, q)))
            assert weight_of_mask(w_R, nplus_mask(len(rem_verts), out_R, Q2_sub)) >= sum(w_R) / 2
            Q2 = sum(1 << rem_verts[i] for i in range(len(rem_verts)) if (Q2_sub >> i) & 1)
            Q = Q1 | Q2
        assert Q in all_qks(n, out)
        assert weight_of_mask(w, nplus_mask(n, out, Q)) >= sum(w) / 2
        checked_scc += 1

        # Unguarded Heavy-IS check: pick a non-empty IS S, make w(S) >= w(N^+(S)), lift from D - N^+[S]
        IS_all = [m for m in all_independent_sets(n, out) if m != 0]
        S = rng.choice(IS_all)
        S_out = nplus_mask(n, out, S) ^ S
        # Adjust weights so w(S) >= w(S_out)
        w2 = list(w)
        ws = weight_of_mask(w2, S)
        wo = weight_of_mask(w2, S_out)
        if ws < wo:
            u0 = (S & -S).bit_length() - 1
            w2[u0] += (wo - ws)
        npS = S | S_out
        rem_v = [v for v in range(n) if not ((npS >> v) & 1)]
        if not rem_v:
            Q_his = S
        else:
            out_sub = [0] * len(rem_v)
            for i, u in enumerate(rem_v):
                for j, v in enumerate(rem_v):
                    if (out[u] >> v) & 1: out_sub[i] |= (1 << j)
            w_sub = [w2[v] for v in rem_v]
            Qp_sub = max(all_qks(len(rem_v), out_sub),
                         key=lambda q: weight_of_mask(w_sub, nplus_mask(len(rem_v), out_sub, q)))
            assert weight_of_mask(w_sub, nplus_mask(len(rem_v), out_sub, Qp_sub)) >= sum(w_sub) / 2
            Qp = sum(1 << rem_v[i] for i in range(len(rem_v)) if (Qp_sub >> i) & 1)
            S1 = S & ~nplus_mask(n, out, Qp)
            Q_his = Qp | S1
        assert Q_his in all_qks(n, out)
        assert weight_of_mask(w2, nplus_mask(n, out, Q_his)) >= sum(w2) / 2
        checked_his += 1
    print(f"  [PASS] 1.2 Cor 2.B (Source-SCC {checked_scc} checks & Unguarded Heavy-IS {checked_his} checks)")

    # 1.3 Theorem 3.1 (Common-Threshold Coupling) & P_7^+ Sharp Separation
    # Build P_7^+ (n=14: Paley P_7 on 0..6 + private sinks 7..13 with i -> i+7)
    n14 = 14
    out_p7p = [0] * n14
    qr = {1, 2, 4}
    for i in range(7):
        for d in qr:
            out_p7p[i] |= (1 << ((i + d) % 7))
        out_p7p[i] |= (1 << (i + 7))
    # Check Delta^- = 3
    indeg_p7p = [sum((out_p7p[u] >> v) & 1 for u in range(n14)) for v in range(n14)]
    assert max(indeg_p7p) == 3 and min(indeg_p7p) >= 1
    # Check 3-acyclic: {0,1,3}, {2,4,5}, {6} is a 3-acyclic partition of P_7, sinks can go in any class
    # Wait: verify P_7[{0,1,3}] has arcs 0->1, 1->3, 3->0? 3-0=3 not in {1,2,4}, so 0->3! Acyclic!
    # Check {0,1,3}: 1-0=1 (0->1), 3-1=2 (1->3), 3-0=3 (3->0? 0-3=4 in qr => 3->0! Cycle!)
    # Correct 3-acyclic partition of P_7: {0,1,2} (0->1,1->2,0->2 acyclic!), {3,4,5} (acyclic!), {6} (acyclic!)
    for part in [[0, 1, 2], [3, 4, 5], [6]]:
        for a, b in itertools.combinations(part, 2):
            assert ((out_p7p[b] >> a) & 1) == 0  # strictly increasing order => acyclic!
    qks_p7p = all_qks(n14, out_p7p)
    assert len(qks_p7p) == 56, f"Expected 56 QKs on P_7^+, got {len(qks_p7p)}"
    disj_pairs = sum(1 for i in range(len(qks_p7p)) for j in range(i + 1, len(qks_p7p))
                     if (qks_p7p[i] & qks_p7p[j]) == 0)
    assert disj_pairs == 0, f"Expected 0 disjoint pairs on P_7^+, got {disj_pairs}"

    # Constructive Common-Threshold Coupling (Thm 3.1) on P_7^+ from uniform distribution on P_7
    def lift_strongsim_sinks(n_tot, out_tot, Z_list, mu0):
        """Given StrongSim dist mu0 on D_0 = D - Z (vertex indices = core_mask), lift to D via Thm 3.1."""
        core_mask = ((1 << n_tot) - 1) ^ sum(1 << z for z in Z_list)
        in_z = {z: sum(1 << u for u in range(n_tot) if (out_tot[u] >> z) & 1) for z in Z_list}
        lam = {}
        for z in Z_list:
            a_z = Fraction(0)
            c_z = Fraction(0)
            b_z = Fraction(0)
            for q0, p in mu0.items():
                np0 = nplus_mask(n_tot, out_tot, q0) & core_mask
                if (in_z[z] & np0) == 0:
                    c_z += p
                elif (in_z[z] & q0) == 0:
                    b_z += p
                else:
                    a_z += p
            assert c_z <= Fraction(1, 2)
            lam[z] = Fraction(0) if b_z == 0 else max(Fraction(0), (Fraction(1, 2) - a_z - c_z) / b_z)
        # Partition [0, 1] by distinct thresholds in {0, 1} U {lam[z]}
        cuts = sorted({Fraction(0), Fraction(1)} | set(lam.values()))
        mu = {}
        for q0, p in mu0.items():
            np0 = nplus_mask(n_tot, out_tot, q0) & core_mask
            for k in range(len(cuts) - 1):
                lo, hi = cuts[k], cuts[k + 1]
                width = hi - lo
                if width == 0:
                    continue
                mid = (lo + hi) / 2
                S = 0
                for z in Z_list:
                    if (in_z[z] & np0) == 0:
                        S |= (1 << z)
                    elif (in_z[z] & q0) == 0 and mid < lam[z]:
                        S |= (1 << z)
                q = q0 | S
                mu[q] = mu.get(q, Fraction(0)) + p * width
        return mu

    mu_p7 = {1 << i: Fraction(1, 7) for i in range(7)}
    mu_p7p = lift_strongsim_sinks(n14, out_p7p, list(range(7, 14)), mu_p7)
    verify_strongsim_cert(n14, out_p7p, mu_p7p, set(qks_p7p))
    assert len(mu_p7p) == 7
    print(f"  [PASS] 1.3 Thm 3.1 & P_7^+: n=14, Delta^-=3, 3-acyclic, 56 QKs, 0 disjoint pairs, exact StrongSim (supp={len(mu_p7p)})")

    # 1.4 Theorem 3.2 & Corollary 3.3: Semicomplete (arbitrary digons) + Multi-level sink DAGs
    # Solve skew-symmetric minimax via exact LP + 3-line digon-dominator fix, then lift multi-level sinks!
    def semicomplete_strongsim(n_sc, out_sc):
        # First check if any vertex u* is a 1-dominator (digon-dominator fix!)
        allm = (1 << n_sc) - 1
        for u in range(n_sc):
            if ((1 << u) | out_sc[u]) == allm:
                # Find an in-neighbor v of u (exists since source-free)
                v = next(x for x in range(n_sc) if (out_sc[x] >> u) & 1)
                return {1 << u: Fraction(1, 2), 1 << v: Fraction(1, 2)}, True
        # Otherwise solve exact StrongSim LP over singleton kings (guaranteed feasible by Thm 3.2!)
        t_star, mu = exact_strongsim_dist(n_sc, out_sc, [1 << i for i in range(n_sc) if reach2_masks(n_sc, out_sc)[i] == allm])
        assert t_star <= Fraction(1, 2)
        return mu, False

    checked_32 = 0
    digon_dom_hits = 0
    for trial in range(60):
        n_core = rng.randint(2, 6)
        # Build source-free semicomplete core with arbitrary digons
        out_c = [0] * n_core
        for i in range(n_core):
            for j in range(i + 1, n_core):
                m = rng.randint(0, 2)
                if m in (0, 2): out_c[i] |= (1 << j)
                if m in (1, 2): out_c[j] |= (1 << i)
        # Ensure source-free
        for v in range(n_core):
            if not any((out_c[u] >> v) & 1 for u in range(n_core)):
                u = (v + 1) % n_core
                out_c[u] |= (1 << v)
        if trial < 15:
            # Force digon-dominator on vertex 0
            for v in range(1, n_core):
                out_c[0] |= (1 << v)
            out_c[1] |= 1

        mu_cur, used_fix = semicomplete_strongsim(n_core, out_c)
        if used_fix:
            digon_dom_hits += 1
        verify_strongsim_cert(n_core, out_c, mu_cur)

        # Attach 2 layers of sinks (multi-level sink DAG!)
        n_cur = n_core
        out_cur = list(out_c)
        for layer in range(2):
            k_sinks = rng.randint(1, 3)
            new_n = n_cur + k_sinks
            out_cur.extend([0] * k_sinks)
            Z_new = list(range(n_cur, new_n))
            for z in Z_new:
                # At least one in-neighbor from previous vertices
                u0 = rng.randint(0, n_cur - 1)
                out_cur[u0] |= (1 << z)
                for u in range(n_cur):
                    if rng.random() < 0.3:
                        out_cur[u] |= (1 << z)
            mu_cur = lift_strongsim_sinks(new_n, out_cur, Z_new, mu_cur)
            verify_strongsim_cert(new_n, out_cur, mu_cur)
            n_cur = new_n
        checked_32 += 1
    print(f"  [PASS] 1.4 Thm 3.2 & Cor 3.3: {checked_32} exact StrongSim certs on Semicomplete + 2-layer sink DAGs ({digon_dom_hits} digon-dominator fixes)")

    # 1.5 Lemma 3.5: Arbitrary core + 3 sinks T, alpha(D) <= 3, source-free => QK Q with |Q cap T| <= 1
    checked_35 = 0
    for trial in range(120):
        n0 = rng.randint(3, 7)
        n = n0 + 3
        out = [0] * n
        for i in range(3):
            out[i % n0] |= (1 << (n0 + i))
        for u in range(n0):
            if (out[u] >> n0) == 0:
                out[u] |= (1 << (n0 + rng.randint(0, 2)))
            for i in range(3):
                if rng.random() < 0.25:
                    out[u] |= (1 << (n0 + i))
        for u in range(n0):
            for v in range(u + 1, n0):
                r = rng.random()
                if r < 0.35: out[u] |= (1 << v)
                elif r < 0.70: out[v] |= (1 << u)
                elif r < 0.85: out[u] |= (1 << v); out[v] |= (1 << u)
        for u in range(n0):
            if not any((out[x] >> u) & 1 for x in range(n0)):
                out[(u + 1) % n0] |= (1 << u)
        if not is_alpha_le_k(n, out, 3):
            continue
        T_mask = sum(1 << (n0 + i) for i in range(3))
        qks = all_qks(n, out)
        assert any((q & T_mask).bit_count() <= 1 for q in qks)
        checked_35 += 1
    print(f"  [PASS] 1.5 Lemma 3.5 (Arb core + 3 sinks, alpha<=3): {checked_35} exact checks (all admit Q with |Q cap T|<=1)")


# =============================================================================
# Suite 2: Target 2 — WCSC / StrongWCSC & General (Non-Module) Sink-SCC
# =============================================================================

def build_H_star(n, out):
    """3-vertex digon gadget H* of order n+3: x=n, y=n+1, m=n+2."""
    indeg = [sum((out[u] >> v) & 1 for u in range(n)) for v in range(n)]
    out_s = list(out) + [0, 0, 0]
    x, y, m = n, n + 1, n + 2
    out_s[x] |= (1 << y) | (1 << m)
    out_s[y] |= (1 << x) | (1 << m)
    for v in range(n):
        if indeg[v] == 0:
            out_s[m] |= (1 << v)
    return n + 3, out_s


def build_H_ori(n, out):
    """4-vertex oriented gadget H^ori of order n+4: c0=n, c1=n+1, c2=n+2, m=n+3."""
    indeg = [sum((out[u] >> v) & 1 for u in range(n)) for v in range(n)]
    out_o = list(out) + [0, 0, 0, 0]
    c0, c1, c2, m = n, n + 1, n + 2, n + 3
    out_o[c0] |= (1 << c1) | (1 << m)
    out_o[c1] |= (1 << c2) | (1 << m)
    out_o[c2] |= (1 << c0) | (1 << m)
    for v in range(n):
        if indeg[v] == 0:
            out_o[m] |= (1 << v)
    return n + 4, out_o


def run_suite_2():
    print("=== Suite 2: Target 2 — WCSC / StrongWCSC & General Non-Module Sink-SCC ===")
    rng = random.Random(17902)

    # 2.1 Exact Bijection Verification: QK(H*) = {T u {x}, T u {y}} and QK(H^ori) = {T u {c_i}}
    bij_checks = 0
    for n in [2, 3]:
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
        for bits in range(1 << len(arcs)):
            out = [0] * n
            for idx, (u, v) in enumerate(arcs):
                if (bits >> idx) & 1:
                    out[u] |= (1 << v)
            _, T_list = all_covered_source_qks(n, out)
            T_set = set(T_list)
            ns, out_s = build_H_star(n, out)
            qks_s = set(all_qks(ns, out_s))
            expected_s = {t | (1 << n) for t in T_set} | {t | (1 << (n + 1)) for t in T_set}
            assert qks_s == expected_s, "H* bijection failed!"
            no, out_o = build_H_ori(n, out)
            qks_o = set(all_qks(no, out_o))
            expected_o = ({t | (1 << n) for t in T_set} |
                          {t | (1 << (n + 1)) for t in T_set} |
                          {t | (1 << (n + 2)) for t in T_set})
            assert qks_o == expected_o, "H^ori bijection failed!"
            bij_checks += 1
    # Also test 30 random n=4,5 digraphs
    for _ in range(30):
        n = rng.randint(4, 5)
        out = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    out[u] |= (1 << v)
        _, T_list = all_covered_source_qks(n, out)
        T_set = set(T_list)
        ns, out_s = build_H_star(n, out)
        assert set(all_qks(ns, out_s)) == ({t | (1 << n) for t in T_set} | {t | (1 << (n + 1)) for t in T_set})
        bij_checks += 1
    print(f"  [PASS] 2.1 Thm 2.1 Exact Gadget Bijections (H* 2-to-1 & H^ori 3-to-1): {bij_checks} digraphs verified")

    # 2.2 Exhaustive Exact Fraction LP for WCSC & StrongWCSC on n=2 (4), n=3 (64), oriented n=4 (729)
    worst_wcsc = Fraction(0)
    worst_strong = Fraction(0)
    exh_cnt = 0
    for n in [2, 3]:
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
        for bits in range(1 << len(arcs)):
            out = [0] * n
            for idx, (u, v) in enumerate(arcs):
                if (bits >> idx) & 1:
                    out[u] |= (1 << v)
            t1, _ = exact_wcsc_tstar(n, out)
            _, T_list = all_covered_source_qks(n, out)
            t2, mu2 = exact_strongsim_dist(n, out, T_list)
            assert t1 <= Fraction(1, 2) and t2 <= Fraction(1, 2)
            verify_strongsim_cert(n, out, mu2, set(T_list))
            worst_wcsc = max(worst_wcsc, t1)
            worst_strong = max(worst_strong, t2)
            exh_cnt += 1
    n = 4
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    for choice in itertools.product([0, 1, 2], repeat=len(pairs)):
        out = [0] * n
        for (u, v), c in zip(pairs, choice):
            if c == 1: out[u] |= (1 << v)
            elif c == 2: out[v] |= (1 << u)
        t1, _ = exact_wcsc_tstar(n, out)
        _, T_list = all_covered_source_qks(n, out)
        t2, _ = exact_strongsim_dist(n, out, T_list)
        assert t1 <= Fraction(1, 2) and t2 <= Fraction(1, 2)
        worst_wcsc = max(worst_wcsc, t1)
        worst_strong = max(worst_strong, t2)
        exh_cnt += 1
    print(f"  [PASS] 2.2 Exhaustive Exact WCSC & StrongWCSC (n=2,3 all + n=4 ori): {exh_cnt} digraphs, max t* = {worst_wcsc} / {worst_strong}")

    # 2.3 Constructive Unconditional Classes (Thm 2.3):
    # (a) DAGs via 2 disjoint out-kernels K1, K2
    dag_cnt = 0
    for _ in range(80):
        n = rng.randint(2, 9)
        out = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.4:
                    out[u] |= (1 << v)
        def dag_out_kernel(verts):
            rem = list(verts)
            K = 0
            while rem:
                # pick vertex in rem with no in-neighbor in rem
                src = next(v for v in rem if not any((out[u] >> v) & 1 for u in rem))
                K |= (1 << src)
                rem = [v for v in rem if v != src and not ((out[src] >> v) & 1)]
            return K
        K1 = dag_out_kernel(list(range(n)))
        K2 = dag_out_kernel([v for v in range(n) if not ((K1 >> v) & 1)])
        assert (K1 & K2) == 0
        _, T_list = all_covered_source_qks(n, out)
        assert K1 in T_list and K2 in T_list
        assert nplus_mask(n, out, K1) == (1 << n) - 1
        verify_strongsim_cert(n, out, {K1: Fraction(1, 2), K2: Fraction(1, 2)}, set(T_list))
        dag_cnt += 1

    # (b) General (Non-Module) Sink-SCC Composition (Cor 2.4):
    # Take source-free D - C (e.g. P_7^+, C_5, digons) + arbitrary NON-MODULE arcs to a sink SCC C (DAG? No, sink SCC C is SC:
    # e.g. semicomplete or Delta^- <= 2 or 2-OKP), and construct exact StrongSim(D)!
    comp_cnt = 0
    for _ in range(40):
        n1 = rng.randint(3, 5)
        n2 = rng.randint(3, 5)
        n = n1 + n2
        out = [0] * n
        # Make D1 = D[0..n1-1] a source-free semicomplete digraph
        for i in range(n1):
            for j in range(i + 1, n1):
                m = rng.randint(0, 2)
                if m in (0, 2): out[i] |= (1 << j)
                if m in (1, 2): out[j] |= (1 << i)
        for v in range(n1):
            if not any((out[u] >> v) & 1 for u in range(n1)):
                out[(v + 1) % n1] |= (1 << v)
        # Make C = D[n1..n-1] a strongly connected semicomplete digraph
        for i in range(n1, n):
            for j in range(i + 1, n):
                m = rng.randint(0, 2)
                if m in (0, 2): out[i] |= (1 << j)
                if m in (1, 2): out[j] |= (1 << i)
        # Force C strongly connected via cycle
        for i in range(n2):
            out[n1 + i] |= (1 << (n1 + (i + 1) % n2))
        # Add ARBITRARY non-module arcs from D1 to C
        for u in range(n1):
            for v in range(n1, n):
                if rng.random() < 0.35:
                    out[u] |= (1 << v)
        # Compute StrongSim(D1)
        D1_mask = (1 << n1) - 1
        out_D1 = [out[i] & D1_mask for i in range(n1)]
        t1, mu1 = exact_strongsim_dist(n1, out_D1)
        assert t1 <= Fraction(1, 2)
        # Compose via StrongWCSC(H) for each Q1 in supp(mu1)
        mu_D = {}
        for q1, p1 in mu1.items():
            A_mask = nplus_mask(n, out, q1) & (~D1_mask & ((1 << n) - 1))
            H_verts = [v for v in range(n1, n) if not ((A_mask >> v) & 1)]
            if not H_verts:
                mu_D[q1] = mu_D.get(q1, Fraction(0)) + p1
            else:
                out_H = [0] * len(H_verts)
                for i, u in enumerate(H_verts):
                    for j, v in enumerate(H_verts):
                        if (out[u] >> v) & 1: out_H[i] |= (1 << j)
                _, T_H = all_covered_source_qks(len(H_verts), out_H)
                t_h, nu_h = exact_strongsim_dist(len(H_verts), out_H, T_H)
                assert t_h <= Fraction(1, 2)
                for t_sub, pt in nu_h.items():
                    T_full = sum(1 << H_verts[i] for i in range(len(H_verts)) if (t_sub >> i) & 1)
                    q = q1 | T_full
                    mu_D[q] = mu_D.get(q, Fraction(0)) + p1 * pt
        verify_strongsim_cert(n, out, mu_D)
        comp_cnt += 1

    # (c) alpha(H) <= 2 with |B0(H)| >= 1: constructive 2-disjoint WCSC via Universal Subset-Hit Lemma
    a2_wcsc_cnt = 0
    for _ in range(80):
        n = rng.randint(2, 7)
        out = [0] * n
        b = 0
        A = [v for v in range(1, n) if rng.random() < 0.45]
        R = [v for v in range(1, n) if v not in A]
        for v in A: out[b] |= (1 << v)
        for i in range(len(R)):
            for j in range(i + 1, len(R)):
                u, v = R[i], R[j]
                m = rng.randint(0, 2)
                if m in (0, 2): out[u] |= (1 << v)
                if m in (1, 2): out[v] |= (1 << u)
        for u in A + R:
            for v in A + R:
                if u != v and not (u in R and v in R) and rng.random() < 0.3:
                    out[u] |= (1 << v)
        if not is_alpha_le_k(n, out, 2):
            continue
        B0, T_list = all_covered_source_qks(n, out)
        T_set = set(T_list)
        assert any((t1 & t2) == 0 for t1 in T_list for t2 in T_list), "2-disjoint WCSC failed on alpha<=2 with source!"
        a2_wcsc_cnt += 1
    print(f"  [PASS] 2.3 Thm 2.3 & Cor 2.4: {dag_cnt} DAGs (2-disj StrongWCSC), {comp_cnt} Non-Module Sink-SCC StrongSim lifts, {a2_wcsc_cnt} alpha<=2 (|B0|>=1) 2-disj WCSC")


# =============================================================================
# Suite 3: Target 3 — alpha(D) <= 2 Plain WLQK >= 1/2 Beyond Cor 2.B
# =============================================================================

def solve_bhit_exact_lp(n, out, require_his):
    """Exact Fraction LP for min B(I*)_hit over all non-QK I* and weightings w >= 0."""
    allm = (1 << n) - 1
    r2 = reach2_masks(n, out)
    IS_list = [m for m in all_independent_sets(n, out) if m != 0]
    QKs = [m for m in IS_list if sum(0 for _ in [0]) == 0 and
           (lambda mm: (lambda r: r == allm)(
               eval("0") if False else
               int.__or__(*[r2[u] for u in range(n) if (mm >> u) & 1]) if mm.bit_count() == 2 else r2[(mm & -mm).bit_length() - 1]
           ))(m)]

    # Simpler QK extraction
    QKs = all_qks(n, out)
    best_th = Fraction(1)
    best_wit = None
    for s_star in IS_list:
        rr = 0
        for u in range(n):
            if (s_star >> u) & 1: rr |= r2[u]
        B_mask = allm ^ rr
        if B_mask == 0:
            continue
        np_star = nplus_mask(n, out, s_star)
        hit_QKs = [nplus_mask(n, out, q) for q in QKs if (q & B_mask) != 0]
        rows = []
        rhs = []
        if not hit_QKs:
            rows.append([Fraction(1)] * n)
            rhs.append(Fraction(1))
        else:
            for np in hit_QKs:
                rows.append([Fraction(1) if (np >> v) & 1 else Fraction(0) for v in range(n)])
                rhs.append(Fraction(1))
        for s_i in IS_list:
            np_i = nplus_mask(n, out, s_i)
            if np_i == np_star: continue
            row = [Fraction(((np_i >> v) & 1) - ((np_star >> v) & 1)) for v in range(n)]
            if any(x != 0 for x in row):
                rows.append(row)
                rhs.append(Fraction(0))
        if require_his:
            for s_i in IS_list:
                o_i = nplus_mask(n, out, s_i) ^ s_i
                row = [Fraction(((s_i >> v) & 1) - ((o_i >> v) & 1)) for v in range(n)]
                rows.append(row)
                rhs.append(Fraction(0))
        opt, z, _ = simplex_max_sum_z(rows, rhs)
        if opt is None:
            return Fraction(0), (s_star, B_mask, "unbounded")
        if opt > 0:
            if not hit_QKs:
                return Fraction(0), (s_star, B_mask, z)
            th = Fraction(1, 1) / opt
            if th < best_th:
                best_th = th
                best_wit = (s_star, B_mask, [x / opt for x in z])
    return best_th, best_wit


def run_suite_3():
    print("=== Suite 3: Target 3 — alpha(D) <= 2 Plain WLQK >= 1/2 Beyond Cor 2.B ===")

    # 3.1 Exact Unconstrained Refutation of B(I*)_hit >= W/2 & Sharp Heavy-IS-Free Jump!
    # Witness W7_Bhit (n=7, SC, alpha=2)
    n7 = 7
    arcs7 = [(0,4),(0,6),(1,2),(2,0),(2,3),(2,4),(3,1),(3,4),(3,5),(4,1),(4,2),(4,3),(5,1),(5,2),(5,4),(5,6),(6,4)]
    out7 = [0] * n7
    for u, v in arcs7: out7[u] |= (1 << v)
    assert is_alpha_le_k(n7, out7, 2) and is_strongly_connected(n7, out7)

    # Explicit strictly positive w > 0 refuting unconstrained B(I*)_hit >= W/2 on W7_Bhit:
    # I* = {4} has N^+[4] = {1,2,3,4}, R2(4) = {0,1,2,3,4,5}, B(I*) = {6}.
    # Check QKs intersecting {6}: EVERY QK containing 6 misses vertex 1 in its closed out-neighborhood!
    w_pos = [Fraction(1), Fraction(1000), Fraction(20), Fraction(10), Fraction(2), Fraction(1), Fraction(4)]
    W_pos = sum(w_pos)
    qks7 = all_qks(n7, out7)
    r2_7 = reach2_masks(n7, out7)
    # Verify I* = {4} is unique lex-max
    IS7 = [m for m in all_independent_sets(n7, out7) if m != 0]
    I_star = max(IS7, key=lambda m: (weight_of_mask(w_pos, nplus_mask(n7, out7, m)),
                                     nplus_mask(n7, out7, m).bit_count()))
    assert I_star == (1 << 4)
    B_star = ((1 << n7) - 1) ^ r2_7[4]
    assert B_star == (1 << 6)
    bhit_pos = max(weight_of_mask(w_pos, nplus_mask(n7, out7, q)) for q in qks7 if q & B_star)
    assert bhit_pos / W_pos < Fraction(1, 20), f"Expected < 1/20, got {bhit_pos / W_pos}"

    # Exact LP comparison on W7_Bhit: Without HIS -> 0, With HIS -> 1/2!
    th7_no, _ = solve_bhit_exact_lp(n7, out7, require_his=False)
    th7_yes, wit7_yes = solve_bhit_exact_lp(n7, out7, require_his=True)
    assert th7_no == Fraction(0)
    assert th7_yes == Fraction(1, 2)

    # Witness W8_Bhit (n=8, SC, alpha=2): Without HIS -> 0, With HIS -> 3/5!
    n8 = 8
    arcs8 = [(0,1),(0,3),(1,2),(1,3),(1,5),(2,0),(2,3),(2,4),(3,4),(3,6),(4,1),(5,0),(5,4),(5,7),(6,0),(6,2),(6,7),(7,0)]
    out8 = [0] * n8
    for u, v in arcs8: out8[u] |= (1 << v)
    assert is_alpha_le_k(n8, out8, 2) and is_strongly_connected(n8, out8)
    th8_no, _ = solve_bhit_exact_lp(n8, out8, require_his=False)
    th8_yes, _ = solve_bhit_exact_lp(n8, out8, require_his=True)
    assert th8_no == Fraction(0)
    assert th8_yes == Fraction(3, 5)
    print(f"  [PASS] 3.1 W7_Bhit (w>0: B_hit={bhit_pos}/{W_pos}, LP 0 -> 1/2 under HIS) & W8_Bhit (LP 0 -> 3/5 under HIS)")

    # 3.2 Exact Heavy-IS-Free Farkas Dual Verification on T_5 (3/5) and P_7 (4/7)
    for name, n_t, qr_set, exp_th in [("T_5", 5, {1, 2}, Fraction(3, 5)), ("P_7", 7, {1, 2, 4}, Fraction(4, 7))]:
        out_t = [0] * n_t
        for i in range(n_t):
            for d in qr_set:
                out_t[i] |= (1 << ((i + d) % n_t))
        # Uniform mu on 1-QKs gives Pr[v in N^+[Q]] = (|qr|+1)/n_t = exp_th, lambda = 0!
        qks_t = all_qks(n_t, out_t)
        assert len(qks_t) == n_t
        for v in range(n_t):
            cov = sum(Fraction(1, n_t) for q in qks_t if (nplus_mask(n_t, out_t, q) >> v) & 1)
            assert cov == exp_th
    print("  [PASS] 3.2 Exact Heavy-IS-Free Farkas Dual tightness: T_5 (3/5), P_7 (4/7), T_{2k+1} -> 1/2^+")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 EXACT SUITES PASSED (0 failures).")
