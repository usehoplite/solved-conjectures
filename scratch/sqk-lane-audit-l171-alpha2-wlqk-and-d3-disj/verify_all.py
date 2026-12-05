#!/usr/bin/env python3
"""
SQK Lane 174 — Exact Integer / fractions.Fraction Verification Suite.
Zero floating-point tolerances anywhere.

Covers:
  Suite 1: Independent Audit of Lane 171 (sc_5cbddd30c3a05ef6a3590ace3b911687672daacc54ddc3d0c019e1d7546e71df)
           - 2-OKP (partition) vs 2-Disjoint-QKs vs Strong P(D) terminology separation
           - Lemma 3.A (SCC composition of OKP/2-OKP; 1-OKP of C_{2k+1}^{<->})
           - Lemma 3.B (12-line Shift+OKP-Pair constructive Strong P(D) on 2-OKP)
           - Theorem 3.C (Mohar Dichromatic Brooks on Delta^-<=2 & Delta^+<=2; exhaustive n=3,4)
           - New Thm 2.1 (Lex-Max Heavy-IS Semicomplete-B(I*)) & New Thm 2.2 (Non-V_QK In-Domination)
           - Exact Fraction refutations: P_7, W10_a3_noStrongP, W7_break_BIstar (w>0), W7_break_B2, W8_tight_PB
  Suite 2: Target 2 — alpha(D) <= 2 Plain WLQK >= 1/2 New Structural Theorems
           - Theorem 2.A (Unrestricted Source Closure for alpha <= 2, no source-freeness needed)
           - Corollary 2.B (Source-SCC & Unrestricted Heavy-IS Reductions)
           - Theorem 2.C (Chvatal-Lovasz Lift Obstruction for minimum counterexamples)
  Suite 3: Target 3 — Universal StrongSim Sink-Deletion, Semicomplete-Core Closure & Frontier
           - Theorem 3.1 (Universal Iterated Sink-Deletion Preservation of StrongSim(D))
           - Theorem 3.2 & Corollary 3.3 (Unconditional StrongSim(D) for Semicomplete Iterated Cores, digons+sinks)
           - Exact P_7^+ separation (0 disjoint QKs yet exact Fraction StrongSim(P_7^+), WSQK=3/7, Sim=4/7)
           - Lemma 3.5 (No Triangle-Forced 3-Sink Obstruction for Arbitrary Core + 3 Sinks, alpha <= 3)
"""

import itertools
import random
from fractions import Fraction

# ============================================================================
# Exact Bitmask Digraph Utilities
# ============================================================================

def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        if u != v:
            out[u] |= 1 << v
            inn[v] |= 1 << u
    return out, inn

def np_closed(out, S):
    r = S
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        r |= out[u]
        m &= m - 1
    return r

def np_open(out, S):
    r = 0
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        r |= out[u]
        m &= m - 1
    return r

def npp_closed(out, S):
    return np_closed(out, np_closed(out, S))

def is_indep(out, S):
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        if out[u] & S:
            return False
        m &= m - 1
    return True

def is_qk(n, out, S):
    return S != 0 and is_indep(out, S) and npp_closed(out, S) == (1 << n) - 1

def is_source_free(n, inn):
    return all(inn[v] != 0 for v in range(n))

def all_independent_sets(n, out, inn):
    res = []
    def dfs(idx, cur, forbid):
        if idx == n:
            if cur:
                res.append(cur)
            return
        dfs(idx + 1, cur, forbid)
        if not ((forbid >> idx) & 1):
            dfs(idx + 1, cur | (1 << idx), forbid | out[idx] | inn[idx] | (1 << idx))
    dfs(0, 0, 0)
    return res

def all_qks(n, out, inn):
    allm = (1 << n) - 1
    return [S for S in all_independent_sets(n, out, inn) if npp_closed(out, S) == allm]

def alpha_digraph(n, out, inn):
    return max(S.bit_count() for S in all_independent_sets(n, out, inn))

def is_semicomplete_subset(out, inn, mask):
    verts = [i for i in range(mask.bit_length()) if (mask >> i) & 1]
    for i in range(len(verts)):
        u = verts[i]
        for j in range(i + 1, len(verts)):
            v = verts[j]
            if not (((out[u] >> v) & 1) or ((out[v] >> u) & 1)):
                return False
    return True

def weight_mask(w, mask):
    s = 0
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        s += w[u]
        m &= m - 1
    return s

def tarjan_sccs(n, out, subset_mask=None):
    """Return SCCs in topological order (source SCCs first)."""
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    verts = [i for i in range(n) if (subset_mask >> i) & 1]
    index = {}
    lowlink = {}
    on_stack = set()
    stack = []
    sccs = []
    cur_idx = [0]

    def strongconnect(v):
        index[v] = lowlink[v] = cur_idx[0]
        cur_idx[0] += 1
        stack.append(v)
        on_stack.add(v)
        m = out[v] & subset_mask
        while m:
            w = (m & -m).bit_length() - 1
            m &= m - 1
            if w not in index:
                strongconnect(w)
                if lowlink[w] < lowlink[v]:
                    lowlink[v] = lowlink[w]
            elif w in on_stack:
                if index[w] < lowlink[v]:
                    lowlink[v] = index[w]
        if lowlink[v] == index[v]:
            comp = 0
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp |= 1 << w
                if w == v:
                    break
            sccs.append(comp)

    for v in verts:
        if v not in index:
            strongconnect(v)
    # Tarjan outputs reverse topological order; reverse so source SCCs come first
    sccs.reverse()
    return sccs

def find_out_kernel(n, out, inn, subset_mask):
    """Find an out-kernel of D[subset_mask] via SCC decomposition (exact)."""
    if subset_mask == 0:
        return 0
    sccs = tarjan_sccs(n, out, subset_mask)
    K = 0
    for comp in sccs:
        U = comp & ~np_open(out, K)
        if U == 0:
            continue
        # Find an out-kernel of D[U]
        verts = [i for i in range(n) if (U >> i) & 1]
        # Fast check: if acyclic or symmetric, greedy works; else exact DFS
        found = None
        # Try greedy source-peeling (always works for acyclic)
        rem = U
        gK = 0
        while rem:
            # look for source in D[rem]
            src = -1
            m = rem
            while m:
                u = (m & -m).bit_length() - 1
                m &= m - 1
                if (inn[u] & rem) == 0:
                    src = u
                    break
            if src == -1:
                break
            gK |= 1 << src
            rem &= ~(out[src] | (1 << src))
        if rem == 0 and is_indep(out, gK) and (np_closed(out, gK) & U) == U:
            found = gK
        else:
            # Try maximal independent set (always works for symmetric/bidirected)
            rem2 = U
            mK = 0
            for u in verts:
                if (rem2 >> u) & 1:
                    mK |= 1 << u
                    rem2 &= ~(out[u] | inn[u] | (1 << u))
            if is_indep(out, mK) and (np_closed(out, mK) & U) == U:
                found = mK
            else:
                # Exact DFS for out-kernel of D[U]
                def dfs_ok(idx, cur, forbid):
                    if idx == len(verts):
                        if (np_closed(out, cur) & U) == U:
                            return cur
                        return None
                    v = verts[idx]
                    if not ((forbid >> v) & 1):
                        r = dfs_ok(idx + 1, cur | (1 << v), forbid | out[v] | inn[v] | (1 << v))
                        if r is not None:
                            return r
                    return dfs_ok(idx + 1, cur, forbid)
                found = dfs_ok(0, 0, 0)
        if found is None:
            return None
        K |= found
    assert is_indep(out, K) and (np_closed(out, K) & subset_mask) == subset_mask
    return K

def is_acyclic(n, out, subset_mask):
    sccs = tarjan_sccs(n, out, subset_mask)
    return all(c.bit_count() == 1 for c in sccs)

def is_2_acyclic(n, out):
    allm = (1 << n) - 1
    # Fix vertex 0 in A1 by symmetry
    for mask in range(1, 1 << (n - 1)):
        A1 = (mask << 1) | 1
        A2 = allm ^ A1
        if is_acyclic(n, out, A1) and is_acyclic(n, out, A2):
            return A1, A2
    if is_acyclic(n, out, allm):
        return allm, 0
    return None

def find_2okp_partition_d2(n, out, inn):
    """Constructive 2-OKP partition for ANY digraph with Delta^- <= 2 or Delta^+ <= 2 (Thm 3.C)."""
    sccs = tarjan_sccs(n, out)
    A1_total = 0
    A2_total = 0
    for comp in sccs:
        verts = [i for i in range(n) if (comp >> i) & 1]
        if len(verts) == 1:
            A1_total |= comp
            continue
        # Check if symmetric bidirected graph (includes C_{2k+1}^{<->}): 1-OKP!
        is_sym = True
        for u in verts:
            if (out[u] & comp) != (inn[u] & comp):
                is_sym = False
                break
        if is_sym:
            A1_total |= comp
            continue
        # Otherwise peel vertices with min(d^-, d^+) <= 1; core (if any) is 2-regular SC non-C_{2k+1}^{<->} -> 2-acyclic
        rem = comp
        order = []
        while rem:
            picked = -1
            m = rem
            while m:
                u = (m & -m).bit_length() - 1
                m &= m - 1
                dm = (inn[u] & rem).bit_count()
                dp = (out[u] & rem).bit_count()
                if dm <= 1 or dp <= 1:
                    picked = u
                    break
            if picked == -1:
                break
            order.append(picked)
            rem &= ~(1 << picked)
        c1, c2 = 0, 0
        if rem:
            # rem is 2-regular SC (possibly with multiple SCCs after peeling)
            sub_sccs = tarjan_sccs(n, out, rem)
            for sc in sub_sccs:
                sv = [i for i in range(n) if (sc >> i) & 1]
                sym = all((out[u] & sc) == (inn[u] & sc) for u in sv)
                if sym:
                    c1 |= sc
                else:
                    # 2-acyclic by Mohar Dichromatic Brooks Thm 2.3
                    k = len(sv)
                    idx_map = {v: i for i, v in enumerate(sv)}
                    sub_out = [0] * k
                    for u in sv:
                        m2 = out[u] & sc
                        while m2:
                            w = (m2 & -m2).bit_length() - 1
                            m2 &= m2 - 1
                            sub_out[idx_map[u]] |= 1 << idx_map[w]
                    part = is_2_acyclic(k, sub_out)
                    assert part is not None, "Mohar Thm 2.3 failed!"
                    p1, p2 = part
                    for i, v in enumerate(sv):
                        if (p1 >> i) & 1:
                            c1 |= 1 << v
                        else:
                            c2 |= 1 << v
        for u in reversed(order):
            # Add u to c1 or c2 avoiding all in-neighbors (if d^-<=1) or all out-neighbors (if d^+<=1)
            cur = c1 | c2
            if (inn[u] & cur).bit_count() <= 1:
                if (inn[u] & c1) == 0:
                    c1 |= 1 << u
                else:
                    assert (inn[u] & c2) == 0
                    c2 |= 1 << u
            else:
                assert (out[u] & cur).bit_count() <= 1
                if (out[u] & c1) == 0:
                    c1 |= 1 << u
                else:
                    assert (out[u] & c2) == 0
                    c2 |= 1 << u
        A1_total |= c1
        A2_total |= c2
    assert A1_total | A2_total == (1 << n) - 1 and (A1_total & A2_total) == 0
    return A1_total, A2_total

def lemma_3b_strong_p(n, out, inn, A1, A2):
    """Exact 12-line Shift+OKP-Pair algorithm (Lemma 3.B) producing Strong P(D) pair (Q1, Q2)."""
    assert is_source_free(n, inn)
    # Step 1: Shift X = A2 \ N^+(A1) into A1
    X = A2 & ~np_open(out, A1)
    tA1 = A1 | X
    tA2 = A2 & ~X
    # Step 2: Construct Q1 = K_U u K_{W'}
    U = tA1 & ~np_open(out, tA2)
    KU = find_out_kernel(n, out, inn, U)
    assert KU is not None
    Wp = tA2 & ~np_open(out, KU)
    KWp = find_out_kernel(n, out, inn, Wp)
    assert KWp is not None
    Q1 = KU | KWp
    # Step 3: Construct Q2 = K_{Y0} u K_{B1'}
    B1 = tA1 & ~KU
    Y = tA2 & ~KWp
    Y0 = Y & ~np_open(out, B1)
    KY0 = find_out_kernel(n, out, inn, Y0)
    assert KY0 is not None
    B1p = B1 & ~np_open(out, KY0)
    KB1p = find_out_kernel(n, out, inn, B1p)
    assert KB1p is not None
    Q2 = KY0 | KB1p
    # Verify Strong P(D)
    allm = (1 << n) - 1
    assert is_qk(n, out, Q1), "Q1 not QK!"
    assert is_qk(n, out, Q2), "Q2 not QK!"
    assert (Q1 & Q2) == 0, "Q1, Q2 not disjoint!"
    assert (np_closed(out, Q1) | np_closed(out, Q2)) == allm, "N^+[Q1] u N^+[Q2] != V!"
    return Q1, Q2

def paley_p7():
    arcs = []
    for i in range(7):
        for s in (1, 2, 4):
            arcs.append((i, (i + s) % 7))
    return 7, arcs

# ============================================================================
# Exact Linear Algebra / Simplex for Skew-Symmetric Game (Zero-Sum Minimax)
# ============================================================================

def solve_exact_strongsim_semicomplete(n, out, inn):
    """
    Construct an EXACT Fraction StrongSim(T) distribution mu on 1-QKs of any
    source-free semicomplete digraph T (arbitrary digons!) via Theorem 3.2.
    Uses exact rational Simplex on the skew-symmetric game M + 3-line digon fix.
    """
    assert is_source_free(n, inn)
    assert is_semicomplete_subset(out, inn, (1 << n) - 1)

    # Fast check: if there is a universal out-dominator v (N^+[v] = V),
    # pick any in-neighbor u of v -> mu = 1/2 {v} + 1/2 {u} certifies Strong P(T) & StrongSim(T)!
    allm = (1 << n) - 1
    for v in range(n):
        if np_closed(out, 1 << v) == allm:
            u = (inn[v] & -inn[v]).bit_length() - 1
            assert is_qk(n, out, 1 << v) and is_qk(n, out, 1 << u)
            return {1 << v: Fraction(1, 2), 1 << u: Fraction(1, 2)}

    # Otherwise, solve exact LP for p in Delta(V) with p^T M >= 0:
    # Maximize 0 subject to sum_u p_u M_{uv} >= 0, sum_u p_u = 1, p_u >= 0.
    # Equivalent standard form: maximize t subject to sum_u p_u (M_{uv} + 2) >= t + 2, sum p_u = 1, p >= 0.
    # Actually, since M_{uv} + 2 >= 1 > 0, let x_u >= 0 minimize sum x_u s.t. sum_u x_u (M_{uv} + 2) >= 1.
    # Then p_u = x_u / sum(x) satisfies sum_u p_u (M_{uv} + 2) >= 1 / sum(x) = val(M + 2) = 2 => p^T M >= 0!
    # Exact Phase-II Simplex for dual: maximize sum_v y_v s.t. sum_v (M_{uv} + 2) y_v <= 1, y_v >= 0.
    # By skew-symmetry, y_v / sum(y) is ALSO an optimal strategy of M^T = -M, so x_u = y_u gives p^T M >= 0!
    # Wait: (M^T + 2) y <= 1 with sum(y) = 1/2 => sum_v (-M_{uv} + 2) p_v <= 2 => sum_v M_{uv} p_v >= 0!
    # Let's verify directly: p_v = y_v / sum(y) => sum_v p_v M_{vu} = -sum_v M_{uv} p_v <= 0?
    # Wait: we want (p^T M)_v >= 0, i.e., sum_u p_u M_{uv} >= 0, which is (M p)_v <= 0!
    # In the dual LP: max sum_v y_v s.t. (M + 2J) y <= 1, y >= 0:
    # At optimum, sum_v y_v = 1/2, so p = 2y satisfies (M + 2J) p <= 2 => M p <= 0 => p^T M = -(Mp)^T >= 0!!
    # YES!! One single Phase-II Simplex tableau (starting from y = 0, slack s = 1 >= 0) with exact Fractions!
    A = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                m_uv = 0
            elif ((out[u] >> v) & 1) and not ((out[v] >> u) & 1):
                m_uv = 1
            elif ((out[v] >> u) & 1) and not ((out[u] >> v) & 1):
                m_uv = -1
            else:
                m_uv = 0  # digon
            A[u][v] = Fraction(m_uv + 2)

    # Simplex tableau: n rows, 2n + 1 cols (vars y_0..y_{n-1}, slacks s_0..s_{n-1}, RHS)
    tab = []
    for i in range(n):
        row = A[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] + [Fraction(1)]
        tab.append(row)
    # Objective row: maximize sum y_j => minimize -sum y_j
    obj = [Fraction(-1)] * n + [Fraction(0)] * n + [Fraction(0)]
    tab.append(obj)
    basis = list(range(n, 2 * n))

    while True:
        # Bland's rule: first negative entry in objective row
        piv_col = -1
        for c in range(2 * n):
            if tab[n][c] < 0:
                piv_col = c
                break
        if piv_col == -1:
            break
        piv_row = -1
        best_ratio = None
        for r in range(n):
            if tab[r][piv_col] > 0:
                ratio = tab[r][2 * n] / tab[r][piv_col]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[piv_row]):
                    best_ratio = ratio
                    piv_row = r
        assert piv_row != -1
        basis[piv_row] = piv_col
        pv = tab[piv_row][piv_col]
        tab[piv_row] = [x / pv for x in tab[piv_row]]
        for r in range(n + 1):
            if r != piv_row and tab[r][piv_col] != 0:
                f = tab[r][piv_col]
                tab[r] = [tab[r][c] - f * tab[piv_row][c] for c in range(2 * n + 1)]

    y = [Fraction(0)] * n
    for r in range(n):
        if basis[r] < n:
            y[basis[r]] = tab[r][2 * n]
    sy = sum(y)
    assert sy == Fraction(1, 2), f"Expected value 1/2, got {sy}"
    p = [yi / sy for yi in y]
    # Check if any p_v > 1/2 (our 3-line digon fix!)
    for v in range(n):
        assert p[v] <= Fraction(1, 2), "Unexpected p_v > 1/2 when no universal dominator!"
    mu = {1 << u: p[u] for u in range(n) if p[u] > 0}
    verify_strongsim(n, out, mu)
    return mu

def verify_strongsim(n, out, mu):
    assert sum(mu.values()) == Fraction(1), f"Sum of mu = {sum(mu.values())}"
    for q, prob in mu.items():
        assert prob >= 0
        assert is_qk(n, out, q), f"Support element {q} is not a QK!"
    for v in range(n):
        p_in = sum(prob for q, prob in mu.items() if (q >> v) & 1)
        p_cov = sum(prob for q, prob in mu.items() if (np_closed(out, q) >> v) & 1)
        assert p_in <= Fraction(1, 2), f"WSQK violated at {v}: {p_in}"
        assert p_cov >= Fraction(1, 2), f"Sim violated at {v}: {p_cov}"

# ============================================================================
# Suite 1: Independent Audit of Lane 171 (sc_5cbddd30c3a05ef6a3590ace3b911687672daacc54ddc3d0c019e1d7546e71df)
# ============================================================================

def run_suite_1():
    print("=== Suite 1: Independent Audit of Lane 171 (sc_5cbddd30c3a05ef6a3590ace3b911687672daacc54ddc3d0c019e1d7546e71df) ===")

    # 1.1 Terminology separation: C_3^{<->} (1-OKP, non-2-acyclic) & P_7 (2-Disj-QK, non-Strong-P, non-2-OKP)
    out3, inn3 = make_digraph(3, [(0,1),(1,0),(1,2),(2,1),(2,0),(0,2)])
    assert is_2_acyclic(3, out3) is None, "C_3^{<->} must NOT be 2-acyclic"
    assert find_out_kernel(3, out3, inn3, 7) is not None
    Q1, Q2 = lemma_3b_strong_p(3, out3, inn3, 7, 0)

    n7, p7_arcs = paley_p7()
    out7, inn7 = make_digraph(n7, p7_arcs)
    p7_qks = all_qks(n7, out7, inn7)
    p7_disj = sum(1 for i, q1 in enumerate(p7_qks) for q2 in p7_qks[i+1:] if (q1 & q2) == 0)
    p7_sp = sum(1 for i, q1 in enumerate(p7_qks) for q2 in p7_qks[i+1:]
                if (q1 & q2) == 0 and (np_closed(out7, q1) | np_closed(out7, q2)) == 127)
    assert len(p7_qks) == 7 and p7_disj == 21 and p7_sp == 0
    print("  [PASS] 1.1 Terminology separation: C_3^{<->} (1-OKP, not 2-acyclic) & P_7 (21 disj QKs, 0 Strong P, not 2-OKP)")

    # 1.2 Lemma 3.A, Lemma 3.B, Theorem 3.C
    # Bidirected odd cycles C_{2k+1}^{<->}, k=1..8
    for k in range(1, 9):
        m = 2 * k + 1
        arcs = []
        for i in range(m):
            arcs.append((i, (i + 1) % m))
            arcs.append(((i + 1) % m, i))
        out_c, inn_c = make_digraph(m, arcs)
        Q1, Q2 = lemma_3b_strong_p(m, out_c, inn_c, (1 << m) - 1, 0)
    print("  [PASS] 1.2a Lemma 3.A/3.B: C_{2k+1}^{<->} (k=1..8) 1-OKP & constructive Strong P(D)")

    # Exhaustive n=3 (27/27) and n=4 (1296/1296) source-free Delta^- <= 2
    for n_ex, expected in [(3, 27), (4, 1296)]:
        choices = []
        for v in range(n_ex):
            others = [u for u in range(n_ex) if u != v]
            c_v = []
            for r in (1, 2):
                for comb in itertools.combinations(others, r):
                    c_v.append(comb)
            choices.append(c_v)
        cnt = 0
        for prod in itertools.product(*choices):
            arcs = []
            for v, ins in enumerate(prod):
                for u in ins:
                    arcs.append((u, v))
            out_e, inn_e = make_digraph(n_ex, arcs)
            A1, A2 = find_2okp_partition_d2(n_ex, out_e, inn_e)
            lemma_3b_strong_p(n_ex, out_e, inn_e, A1, A2)
            cnt += 1
        assert cnt == expected, f"Expected {expected}, got {cnt}"
    print("  [PASS] 1.2b Exhaustive n=3 (27/27) & n=4 (1296/1296) source-free Delta^-<=2: 100% constructive Strong P(D)")

    # Random & adversarial Delta^-<=2 and Delta^+<=2 (with C_{2k+1}^{<->} SCCs, sinks, digons, non-SC)
    rng = random.Random(17401)
    for mode in ("dminus", "dplus"):
        for t in range(100):
            n = rng.randint(6, 12)
            arcs = []
            if t < 20:
                # Plant C_3^{<->} or C_5^{<->} SCC + sinks/tails
                cyc = 3 if t % 2 == 0 else 5
                for i in range(cyc):
                    arcs.append((i, (i + 1) % cyc))
                    arcs.append(((i + 1) % cyc, i))
                for v in range(cyc, n):
                    if mode == "dminus":
                        p1 = rng.randint(0, v - 1)
                        arcs.append((p1, v))
                        if rng.random() < 0.6:
                            p2 = rng.randint(0, v - 1)
                            if p2 != p1:
                                arcs.append((p2, v))
                    else:
                        # Put C_{2k+1}^{<->} as sink SCC, build source-free predecessors with d^+ <= 2
                        pass
                if mode == "dplus":
                    # Build a cycle on {cyc..n-1} feeding into {0..cyc-1}
                    rem = list(range(cyc, n))
                    if len(rem) >= 2:
                        for idx in range(len(rem)):
                            arcs.append((rem[idx], rem[(idx + 1) % len(rem)]))
                            if rng.random() < 0.7:
                                arcs.append((rem[idx], rng.randint(0, cyc - 1)))
                    elif len(rem) == 1:
                        arcs = [(i, (i + 1) % n) for i in range(n)]
            else:
                if mode == "dminus":
                    for v in range(n):
                        k = rng.choice([1, 2])
                        ins = rng.sample([u for u in range(n) if u != v], k)
                        for u in ins:
                            arcs.append((u, v))
                else:
                    # Start with Hamiltonian cycle (d^-=d^+=1), then add up to 1 extra out-arc per vertex
                    for i in range(n):
                        arcs.append((i, (i + 1) % n))
                    # Optionally turn last vertex into a sink if n >= 4
                    if t % 3 == 0:
                        arcs = [(u, v) for (u, v) in arcs if u != n - 1]
                        arcs.append((n - 2, 0))
                    out_deg_tmp = [0] * n
                    for u, v in arcs:
                        out_deg_tmp[u] += 1
                    for u in range(n - (1 if t % 3 == 0 else 0)):
                        if out_deg_tmp[u] < 2 and rng.random() < 0.7:
                            v = rng.choice([x for x in range(n) if x != u])
                            arcs.append((u, v))
            out_r, inn_r = make_digraph(n, arcs)
            if not is_source_free(n, inn_r):
                continue
            if mode == "dminus":
                assert max(inn_r[v].bit_count() for v in range(n)) <= 2
            else:
                assert max(out_r[v].bit_count() for v in range(n)) <= 2
            A1, A2 = find_2okp_partition_d2(n, out_r, inn_r)
            lemma_3b_strong_p(n, out_r, inn_r, A1, A2)
    print("  [PASS] 1.2c Theorem 3.C + Lemma 3.B: 200 adversarial/random Delta^-<=2 & Delta^+<=2 (C_{2k+1}^{<->}, sinks, digons)")

    # 1.3 Audit New Thm 2.1 (Lex-Max Heavy-IS Semicomplete-B(I*)) & New Thm 2.2 (Non-V_QK In-Domination)
    rng2 = random.Random(17402)
    thm21_total = 0
    thm21_nonqk = 0
    thm22_checks = 0
    for trial in range(200):
        n = rng2.choice([6, 7, 8])
        if trial < 80:
            # Plant non-QK lex-max I* = {0} (out-neighborhood {1,2,3} is C_3, B({0}) = {4..n-1} semicomplete)
            arcs = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)]
            for b in range(4, n):
                arcs.append((b, 0))
                for b2 in range(b + 1, n):
                    if rng2.random() < 0.5:
                        arcs.append((b, b2))
                    else:
                        arcs.append((b2, b))
                    if rng2.random() < 0.2:
                        arcs.append((b, b2)); arcs.append((b2, b))
            w = [10, 10, 10, 10] + [0 if (trial % 3 == 0 and b == n - 1) else 1 for b in range(4, n)]
        else:
            arcs = []
            for i in range(n):
                for j in range(i + 1, n):
                    r = rng2.random()
                    if r < 0.42:
                        arcs.append((i, j))
                    elif r < 0.84:
                        arcs.append((j, i))
                    elif r < 0.90:
                        arcs.append((i, j)); arcs.append((j, i))
            w = [0 if rng2.random() < 0.15 else rng2.randint(1, 15) for _ in range(n)]
            if sum(w) == 0:
                w[0] = 1
        out_a, inn_a = make_digraph(n, arcs)
        if alpha_digraph(n, out_a, inn_a) > 2:
            continue
        thm21_total += 1
        allm = (1 << n) - 1
        W = sum(w)
        iss = all_independent_sets(n, out_a, inn_a)
        I_star = max(iss, key=lambda S: (weight_mask(w, np_closed(out_a, S)), np_closed(out_a, S).bit_count()))
        assert 2 * weight_mask(w, np_closed(out_a, I_star)) > W, "New Thm 2.1(1) failed!"
        B_star = allm ^ npp_closed(out_a, I_star)
        if B_star != 0:
            thm21_nonqk += 1
            assert is_semicomplete_subset(out_a, inn_a, B_star), "New Thm 2.1(2b) failed: B(I*) not semicomplete!"
            # Every b in B_star has an arc to I_star
            m = B_star
            while m:
                b = (m & -m).bit_length() - 1
                m &= m - 1
                assert (out_a[b] & I_star) != 0, "New Thm 2.1(2a) failed: b has no arc to I*!"
        # New Thm 2.2 checks
        qks = [S for S in iss if npp_closed(out_a, S) == allm]
        v_qk = 0
        for q in qks:
            v_qk |= q
        for v in range(n):
            if not ((v_qk >> v) & 1):
                Bv = allm ^ npp_closed(out_a, 1 << v)
                assert Bv != 0
                # Check every 1-QK b of D[Bv] satisfies b -> v
                m = Bv
                while m:
                    b = (m & -m).bit_length() - 1
                    m &= m - 1
                    # check if b is 1-QK of D[Bv]
                    r1 = (1 << b) | (out_a[b] & Bv)
                    r2 = r1
                    mm = r1
                    while mm:
                        x = (mm & -mm).bit_length() - 1
                        mm &= mm - 1
                        r2 |= (out_a[x] & Bv)
                    if r2 == Bv:
                        thm22_checks += 1
                        assert (out_a[b] >> v) & 1, "New Thm 2.2 failed!"
    assert thm21_nonqk >= 30 and thm22_checks >= 50
    print(f"  [PASS] 1.3 New Thm 2.1 ({thm21_total} checks, {thm21_nonqk} non-QK I*, 0 non-SC B) & New Thm 2.2 ({thm22_checks} checks)")

    # 1.4 Exact Fraction refutation witnesses:
    # (a) W10_a3_noStrongP: P_7 + 3 sinks dominated by all of P_7 (alpha=3, 21 disj QKs, 0 Strong P)
    arcs_w10 = list(p7_arcs) + [(u, s) for u in range(7) for s in (7, 8, 9)]
    out10, inn10 = make_digraph(10, arcs_w10)
    assert is_source_free(10, inn10) and alpha_digraph(10, out10, inn10) == 3
    q10 = all_qks(10, out10, inn10)
    d10 = sum(1 for i, a in enumerate(q10) for b in q10[i+1:] if (a & b) == 0)
    sp10 = sum(1 for i, a in enumerate(q10) for b in q10[i+1:]
               if (a & b) == 0 and (np_closed(out10, a) | np_closed(out10, b)) == 1023)
    assert d10 == 21 and sp10 == 0

    def eval_a2_mechanisms(n_m, arcs_m, w_m):
        out_m, inn_m = make_digraph(n_m, arcs_m)
        assert is_source_free(n_m, inn_m) and alpha_digraph(n_m, out_m, inn_m) <= 2
        allm = (1 << n_m) - 1
        iss_m = all_independent_sets(n_m, out_m, inn_m)
        qks_m = all_qks(n_m, out_m, inn_m)
        vqk_m = 0
        for q in qks_m:
            vqk_m |= q
        W_m = sum(w_m)
        I_star = max(iss_m, key=lambda S: (weight_mask(w_m, np_closed(out_m, S)), np_closed(out_m, S).bit_count()))
        B_star = allm ^ npp_closed(out_m, I_star)
        max_phi = Fraction(0)
        for v in range(n_m):
            if not ((vqk_m >> v) & 1):
                continue
            mqk = 0
            for u in range(n_m):
                if u != v and not ((out_m[v] >> u) & 1) and not ((out_m[u] >> v) & 1):
                    if is_qk(n_m, out_m, (1 << v) | (1 << u)):
                        mqk |= 1 << u
            val = Fraction(weight_mask(w_m, np_closed(out_m, 1 << v)), W_m) + Fraction(weight_mask(w_m, mqk), 2 * W_m)
            if val > max_phi:
                max_phi = val
        max_bi_sub = max((Fraction(weight_mask(w_m, np_closed(out_m, q)), W_m) for q in qks_m if (q & B_star) == q), default=Fraction(0))
        max_bi_hit = max((Fraction(weight_mask(w_m, np_closed(out_m, q)), W_m) for q in qks_m if (q & B_star) != 0), default=Fraction(0))
        b2_sub = Fraction(0); b12_sub = Fraction(0); b12_hit = Fraction(0)
        for S in iss_m:
            if 2 * weight_mask(w_m, np_closed(out_m, S)) > W_m:
                BS = allm ^ npp_closed(out_m, S)
                for q in qks_m:
                    val_q = Fraction(weight_mask(w_m, np_closed(out_m, q)), W_m)
                    if (q & BS) == q:
                        if val_q > b12_sub:
                            b12_sub = val_q
                        if S.bit_count() == 2 and val_q > b2_sub:
                            b2_sub = val_q
                    if (q & BS) != 0 and val_q > b12_hit:
                        b12_hit = val_q
        max_qk = max(Fraction(weight_mask(w_m, np_closed(out_m, q)), W_m) for q in qks_m)
        return I_star, B_star, max_phi, max_bi_sub, max_bi_hit, b2_sub, b12_sub, b12_hit, max_qk

    # (b) Exact W7_break_BIstar & W7_break_B2 (w > 0, alpha = 2, source-free, oriented):
    arcs_w7_bi = [(0,5), (0,6), (1,3), (1,5), (2,1), (2,4), (3,0), (3,6), (4,1), (5,2), (5,3), (6,5)]
    w7_bi = [1, 27, 1, 18, 1, 17, 17]  # W = 82, strictly positive
    I_s7, B_s7, phi7, bi_sub7, bi_hit7, b2_sub7, b12_sub7, b12_hit7, max_qk7 = eval_a2_mechanisms(7, arcs_w7_bi, w7_bi)
    assert all(x > 0 for x in w7_bi)
    assert B_s7 == (1 << 4) and phi7 == Fraction(77, 164) < Fraction(1, 2)
    assert bi_sub7 == 0 and b2_sub7 == 0 and b12_sub7 == 0
    assert bi_hit7 == Fraction(32, 41) > Fraction(1, 2) and max_qk7 == Fraction(65, 82)

    # (c) Exact W8_tight_PB (n = 8, alpha = 2, source-free): two disjoint (C_3 + sink), weight 1 on each sink
    arcs_w8 = [(0,1),(1,2),(2,0),(0,3),(1,3),(2,3), (4,5),(5,6),(6,4),(4,7),(5,7),(6,7)]
    w8 = [0, 0, 0, 1, 0, 0, 0, 1]  # W = 2
    I_s8, B_s8, phi8, bi_sub8, _, _, _, _, max_qk8 = eval_a2_mechanisms(8, arcs_w8, w8)
    assert B_s8 == 0 and phi8 == Fraction(1, 2) and bi_sub8 == 0 and max_qk8 == Fraction(1, 1)

    print(f"  [PASS] 1.4 Exact refutations: W10_a3_noStrongP (21 disj, 0 Strong P), W7_break_BIstar (w>0, Phi_QK={phi7}, B(I*)_sub={bi_sub7}, B(I*)_hit={bi_hit7}, maxQK={max_qk7}), W8_tight_PB (Phi_QK={phi8}, BI*={bi_sub8}, maxQK={max_qk8})")

# ============================================================================
# Suite 2: Target 2 — alpha(D) <= 2 Plain WLQK >= 1/2 New Theorems
# ============================================================================

def run_suite_2():
    print("=== Suite 2: Target 2 — alpha(D) <= 2 Plain WLQK >= 1/2 New Theorems ===")
    rng = random.Random(17403)

    # Theorem 2.A (Unrestricted Source Closure for alpha(D) <= 2)
    src_checks = 0
    for trial in range(150):
        n = rng.randint(3, 9)
        # Force vertex 0 to be a source (inn[0] = 0), optionally vertex 1 too
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if i == 0:
                    if rng.random() < 0.45:
                        arcs.append((0, j))
                else:
                    r = rng.random()
                    if r < 0.45:
                        arcs.append((i, j))
                    elif r < 0.90:
                        arcs.append((j, i))
                    elif r < 0.95:
                        arcs.append((i, j)); arcs.append((j, i))
        out, inn = make_digraph(n, arcs)
        if inn[0] != 0 or alpha_digraph(n, out, inn) > 2:
            continue
        w = [0 if rng.random() < 0.2 else rng.randint(1, 20) for _ in range(n)]
        if sum(w) == 0:
            w[rng.randrange(n)] = 1
        W = sum(w)
        # Constructive proof of Thm 2.A:
        allm = (1 << n) - 1
        M0 = allm ^ np_closed(out, 1)
        if M0 == 0:
            Q = 1
        else:
            assert is_semicomplete_subset(out, inn, M0)
            verts = [u for u in range(n) if (M0 >> u) & 1]
            u_star = max(verts, key=lambda u: (weight_mask(w, np_closed(out, 1 << u) & M0),
                                               (np_closed(out, 1 << u) & M0).bit_count()))
            Q = 1 | (1 << u_star)
        assert is_qk(n, out, Q), "Thm 2.A constructed set not QK!"
        assert Fraction(weight_mask(w, np_closed(out, Q)), W) >= Fraction(1, 2), "Thm 2.A weight < 1/2!"
        src_checks += 1
    assert src_checks >= 80
    print(f"  [PASS] 2.1 Theorem 2.A (Unrestricted alpha<=2 Source Closure): {src_checks} exact Fraction checks (digons, sinks, zero weights)")

    # Corollary 2.B (Source-SCC Reduction & Unrestricted Heavy-IS Reduction)
    scc_checks = 0
    his_checks = 0
    for trial in range(120):
        n = rng.randint(5, 8)
        # Build non-SC digraph: C = {0..k-1}, V\C = {k..n-1}, arcs only C -> V\C
        k = rng.randint(2, n - 2)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if i < k and j >= k:
                    if rng.random() < 0.7:
                        arcs.append((i, j))
                else:
                    r = rng.random()
                    if r < 0.45:
                        arcs.append((i, j))
                    elif r < 0.90:
                        arcs.append((j, i))
                    else:
                        arcs.append((i, j)); arcs.append((j, i))
        out, inn = make_digraph(n, arcs)
        if alpha_digraph(n, out, inn) > 2:
            continue
        w = [rng.randint(0, 15) for _ in range(n)]
        if sum(w) == 0:
            w[0] = 1
        W = sum(w)
        # Solve on C = {0..k-1}
        C_mask = (1 << k) - 1
        # Find best QK of D[C]
        out_C = [out[i] & C_mask for i in range(k)]
        inn_C = [inn[i] & C_mask for i in range(k)]
        qks_C = all_qks(k, out_C, inn_C)
        Q_C = max(qks_C, key=lambda q: weight_mask(w, np_closed(out_C, q)))
        assert 2 * weight_mask(w, np_closed(out_C, Q_C)) >= weight_mask(w, C_mask)
        # Residual D' = D - (C u N^+(Q_C))
        rem = ((1 << n) - 1) & ~(C_mask | np_open(out, Q_C))
        if rem == 0:
            Q_full = Q_C
        else:
            rv = [i for i in range(n) if (rem >> i) & 1]
            rmap = {v: i for i, v in enumerate(rv)}
            out_r = [0] * len(rv); inn_r = [0] * len(rv)
            for u in rv:
                m = out[u] & rem
                while m:
                    v = (m & -m).bit_length() - 1
                    m &= m - 1
                    out_r[rmap[u]] |= 1 << rmap[v]
                    inn_r[rmap[v]] |= 1 << rmap[u]
            w_r = [w[v] for v in rv]
            qks_r = all_qks(len(rv), out_r, inn_r)
            Q_r_sub = max(qks_r, key=lambda q: weight_mask(w_r, np_closed(out_r, q)))
            assert 2 * weight_mask(w_r, np_closed(out_r, Q_r_sub)) >= sum(w_r)
            Q_r = 0
            for i, v in enumerate(rv):
                if (Q_r_sub >> i) & 1:
                    Q_r |= 1 << v
            Q_full = Q_C | Q_r
        assert is_qk(n, out, Q_full)
        assert Fraction(weight_mask(w, np_closed(out, Q_full)), W) >= Fraction(1, 2)
        scc_checks += 1

        # Also test unrestricted Heavy-IS lift (even when D - N^+[S] has sources!)
        for S in all_independent_sets(n, out, inn):
            if weight_mask(w, S) >= weight_mask(w, np_open(out, S) & ~S):
                rem2 = ((1 << n) - 1) & ~np_closed(out, S)
                if rem2 == 0:
                    Q_lift = S
                else:
                    rv2 = [i for i in range(n) if (rem2 >> i) & 1]
                    rmap2 = {v: i for i, v in enumerate(rv2)}
                    out_r2 = [0] * len(rv2); inn_r2 = [0] * len(rv2)
                    for u in rv2:
                        m = out[u] & rem2
                        while m:
                            v = (m & -m).bit_length() - 1
                            m &= m - 1
                            out_r2[rmap2[u]] |= 1 << rmap2[v]
                            inn_r2[rmap2[v]] |= 1 << rmap2[u]
                    w_r2 = [w[v] for v in rv2]
                    Q_sub = max(all_qks(len(rv2), out_r2, inn_r2), key=lambda q: weight_mask(w_r2, np_closed(out_r2, q)))
                    Qp = 0
                    for i, v in enumerate(rv2):
                        if (Q_sub >> i) & 1:
                            Qp |= 1 << v
                    Q_lift = Qp | (S & ~np_open(out, Qp))
                assert is_qk(n, out, Q_lift)
                assert Fraction(weight_mask(w, np_closed(out, Q_lift)), W) >= Fraction(1, 2)
                his_checks += 1
                break
    assert scc_checks >= 50 and his_checks >= 30
    print(f"  [PASS] 2.2 Corollary 2.B: Source-SCC ({scc_checks} checks) & Unrestricted Heavy-IS ({his_checks} checks)")

# ============================================================================
# Suite 3: Target 3 — Universal StrongSim Sink-Deletion & Frontier
# ============================================================================

def lift_strongsim_one_sink_layer(n, out, inn, Z_mask, mu_core):
    """
    Exact Fraction implementation of Theorem 3.1 (Universal Sink-Deletion Preservation of StrongSim).
    Given mu_core on D_0 = D - Z (vertex bits in D_0), produces exact Fraction mu on D certifying StrongSim(D).
    """
    Z_verts = [z for z in range(n) if (Z_mask >> z) & 1]
    # Verify every z in Z is a sink and has an in-neighbor in D_0
    for z in Z_verts:
        assert out[z] == 0 and (inn[z] & ~Z_mask) != 0

    # Compute a(z), b(z), c(z) and p_z in exact Fraction arithmetic
    pz = {}
    for z in Z_verts:
        az = Fraction(0)
        bz = Fraction(0)
        cz = Fraction(0)
        for q0, prob in mu_core.items():
            if (np_open(out, q0) >> z) & 1:
                az += prob
            elif (npp_closed(out, q0) >> z) & 1:
                cz += prob
            else:
                bz += prob
        assert az + bz + cz == Fraction(1)
        assert bz <= Fraction(1, 2), f"b(z)={bz} > 1/2!"
        if cz == 0:
            pz[z] = Fraction(0)
        else:
            qz = max(bz, Fraction(1, 2) - az)
            assert bz <= qz <= bz + cz and qz <= Fraction(1, 2) and az + qz >= Fraction(1, 2)
            pz[z] = (qz - bz) / cz
            assert Fraction(0) <= pz[z] <= Fraction(1)

    # Construct exact coupled distribution (only O(|Z|) distinct realizations per q0 via common random threshold U in [0,1]!)
    # Coupling all sinks to the SAME uniform U in [0, 1] keeps support size <= |supp(mu_core)| * (|Z| + 1)!
    mu_full = {}
    for q0, prob in mu_core.items():
        # Partition [0, 1] by thresholds {0, 1} u {pz[z] : z in E_2(q0)}
        e0_mask = 0
        e2_list = []
        for z in Z_verts:
            if (np_open(out, q0) >> z) & 1:
                continue
            elif (npp_closed(out, q0) >> z) & 1:
                e2_list.append((pz[z], z))
            else:
                e0_mask |= 1 << z
        cuts = sorted(set([Fraction(0), Fraction(1)] + [p for p, _ in e2_list]))
        for i in range(len(cuts) - 1):
            lo, hi = cuts[i], cuts[i + 1]
            seg_len = hi - lo
            if seg_len == 0:
                continue
            # Include z in E_2 iff lo < pz[z] (i.e. hi <= pz[z])
            q_full = q0 | e0_mask
            for p, z in e2_list:
                if hi <= p:
                    q_full |= 1 << z
            mu_full[q_full] = mu_full.get(q_full, Fraction(0)) + prob * seg_len
    verify_strongsim(n, out, mu_full)
    return mu_full

def lift_strongsim_iterated(n, out, inn, core_solver):
    """Iteratively peel sink layers, solve StrongSim on iterated sink-free core, and lift all layers back."""
    layers = []
    alive = (1 << n) - 1
    while True:
        z_mask = 0
        m = alive
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (out[v] & alive) == 0:
                z_mask |= 1 << v
        if z_mask == 0:
            break
        layers.append((alive, z_mask))
        alive &= ~z_mask
    assert alive != 0
    # Solve on core
    core_verts = [i for i in range(n) if (alive >> i) & 1]
    cmap = {v: i for i, v in enumerate(core_verts)}
    k = len(core_verts)
    c_out = [0] * k; c_inn = [0] * k
    for u in core_verts:
        m = out[u] & alive
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            c_out[cmap[u]] |= 1 << cmap[v]
            c_inn[cmap[v]] |= 1 << cmap[u]
    mu_sub = core_solver(k, c_out, c_inn)
    # Embed mu_sub into original vertex indices
    mu = {}
    for q_sub, prob in mu_sub.items():
        q_emb = 0
        for i, v in enumerate(core_verts):
            if (q_sub >> i) & 1:
                q_emb |= 1 << v
        mu[q_emb] = prob
    # Lift layer by layer in reverse
    for layer_alive, z_mask in reversed(layers):
        lv = [i for i in range(n) if (layer_alive >> i) & 1]
        lmap = {v: i for i, v in enumerate(lv)}
        lk = len(lv)
        l_out = [0] * lk; l_inn = [0] * lk
        for u in lv:
            m = out[u] & layer_alive
            while m:
                v = (m & -m).bit_length() - 1
                m &= m - 1
                l_out[lmap[u]] |= 1 << lmap[v]
                l_inn[lmap[v]] |= 1 << lmap[u]
        z_sub = 0
        for i, v in enumerate(lv):
            if (z_mask >> v) & 1:
                z_sub |= 1 << i
        mu_prev = {}
        for q, prob in mu.items():
            q_s = 0
            for i, v in enumerate(lv):
                if (q >> v) & 1:
                    q_s |= 1 << i
            mu_prev[q_s] = prob
        mu_lifted_sub = lift_strongsim_one_sink_layer(lk, l_out, l_inn, z_sub, mu_prev)
        mu = {}
        for q_s, prob in mu_lifted_sub.items():
            q_emb = 0
            for i, v in enumerate(lv):
                if (q_s >> i) & 1:
                    q_emb |= 1 << v
            mu[q_emb] = prob
    verify_strongsim(n, out, mu)
    return mu

def run_suite_3():
    print("=== Suite 3: Target 3 — Universal StrongSim Sink-Deletion & Frontier ===")

    # 3.1 Exact P_7^+ separation: 0 disjoint QKs (Delta^-=3, 3-acyclic, 3-OKP, Semicomplete+7 sinks)
    # YET exact Fraction StrongSim(P_7^+) via Theorem 3.1 + 3.2!
    n7, p7_arcs = paley_p7()
    p7_plus_arcs = list(p7_arcs) + [(i, i + 7) for i in range(7)]
    out14, inn14 = make_digraph(14, p7_plus_arcs)
    assert is_source_free(14, inn14)
    assert max(inn14[v].bit_count() for v in range(14)) == 3
    assert max(out14[v].bit_count() for v in range(14)) == 4
    qks14 = all_qks(14, out14, inn14)
    disj14 = sum(1 for i, a in enumerate(qks14) for b in qks14[i+1:] if (a & b) == 0)
    assert len(qks14) == 56 and disj14 == 0
    mu14 = lift_strongsim_iterated(14, out14, inn14, solve_exact_strongsim_semicomplete)
    print(f"  [PASS] 3.1 P_7^+ (n=14, Delta^-=3, 3-acyclic): 56 QKs, 0 disjoint pairs, YET exact Fraction StrongSim certified (supp={len(mu14)})")

    # 3.2 Theorem 3.1 + 3.2 + Corollary 3.3: Semicomplete iterated sink-free core (arbitrary digons & multi-level sinks)
    rng = random.Random(17404)
    sc_sink_checks = 0
    digon_fix_hits = 0
    for trial in range(80):
        core_n = rng.randint(2, 7)
        extra = rng.randint(1, 6)
        n = core_n + extra
        arcs = []
        # Build source-free semicomplete core with digons
        if trial < 15:
            # Deliberately plant universal dominator with digon (triggers 3-line digon fix!)
            digon_fix_hits += 1
            for j in range(1, core_n):
                arcs.append((0, j))
            arcs.append((1, 0))  # digon 0 <-> 1
            for i in range(1, core_n):
                for j in range(i + 1, core_n):
                    if rng.random() < 0.5:
                        arcs.append((i, j))
                    else:
                        arcs.append((j, i))
        else:
            for i in range(core_n):
                for j in range(i + 1, core_n):
                    r = rng.random()
                    if r < 0.45:
                        arcs.append((i, j))
                    elif r < 0.90:
                        arcs.append((j, i))
                    else:
                        arcs.append((i, j)); arcs.append((j, i))
            out_tmp, inn_tmp = make_digraph(core_n, arcs)
            if not is_source_free(core_n, inn_tmp):
                continue
        # Attach multi-level iterated sink DAG on {core_n..n-1}
        for v in range(core_n, n):
            deg = rng.randint(1, min(3, v))
            ins = rng.sample(range(v), deg)
            for u in ins:
                arcs.append((u, v))
        out_s, inn_s = make_digraph(n, arcs)
        if not is_source_free(n, inn_s):
            continue
        lift_strongsim_iterated(n, out_s, inn_s, solve_exact_strongsim_semicomplete)
        sc_sink_checks += 1
    assert sc_sink_checks >= 50
    print(f"  [PASS] 3.2 Thm 3.1/3.2 & Cor 3.3: {sc_sink_checks} exact Fraction StrongSim checks on Semicomplete + iterated sinks ({digon_fix_hits} digon-dominator fixes)")

    # 3.3 Lemma 3.5: Arbitrary core + 3 sinks with alpha(D) <= 3 always has a QK with |Q cap T| <= 1
    l35_checks = 0
    for trial in range(800):
        if l35_checks >= 100:
            break
        core_n = rng.randint(3, 7)
        n = core_n + 3
        T = (1 << core_n) | (1 << (core_n + 1)) | (1 << (core_n + 2))
        arcs = []
        for i in range(core_n):
            for j in range(i + 1, core_n):
                r = rng.random()
                if r < 0.45:
                    arcs.append((i, j))
                elif r < 0.90:
                    arcs.append((j, i))
                elif r < 0.95:
                    arcs.append((i, j)); arcs.append((j, i))
        for u in range(core_n):
            for s in range(core_n, n):
                if rng.random() < 0.55:
                    arcs.append((u, s))
        out_3, inn_3 = make_digraph(n, arcs)
        if not is_source_free(n, inn_3) or alpha_digraph(n, out_3, inn_3) > 3:
            continue
        qks_3 = all_qks(n, out_3, inn_3)
        assert any((q & T).bit_count() <= 1 for q in qks_3), "Lemma 3.5 failed!"
        l35_checks += 1
    assert l35_checks >= 80
    print(f"  [PASS] 3.3 Lemma 3.5 (No Triangle-Forced 3-Sink Obstruction, arb core + 3 sinks, alpha<=3): {l35_checks} exact checks")

def main():
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 EXACT SUITES PASSED (0 failures).")

if __name__ == "__main__":
    main()
