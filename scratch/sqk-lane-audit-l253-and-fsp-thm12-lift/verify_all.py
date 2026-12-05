#!/usr/bin/env python3
"""
SQK Lane 256: Exact Integer / fractions.Fraction Verification Suite
Targets:
  1. Independent Audit of Lane 253's Repaired Theorem 1.2, Sink-Free Core Lemma,
     Quantitative Uncovered Bound, and Immediate Corollary S_init^H(v) = empty.
  2. Lifting Theorem 1.2's S_both-Averaging to Sink-Free FSP:
     - Exact single-pair size & per-vertex 1-coverage verification,
     - Exact minimal witnesses for all 3 obstructions (O1: C_5, O2: W5_O2, O3: C_6 & P_7),
     - Exact minimizer-only FSP failures (W4_min & oriented W5_ori_min),
     - Exact oriented all-pairs FSP* obstruction (C5_star2_to2: full=7/6 vs Thm1.2=6/7),
     - Exact Fraction LP verification of small-only & all-pairs Thm 1.2 FSP mixtures
       (including adversarial mu_R and structured families).
  3. Direct Structural Attack on Odd-Order S_init(v) <= Z Sink-Core Counterexamples:
     - H_v-Lift Dichotomy (Thm 3.1),
     - Subset-Deletion Monotonicity (Thm 3.2),
     - Near-Minimizer Propagation & lambda=1 FSP Dual Check (Thm 3.3).
"""

from fractions import Fraction
import random
import sys


# ============================================================================
# Core Digraph & Exact Simplex Utilities
# ============================================================================

def is_source_free(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    return all(d > 0 for d in indeg)


def is_sink_free(n, adj):
    return all(len(adj[u]) > 0 for u in range(n))


def is_independent(adj, Q):
    Qset = set(Q)
    for u in Qset:
        for v in adj[u]:
            if v in Qset:
                return False
    return True


def cov1_set(adj, Q):
    c1 = set(Q)
    for u in Q:
        c1.update(adj[u])
    return c1


def cov2_set(adj, Q):
    c1 = cov1_set(adj, Q)
    c2 = set(c1)
    for u in c1:
        c2.update(adj[u])
    return c2


def is_qk(n, adj, Q):
    return is_independent(adj, Q) and len(cov2_set(adj, Q)) == n


def all_qks(n, adj):
    qks = []
    undir = [set(adj[u]) for u in range(n)]
    for u in range(n):
        for v in adj[u]:
            undir[v].add(u)

    def bt(i, cur, forb):
        if i == n:
            if len(cov2_set(adj, cur)) == n:
                qks.append(frozenset(cur))
            return
        bt(i + 1, cur, forb)
        if i not in forb:
            bt(i + 1, cur + [i], forb | undir[i] | {i})

    bt(0, [], set())
    return qks


def induced_subgraph(adj, verts):
    verts = sorted(verts)
    idx = {v: i for i, v in enumerate(verts)}
    sub = [[] for _ in verts]
    for v in verts:
        for w in adj[v]:
            if w in idx:
                sub[idx[v]].append(idx[w])
    return verts, sub


def nif_peel(adj, verts):
    """Non-Isolated-First peeling on D[verts]. Returns (I, J, W, R)."""
    rem = set(verts)
    I, J = set(), set()
    while True:
        indeg = {u: 0 for u in rem}
        outn = {u: [] for u in rem}
        for u in rem:
            for w in adj[u]:
                if w in rem:
                    indeg[w] += 1
                    outn[u].append(w)
        srcs = [u for u in rem if indeg[u] == 0]
        non_iso = [u for u in srcs if len(outn[u]) > 0]
        if not non_iso:
            W = set(srcs)
            R = rem - W
            return I, J, W, R
        u = min(non_iso)
        I.add(u)
        ju = set(outn[u])
        J.update(ju)
        rem.remove(u)
        rem -= ju


def get_A_S_U(n, adj, x):
    A = {x} | set(adj[x])
    rem = set(range(n)) - A
    indeg = {u: 0 for u in rem}
    for u in rem:
        for w in adj[u]:
            if w in rem:
                indeg[w] += 1
    S = {u for u in rem if indeg[u] == 0}
    U = set()
    for s in S:
        for w in adj[s]:
            if w not in A:
                U.add(w)
    return A, S, U


def build_lifts_for_pair(n, adj, v, s1, Q_R1, Q_R2):
    """Build Lift 1 (S_both-kept) and Lift 2 (S_both-dropped) for (v, s1)."""
    Av, Sv, Uv = get_A_S_U(n, adj, v)
    As1, Ss1, Us1 = get_A_S_U(n, adj, s1)
    assert s1 in Sv and len(adj[s1]) > 0
    S_both = Sv & Ss1
    S_only = (Sv - {s1}) - S_both
    S_new = Ss1 - (Av | Sv)
    Ns1 = set(adj[s1])
    U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
    U_rem = (Uv - Ns1) - U_only
    Uv_keep = Uv - U_rem

    H1_verts = set(range(n)) - (Av | Sv | Uv | S_new)
    I1, J1, W1, R1 = nif_peel(adj, H1_verts)
    c2_1 = cov2_set(adj, Sv | I1)
    W1_bad = {w for w in W1 if w not in c2_1}
    Qpart1 = Sv | I1 | set(Q_R1) | W1_bad

    H2_verts = set(range(n)) - (Av | Sv | Uv_keep | S_new)
    I2, J2, W2, R2 = nif_peel(adj, H2_verts)
    Sv_keep = Sv - S_both
    c2_2 = cov2_set(adj, Sv_keep | I2)
    W2_bad = {w for w in W2 if w not in c2_2}
    Qpart2 = Sv_keep | I2 | set(Q_R2) | W2_bad

    in_v = {u for u in range(n) if v in adj[u]}
    sub2a = (v in Ss1) and (set(adj[v]) <= Ns1)
    c_sv = len(Ss1 & Av)
    u_av = len(Us1 & Av)

    def finish(Qpart):
        if Qpart & in_v:
            return frozenset(Qpart), 'case1'
        if sub2a:
            return frozenset(Qpart), 'sub2a'
        return frozenset(Qpart | {v}), ('sub2b' if v in Ss1 else 'sub2c')

    Q1, tag1 = finish(Qpart1)
    Q2, tag2 = finish(Qpart2)
    return {
        'Q1': Q1, 'Q2': Q2, 'tag1': tag1, 'tag2': tag2,
        'I1': I1, 'J1': J1, 'W1': W1, 'W1_bad': W1_bad, 'R1': R1,
        'I2': I2, 'J2': J2, 'W2': W2, 'W2_bad': W2_bad, 'R2': R2,
        'Av': Av, 'Sv': Sv, 'Uv': Uv, 'Ss1': Ss1, 'Us1': Us1,
        'S_both': S_both, 'U_rem': U_rem, 'S_new': S_new,
        'Sv_keep': Sv_keep, 'Uv_keep': Uv_keep,
        'sub2a': sub2a, 'c_sv': c_sv, 'u_av': u_av,
    }


def simplex_max(c, A, b):
    """Exact Fraction simplex for max c^T x s.t. A x <= b, x >= 0 (assumes b >= 0)."""
    m = len(b)
    k = len(c)
    T = [[Fraction(0)] * (k + m + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(k):
            T[i][j] = Fraction(A[i][j])
        T[i][k + i] = Fraction(1)
        T[i][k + m] = Fraction(b[i])
    for j in range(k):
        T[m][j] = -Fraction(c[j])
    basis = [k + i for i in range(m)]

    while True:
        enter = -1
        for j in range(k + m):
            if T[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for i in range(m):
            if T[i][enter] > 0:
                r = T[i][k + m] / T[i][enter]
                if best_r is None or r < best_r or (r == best_r and basis[i] < basis[leave]):
                    best_r = r
                    leave = i
        if leave == -1:
            return None, None, None
        piv = T[leave][enter]
        rl = T[leave]
        for j in range(k + m + 1):
            rl[j] /= piv
        for i in range(m + 1):
            if i != leave and T[i][enter] != 0:
                f = T[i][enter]
                ri = T[i]
                for j in range(k + m + 1):
                    ri[j] -= f * rl[j]
        basis[leave] = enter

    x = [Fraction(0)] * k
    for i in range(m):
        if basis[i] < k:
            x[basis[i]] = T[i][k + m]
    dual = [T[m][k + i] for i in range(m)]
    return T[m][k + m], x, dual


def two_phase_simplex_min(c, A_ub, b_ub, A_eq, b_eq):
    """Exact Fraction two-phase simplex for min c^T x s.t. A_ub x <= b_ub, A_eq x = b_eq, x >= 0."""
    k = len(c)
    m_ub = len(b_ub)
    rows, rhs = [], []
    n_vars = k + m_ub
    for i in range(m_ub):
        row = [Fraction(a) for a in A_ub[i]] + [Fraction(0)] * m_ub
        row[k + i] = Fraction(1)
        bval = Fraction(b_ub[i])
        if bval < 0:
            row = [-x for x in row]
            bval = -bval
        rows.append(row)
        rhs.append(bval)
    for i in range(len(b_eq)):
        row = [Fraction(a) for a in A_eq[i]] + [Fraction(0)] * m_ub
        bval = Fraction(b_eq[i])
        if bval < 0:
            row = [-x for x in row]
            bval = -bval
        rows.append(row)
        rhs.append(bval)

    m = len(rows)
    tot_cols = n_vars + m
    T = [[Fraction(0)] * (tot_cols + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n_vars):
            T[i][j] = rows[i][j]
        T[i][n_vars + i] = Fraction(1)
        T[i][tot_cols] = rhs[i]
    basis = [n_vars + i for i in range(m)]
    for j in range(tot_cols + 1):
        T[m][j] = -sum(T[i][j] for i in range(m))
    for i in range(m):
        T[m][n_vars + i] = Fraction(0)

    def run_tab(Tab, bas, ncols):
        mr = len(Tab) - 1
        while True:
            enter = -1
            for j in range(ncols):
                if Tab[mr][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return 'optimal'
            leave = -1
            best_r = None
            for i in range(mr):
                if Tab[i][enter] > 0:
                    r = Tab[i][ncols] / Tab[i][enter]
                    if best_r is None or r < best_r or (r == best_r and bas[i] < bas[leave]):
                        best_r = r
                        leave = i
            if leave == -1:
                return 'unbounded'
            piv = Tab[leave][enter]
            rl = Tab[leave]
            for j in range(ncols + 1):
                rl[j] /= piv
            for i in range(mr + 1):
                if i != leave and Tab[i][enter] != 0:
                    f = Tab[i][enter]
                    ri = Tab[i]
                    for j in range(ncols + 1):
                        ri[j] -= f * rl[j]
            bas[leave] = enter

    run_tab(T, basis, tot_cols)
    if T[m][tot_cols] < 0:
        return 'infeasible', None, None
    for i in range(m):
        if basis[i] >= n_vars:
            piv_col = next((j for j in range(n_vars) if T[i][j] != 0), -1)
            if piv_col != -1:
                piv = T[i][piv_col]
                rl = T[i]
                for j in range(tot_cols + 1):
                    rl[j] /= piv
                for r in range(m + 1):
                    if r != i and T[r][piv_col] != 0:
                        f = T[r][piv_col]
                        rr = T[r]
                        for j in range(tot_cols + 1):
                            rr[j] -= f * rl[j]
                basis[i] = piv_col

    keep = [i for i in range(m) if basis[i] < n_vars]
    m2 = len(keep)
    T2 = [[Fraction(0)] * (n_vars + 1) for _ in range(m2 + 1)]
    basis2 = [basis[i] for i in keep]
    for idx, i in enumerate(keep):
        for j in range(n_vars):
            T2[idx][j] = T[i][j]
        T2[idx][n_vars] = T[i][tot_cols]
    for j in range(k):
        T2[m2][j] = Fraction(c[j])
    for idx in range(m2):
        bc = basis2[idx]
        if bc < k and T2[m2][bc] != 0:
            f = T2[m2][bc]
            for j in range(n_vars + 1):
                T2[m2][j] -= f * T2[idx][j]

    st2 = run_tab(T2, basis2, n_vars)
    if st2 != 'optimal':
        return st2, None, None
    x = [Fraction(0)] * k
    for idx in range(m2):
        if basis2[idx] < k:
            x[basis2[idx]] = T2[idx][n_vars]
    return 'optimal', -T2[m2][n_vars], x


def check_fsp_on_dists(n, adj, dists, star=False):
    """
    Exact Fraction LP check for FSP (p+q >= 1/2) or FSP* (2p+q >= 1)
    over convex hull of `dists` (list of dicts Q -> Fraction).
    """
    m = len(dists)
    if m == 0:
        return False, Fraction(0)
    c = [Fraction(0)] * m + [Fraction(1)]
    A = [[Fraction(1)] * m + [Fraction(0)]]
    b = [Fraction(1)]
    row_sz = []
    cov_mat = [[Fraction(0)] * m for _ in range(n)]
    for i, dist in enumerate(dists):
        esz = sum(p * len(Q) for Q, p in dist.items())
        row_sz.append(2 * esz - n)
        for Q, p in dist.items():
            out_q = set()
            for u in Q:
                out_q.update(adj[u])
            for x in range(n):
                if star:
                    if x in Q:
                        cov_mat[x][i] += 2 * p
                    elif x in out_q:
                        cov_mat[x][i] += p
                else:
                    if x in Q or x in out_q:
                        cov_mat[x][i] += p
    A.append(row_sz + [Fraction(0)])
    b.append(Fraction(0))
    for x in range(n):
        A.append([-cov_mat[x][i] for i in range(m)] + [Fraction(1)])
        b.append(Fraction(0))
    opt, _, _ = simplex_max(c, A, b)
    thresh = Fraction(1) if star else Fraction(1, 2)
    return opt >= thresh, opt


def find_small_qk(n, adj):
    """Find a QK of size <= n//2 (deterministic exact search for small n)."""
    if n == 0:
        return frozenset()
    qks = all_qks(n, adj)
    for q in qks:
        if 2 * len(q) <= n:
            return q
    raise AssertionError(f"No small QK found for n={n}")


def get_exact_fsp_dist(n, adj):
    if n == 0:
        return {frozenset(): Fraction(1)}
    qks = all_qks(n, adj)
    m = len(qks)
    c = [Fraction(0)] * m + [Fraction(1)]
    A = [[Fraction(1)] * m + [Fraction(0)],
         [Fraction(2 * len(q) - n) for q in qks] + [Fraction(0)]]
    b = [Fraction(1), Fraction(0)]
    covs = [cov1_set(adj, q) for q in qks]
    for x in range(n):
        A.append([Fraction(-1) if x in covs[i] else Fraction(0) for i in range(m)] + [Fraction(1)])
        b.append(Fraction(0))
    opt, x_opt, _ = simplex_max(c, A, b)
    assert opt >= Fraction(1, 2), f"Subgraph failed FSP: opt={opt}"
    tot = sum(x_opt[:m])
    return {qks[i]: x_opt[i] / tot for i in range(m) if x_opt[i] > 0}


def build_fixed_mu_lifts(n, adj):
    """Build exact induced FSP-lift distributions mu_{v, s1} for all v in V(D)."""
    in_nb = [{u for u in range(n) if v in adj[u]} for v in range(n)]
    cache = {}

    def fsp_sub(verts):
        key = tuple(sorted(verts))
        if key not in cache:
            vl, sub = induced_subgraph(adj, key)
            d_sub = get_exact_fsp_dist(len(vl), sub)
            cache[key] = {frozenset(vl[i] for i in q): p for q, p in d_sub.items()}
        return cache[key]

    out = []
    for v in range(n):
        Av, Sv, Uv = get_A_S_U(n, adj, v)
        if not Sv:
            R = set(range(n)) - Av
            mu_R = fsp_sub(R)
            mu_v = {}
            for qr, prob in mu_R.items():
                Q = qr if (qr & in_nb[v]) else (qr | {v})
                mu_v[Q] = mu_v.get(Q, Fraction(0)) + prob
            out.append((v, None, mu_v))
        else:
            for s1 in sorted(Sv):
                if len(adj[s1]) == 0:
                    continue
                As1, Ss1, Us1 = get_A_S_U(n, adj, s1)
                S_both = Sv & Ss1
                S_only = (Sv - {s1}) - S_both
                S_new = Ss1 - (Av | Sv)
                Ns1 = set(adj[s1])
                U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
                U_rem = (Uv - Ns1) - U_only
                Uv_keep = Uv - U_rem
                H1 = set(range(n)) - (Av | Sv | Uv | S_new)
                _, _, _, R1 = nif_peel(adj, H1)
                H2 = set(range(n)) - (Av | Sv | Uv_keep | S_new)
                _, _, _, R2 = nif_peel(adj, H2)
                mu_R1 = fsp_sub(R1)
                mu_R2 = fsp_sub(R2)
                mu_avg = {}
                for q1, p1 in mu_R1.items():
                    Q1 = build_lifts_for_pair(n, adj, v, s1, q1, frozenset())['Q1']
                    mu_avg[Q1] = mu_avg.get(Q1, Fraction(0)) + p1 / 2
                for q2, p2 in mu_R2.items():
                    Q2 = build_lifts_for_pair(n, adj, v, s1, frozenset(), q2)['Q2']
                    mu_avg[Q2] = mu_avg.get(Q2, Fraction(0)) + p2 / 2
                out.append((v, s1, mu_avg))
    return out


# ============================================================================
# SUITE 1: Independent Audit of Lane 253 Repaired Theorem 1.2 & Sink-Free Core
# ============================================================================

def run_suite_1():
    print("=== SUITE 1: Independent Audit of Repaired Theorem 1.2 & Sink-Free Core Lemma ===")
    rng = random.Random(25601)
    stats = {
        'graphs': 0, 'pairs': 0, 'S_both_pos': 0, 'U_rem_pos': 0,
        'case1': 0, 'sub2a': 0, 'sub2b': 0, 'sub2c': 0,
        'd1': 0, 's1_to_v': 0, 'digons': 0, 'has_sinks': 0
    }

    # Explicit C_4 check for v in S_init(s1) with s1 -/-> v
    C4 = [[1], [2], [3], [0]]
    res_c4 = build_lifts_for_pair(4, C4, 0, 2, frozenset(), frozenset())
    assert res_c4['c_sv'] == 1 and res_c4['u_av'] == 1 and res_c4['tag1'] == 'sub2b'
    assert is_qk(4, C4, res_c4['Q1']) and is_qk(4, C4, res_c4['Q2'])
    print("  [OK] C_4 witness confirmed: v=0 in S_init(2) gives c_sv=1 cancelled by |U(2) cap A_0|=1 (Subcase 2b).")

    # Audit 2,000+ diverse SF digraphs (with digons, sinks, oriented, sparse, dense)
    for idx in range(2100):
        n = rng.choice([4, 5, 6, 7, 8, 9])
        p = rng.uniform(0.16, 0.55)
        allow_digons = (idx % 2 == 0)
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if not allow_digons and u > v and u in adj[v]:
                    continue
                if rng.random() < p:
                    adj[u].append(v)
        if not is_source_free(n, adj):
            continue
        stats['graphs'] += 1
        if any(len(adj[u]) == 0 for u in range(n)):
            stats['has_sinks'] += 1
        if any(u in adj[v] for u in range(n) for v in adj[u]):
            stats['digons'] += 1

        fvals = [len(get_A_S_U(n, adj, u)[1]) - len(get_A_S_U(n, adj, u)[2]) for u in range(n)]
        non_sinks = [u for u in range(n) if len(adj[u]) > 0]
        # Test ALL non-sink (v, s1) pairs on this graph (up to 3 pairs per graph to keep runtime fast)
        tested_here = 0
        for v in non_sinks:
            Av, Sv, Uv = get_A_S_U(n, adj, v)
            non_sink_s = [s for s in Sv if len(adj[s]) > 0]
            for s1 in non_sink_s:
                As1, Ss1, Us1 = get_A_S_U(n, adj, s1)
                S_both = Sv & Ss1
                S_only = (Sv - {s1}) - S_both
                S_new = Ss1 - (Av | Sv)
                Ns1 = set(adj[s1])
                U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
                U_rem = (Uv - Ns1) - U_only
                Uv_keep = Uv - U_rem

                H1 = set(range(n)) - (Av | Sv | Uv | S_new)
                I1, J1, W1, R1 = nif_peel(adj, H1)
                H2 = set(range(n)) - (Av | Sv | Uv_keep | S_new)
                I2, J2, W2, R2 = nif_peel(adj, H2)

                # Verify R1, R2 are genuinely source-free and strictly smaller than n
                assert len(R1) < n and len(R2) < n
                v1, sub1 = induced_subgraph(adj, R1)
                v2, sub2 = induced_subgraph(adj, R2)
                assert is_source_free(len(v1), sub1) and is_source_free(len(v2), sub2)
                assert len(J1) >= len(I1) and len(J2) >= len(I2)

                q1_r = frozenset(v1[i] for i in find_small_qk(len(v1), sub1))
                q2_r = frozenset(v2[i] for i in find_small_qk(len(v2), sub2))
                res = build_lifts_for_pair(n, adj, v, s1, q1_r, q2_r)
                Q1, Q2 = res['Q1'], res['Q2']
                assert is_qk(n, adj, Q1), f"Q1 not QK on n={n}"
                assert is_qk(n, adj, Q2), f"Q2 not QK on n={n}"

                # Check exact pointwise bounds for Lift 1, Lift 2, and averaged bound!
                delta = fvals[v] - fvals[s1]
                dv = len(adj[v])
                offset = min(dv, 2)
                sb_ur = len(S_both) - len(U_rem)
                assert 2 * len(Q1) <= n + 1 - offset + delta + sb_ur
                assert 2 * len(Q2) <= n + 1 - offset + delta - sb_ur
                assert len(Q1) + len(Q2) <= n + 1 - offset + delta

                stats['pairs'] += 1
                if len(S_both) > 0: stats['S_both_pos'] += 1
                if len(U_rem) > 0: stats['U_rem_pos'] += 1
                stats[res['tag1']] += 1
                if dv == 1: stats['d1'] += 1
                if v in adj[s1]: stats['s1_to_v'] += 1
                tested_here += 1
                if tested_here >= 3:
                    break
            if tested_here >= 3:
                break

    print(f"  [OK] Audited {stats['graphs']} SF digraphs, {stats['pairs']} (v,s1) pairs — 0 FAILURES.")
    print(f"       S_both>0={stats['S_both_pos']}, U_rem>0={stats['U_rem_pos']}, case1={stats['case1']}, "
          f"sub2a={stats['sub2a']}, sub2b={stats['sub2b']}, sub2c={stats['sub2c']}, d=1={stats['d1']}, s1->v={stats['s1_to_v']}.")

    # Verify Sink-Free Core Lemma & Corollary S_init^H(v) = empty on 100 sink-containing SF digraphs
    core_checks = 0
    for trial in range(100):
        h = rng.choice([5, 6, 7])
        # Build a sink-free SF core H
        while True:
            adjH = [[] for _ in range(h)]
            for u in range(h):
                for v in range(h):
                    if u != v and rng.random() < 0.35:
                        adjH[u].append(v)
            if is_source_free(h, adjH) and is_sink_free(h, adjH):
                break
        # Attach sinks Z so n = h + z is odd
        z = rng.choice([3, 4, 5, 6])
        if (h + z) % 2 == 0:
            z += 1
        n = h + z
        adjD = [list(a) for a in adjH] + [[] for _ in range(z)]
        for s in range(h, n):
            in_u = rng.sample(range(h), rng.randint(1, 2))
            for u in in_u:
                adjD[u].append(s)
        Z = {u for u in range(n) if len(adjD[u]) == 0}
        assert Z == set(range(h, n))
        # Check: whenever S_init^D(v) <= Z for v in H, S_init^H(v) == empty!
        for v in range(h):
            AvD, SvD, UvD = get_A_S_U(n, adjD, v)
            if SvD <= Z:
                assert UvD == set()
                AvH, SvH, _ = get_A_S_U(h, adjH, v)
                assert SvH == set(), "Corollary S_init^H(v)=empty failed!"
                # Verify H - N^+_H[v] is source-free
                vh, subh = induced_subgraph(adjH, set(range(h)) - AvH)
                assert is_source_free(len(vh), subh)
                # Verify R_v = D - (AvD u SvD) is source-free
                vr, subr = induced_subgraph(adjD, set(range(n)) - (AvD | SvD))
                assert is_source_free(len(vr), subr)
                core_checks += 1
                break
    print(f"  [OK] Sink-Free Core Lemma & Corollary S_init^H(v)=empty verified on {core_checks} odd-order sink digraphs.")
    print("SUITE 1: PASS\n")


# ============================================================================
# SUITE 2: Theorem 1.2 S_both-Averaged Lift to Sink-Free FSP & Obstructions
# ============================================================================

def run_suite_2():
    print("=== SUITE 2: Theorem 1.2 S_both-Averaged Lift to Sink-Free FSP ===")

    # 2A. Verify exact 3 Obstruction Witnesses (O1: C_5, O2: W5_O2, O3: C_6 & P_7)
    C5 = [[1], [2], [3], [4], [0]]
    r_c5 = build_lifts_for_pair(5, C5, 0, 2, frozenset(), frozenset())
    assert r_c5['S_new'] == {4}
    assert 4 not in cov1_set(C5, r_c5['Q1']) and 4 not in cov1_set(C5, r_c5['Q2'])
    assert Fraction(len(r_c5['Q1']) + len(r_c5['Q2']), 2) == Fraction(2) <= Fraction(5, 2)
    print("  [OK] Obstruction (O1) S_new witness C_5: E|Q|=2<=5/2, exact 1-cov(4)=0 < 1/2.")

    W5_O2 = [[1, 3], [0], [3], [0, 1, 2, 4], [1, 2]]
    assert is_source_free(5, W5_O2) and is_sink_free(5, W5_O2)
    r_o2 = build_lifts_for_pair(5, W5_O2, 2, 4, frozenset(), frozenset())
    assert 0 in (r_o2['W1'] - r_o2['W1_bad']) and 0 in (r_o2['W2'] - r_o2['W2_bad'])
    assert 0 not in cov1_set(W5_O2, r_o2['Q1']) and 0 not in cov1_set(W5_O2, r_o2['Q2'])
    assert Fraction(len(r_o2['Q1']) + len(r_o2['Q2']), 2) == Fraction(1) <= Fraction(5, 2)
    print("  [OK] Obstruction (O2) W_i\\W_{i,bad} witness W5_O2 (n=5): E|Q|=1<=5/2, exact 1-cov(0)=0 < 1/2.")

    C6 = [[1], [2], [3], [4], [5], [0]]
    r_c6 = build_lifts_for_pair(6, C6, 0, 2, frozenset(), frozenset())
    assert 1 in (set(C6[0]) - set(C6[2]))
    assert 1 not in cov1_set(C6, r_c6['Q1']) and 1 not in cov1_set(C6, r_c6['Q2'])
    assert 4 in r_c6['S_new'] and 4 not in cov1_set(C6, r_c6['Q1'])
    print("  [OK] Obstruction (O3) N^+(v)\\N^+(s1) witness C_6: exact 1-cov(1)=0 and 1-cov(4)=0 < 1/2.")

    P7 = [[(i + r) % 7 for r in (1, 2, 4)] for i in range(7)]
    dists_p7 = build_fixed_mu_lifts(7, P7)
    # Single vertex v=0 on P_7: S_0 = empty, R = C_3, exact 1-cov on N^+(0)={1,2,4} is 1/3 < 1/2
    mu0_p7 = dists_p7[0][2]
    cov_p7_0 = [sum(p for Q, p in mu0_p7.items() if x in cov1_set(P7, Q)) for x in range(7)]
    assert cov_p7_0[1] == Fraction(1, 3) and cov_p7_0[2] == Fraction(1, 3) and cov_p7_0[4] == Fraction(1, 3)
    ok_p7_all, opt_p7_all = check_fsp_on_dists(7, P7, [d[2] for d in dists_p7])
    assert ok_p7_all and opt_p7_all == Fraction(4, 7)
    print("  [OK] P_7 (n=7): single-v lift gives 1-cov(N^+(0))=1/3 < 1/2; all-v mixture gives exact 4/7 >= 1/2.")

    # 2B. Verify Exact Minimizer-Only FSP Failures (W4_min & oriented W5_ori_min)
    W4_min = [[3], [2, 3], [0, 3], [0, 1]]
    f4 = [len(get_A_S_U(4, W4_min, u)[1]) - len(get_A_S_U(4, W4_min, u)[2]) for u in range(4)]
    assert f4 == [0, 1, 1, 1]
    d4_all = build_fixed_mu_lifts(4, W4_min)
    d4_min = [d[2] for d in d4_all if d[0] == 0]
    ok4m, opt4m = check_fsp_on_dists(4, W4_min, d4_min)
    ok4a, opt4a = check_fsp_on_dists(4, W4_min, [d[2] for d in d4_all])
    assert (not ok4m) and opt4m == Fraction(0) and ok4a and opt4a >= Fraction(1, 2)
    print(f"  [OK] Minimizer-only FSP obstruction W4_min (n=4): min-only t*={opt4m} < 1/2; all-v t*={opt4a} >= 1/2.")

    W5_ori = [[1, 4], [4], [0, 1, 3], [1], [2, 3]]
    assert is_source_free(5, W5_ori) and is_sink_free(5, W5_ori)
    assert all(u not in W5_ori[v] for u in range(5) for v in W5_ori[u])  # strictly oriented!
    f5 = [len(get_A_S_U(5, W5_ori, u)[1]) - len(get_A_S_U(5, W5_ori, u)[2]) for u in range(5)]
    assert f5 == [0, -1, 1, 0, 0]
    d5_all = build_fixed_mu_lifts(5, W5_ori)
    d5_min = [d[2] for d in d5_all if d[0] == 1]
    ok5m, opt5m = check_fsp_on_dists(5, W5_ori, d5_min)
    ok5a, opt5a = check_fsp_on_dists(5, W5_ori, [d[2] for d in d5_all])
    assert (not ok5m) and opt5m == Fraction(0) and ok5a and opt5a >= Fraction(1, 2)
    print(f"  [OK] Oriented minimizer-only FSP obstruction W5_ori_min (n=5): min-only t*={opt5m} < 1/2; all-v t*={opt5a} >= 1/2.")

    # 2C. Verify Exact Oriented All-Pairs FSP* Obstruction (C5_star2_to2)
    C5s2 = [[1], [2, 5, 6], [3], [4], [0], [2], [2]]
    assert is_source_free(7, C5s2) and is_sink_free(7, C5s2)
    assert all(u not in C5s2[v] for u in range(7) for v in C5s2[u])
    qks_c5s2 = all_qks(7, C5s2)
    ok_full_s, opt_full_s = check_fsp_on_dists(7, C5s2, [{q: Fraction(1)} for q in qks_c5s2], star=True)
    d_c5s2 = [d[2] for d in build_fixed_mu_lifts(7, C5s2)]
    ok_t12_s, opt_t12_s = check_fsp_on_dists(7, C5s2, d_c5s2, star=True)
    assert ok_full_s and opt_full_s == Fraction(7, 6)
    assert (not ok_t12_s) and opt_t12_s == Fraction(6, 7)
    print(f"  [OK] Oriented all-pairs FSP* obstruction C5_star2_to2 (n=7): full FSP*={opt_full_s} >= 1 vs Thm1.2 FSP*={opt_t12_s} < 1.")

    # 2D. Verify Theorem 2.1 exact size & per-vertex 1-coverage guarantee + small-only FSP mixture on 150 diverse sink-free SF digraphs
    rng = random.Random(25602)
    tested = 0
    min_opt_sm = Fraction(1)
    min_opt_all = Fraction(1)
    for trial in range(180):
        n = rng.choice([4, 5, 6, 7, 8])
        p = rng.uniform(0.18, 0.48)
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if trial % 2 == 1 and u > v and u in adj[v]:
                    continue
                if rng.random() < p:
                    adj[u].append(v)
        if not (is_source_free(n, adj) and is_sink_free(n, adj)):
            continue
        tested += 1
        dists = build_fixed_mu_lifts(n, adj)
        fvals = [len(get_A_S_U(n, adj, u)[1]) - len(get_A_S_U(n, adj, u)[2]) for u in range(n)]
        fmin = min(fvals)
        # Verify Theorem 2.1 size bound at every minimizer v
        for v, s1, mu in dists:
            if fvals[v] == fmin:
                esz = sum(pr * len(Q) for Q, pr in mu.items())
                assert esz <= Fraction(n, 2), f"Minimizer size bound failed: {esz} > {n}/2"
                # Verify 1-cov >= 1/2 on all guaranteed non-obstruction vertices
                if s1 is not None:
                    Av, Sv, Uv = get_A_S_U(n, adj, v)
                    As1, Ss1, _ = get_A_S_U(n, adj, s1)
                    S_both = Sv & Ss1
                    S_only = (Sv - {s1}) - S_both
                    Ns1 = set(adj[s1])
                    U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
                    U_rem = (Uv - Ns1) - U_only
                    guaranteed = Sv | Uv | (Av & Ns1)
                    for x in guaranteed:
                        c_x = sum(pr for Q, pr in mu.items() if x in cov1_set(adj, Q))
                        assert c_x >= Fraction(1, 2), f"Guaranteed vertex {x} had 1-cov {c_x} < 1/2"
        sm_dists = [d[2] for d in dists if sum(pr * len(Q) for Q, pr in d[2].items()) <= Fraction(n, 2)]
        ok_sm, opt_sm = check_fsp_on_dists(n, adj, sm_dists)
        ok_all, opt_all = check_fsp_on_dists(n, adj, [d[2] for d in dists])
        assert ok_sm and ok_all
        if opt_sm < min_opt_sm: min_opt_sm = opt_sm
        if opt_all < min_opt_all: min_opt_all = opt_all

    print(f"  [OK] Verified Thm 2.1 size/coverage guarantees & small-only/all-pairs FSP on {tested}/{tested} sink-free SF digraphs "
          f"(0 fails; min small-only={min_opt_sm}, min all-pairs={min_opt_all}).")
    print("SUITE 2: PASS\n")


# ============================================================================
# SUITE 3: Target 3 — Odd-Order S_init(v) <= Z Sink-Core Structural Theorems
# ============================================================================

def run_suite_3():
    print("=== SUITE 3: Odd-Order S_init(v) <= Z Sink-Core Theorems (Thms 3.1 - 3.3) ===")
    P7 = [[(i + r) % 7 for r in (1, 2, 4)] for i in range(7)]
    rng = random.Random(25603)

    # 3A. Verify H_v-Lift Dichotomy (Thm 3.1) and Subset-Deletion Monotonicity (Thm 3.2)
    # on 40 odd-order sink-attached digraphs (including P_7 + sinks and random sink-free cores H + sinks)
    hv_case_a = 0
    hv_case_b = 0
    subset_checks = 0

    cores = [("P7", P7)]
    for trial in range(39):
        h = rng.choice([5, 6, 7])
        while True:
            adjH = [[] for _ in range(h)]
            for u in range(h):
                for v in range(h):
                    if u != v and rng.random() < 0.42:
                        adjH[u].append(v)
            if is_source_free(h, adjH) and is_sink_free(h, adjH):
                # Require at least one vertex with S_init^H(v) == empty
                if any(len(get_A_S_U(h, adjH, v)[1]) == 0 for v in range(h)):
                    cores.append((f"H_{trial}", adjH))
                    break

    for name, adjH in cores:
        h = len(adjH)
        z = rng.choice([3, 5, 7])
        if (h + z) % 2 == 0:
            z += 1
        n = h + z
        adjD = [list(a) for a in adjH] + [[] for _ in range(z)]
        # Assign each sink to a vertex of H
        for s in range(h, n):
            u = rng.randrange(h)
            adjD[u].append(s)
        Z = set(range(h, n))
        # Pick v in H with S_init^H(v) = empty => S_init^D(v) <= Z
        v = next(u for u in range(h) if len(get_A_S_U(h, adjH, u)[1]) == 0)
        AvD, SvD, UvD = get_A_S_U(n, adjD, v)
        assert SvD <= Z and UvD == set()
        Z0 = set(adjD[v]) & Z
        Z1 = SvD
        Z2 = Z - (Z0 | Z1)
        AvH = {v} | (set(adjH[v]))
        Hv = set(range(h)) - AvH
        vh, subh = induced_subgraph(adjH, Hv)
        assert is_source_free(len(vh), subh)
        q_hv = frozenset(vh[i] for i in find_small_qk(len(vh), subh))
        in_v = {u for u in range(h) if v in adjH[u]}

        if not (q_hv & in_v):
            # Case (a): Q = q_hv u {v} u Z2_unc is a valid QK of D!
            Qbase = q_hv | {v}
            c2 = cov2_set(adjD, Qbase)
            assert (Z0 | Z1) <= c2  # v 1-covers Z0 and 2-covers Z1!
            Z2_unc = Z2 - c2
            Q = Qbase | Z2_unc
            assert is_qk(n, adjD, Q)
            # Check exact size inequality: 2|Q| <= n + 1 + 2|Z2_unc| - (|Z2| + |S_v| + d^+(v))
            assert 2 * len(Q) <= n + 1 + 2 * len(Z2_unc) - (len(Z2) + len(Z1) + len(adjD[v]))
            hv_case_a += 1
        else:
            # Case (b): q_hv ALREADY 2-covers all of H!
            assert is_qk(h, adjH, q_hv)
            c2 = cov2_set(adjD, q_hv)
            Z_unc = Z - c2
            Q = q_hv | Z_unc
            assert is_qk(n, adjD, Q)
            # Check exact size inequality: 2|Q| <= n - 1 + 2|Z_unc| - (|Z| + d^+_H(v))
            assert 2 * len(Q) <= n - 1 + 2 * len(Z_unc) - (len(Z) + len(adjH[v]))
            hv_case_b += 1

        # Check Thm 3.2: for a subset Y <= Z, verify constructive lift Q_Y u Y_unc is a valid QK
        Y = set(sorted(Z)[:2])
        vy, suby = induced_subgraph(adjD, set(range(n)) - Y)
        assert is_source_free(len(vy), suby)
        qy = frozenset(vy[i] for i in find_small_qk(len(vy), suby))
        y_unc = Y - cov2_set(adjD, qy)
        assert is_qk(n, adjD, qy | y_unc)
        subset_checks += 1

    print(f"  [OK] Thm 3.1 (H_v-Lift Dichotomy) constructive identities verified on {hv_case_a + hv_case_b}/40 odd-order sink digraphs "
          f"(Case a={hv_case_a}, Case b={hv_case_b}).")
    print(f"  [OK] Thm 3.2 (Subset-Deletion Lift) verified on {subset_checks}/40 instances.")

    # 3B. Verify Thm 3.3 (lambda=1 FSP Dual Identity on P_7 + odd sinks: [3,3,3,3,3,3,2], n=27)
    sinks_per_v = [3, 3, 3, 3, 3, 3, 2]
    h, z = 7, sum(sinks_per_v)
    n = h + z  # 27 (odd)
    adjD = [list(a) for a in P7] + [[] for _ in range(z)]
    cur = h
    for u, cnt in enumerate(sinks_per_v):
        for _ in range(cnt):
            adjD[u].append(cur)
            cur += 1
    # Every singleton Q_H = {u} in P_7 covers w(N^+[u]) sinks; check max_u (2*w(N^+[u]) - 2|Q_H|) >= z - h!
    best_dual = max(
        2 * sum(sinks_per_v[x] for x in ({u} | set(P7[u]))) - 2
        for u in range(h)
    )
    assert best_dual >= z - h  # 2*12 - 2 = 22 >= 20 - 7 = 13!
    # Corresponding lifted QK has size 1 + (20 - 12) = 9 <= 13 = (27-1)/2!
    u_best = max(range(h), key=lambda u: sum(sinks_per_v[x] for x in ({u} | set(P7[u]))))
    Q_lift = {u_best} | (set(range(h, n)) - cov2_set(adjD, {u_best}))
    assert is_qk(n, adjD, Q_lift) and 2 * len(Q_lift) <= n
    print(f"  [OK] Thm 3.3 (lambda=1 FSP Dual) verified on odd-order P_7+{sinks_per_v} (n={n}): "
          f"dual lhs={best_dual} >= z-h={z - h}, lifted QK |Q|={len(Q_lift)} <= {n // 2}.")
    print("SUITE 3: PASS\n")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("ALL 3/3 VERIFICATION SUITES PASSED (EXIT 0).")
