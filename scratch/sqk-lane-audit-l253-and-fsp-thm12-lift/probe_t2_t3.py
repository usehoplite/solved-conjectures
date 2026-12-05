from fractions import Fraction
import random
from explore import (
    is_source_free, is_sink_free, is_qk, all_qks,
    induced_subgraph, nif_peel, get_A_S_U, build_lifts_for_pair
)
from test_fsp_mix import check_fsp_exact, simplex_max
from probe_fsp_adv import check_dist_mix_fsp

# ============================================================
# PART 1 (Target 2): Can an ADVERSARIAL valid FSP distribution
# mu_R on each residual R break the all-vertex Thm 1.2 FSP lift?
# ============================================================
def get_adversarial_fsp_dist(n_sub, sub_adj, target_weights):
    """
    Find a valid FSP distribution on sub_adj (E|Q| <= n_sub/2, 1-cov >= 1/2)
    that MINIMIZES sum_{Q} p_Q * target_weights(Q)
    (i.e. maximizes -sum p_Q * target_weights(Q)).
    Uses exact Fraction simplex!
    Actually, since b >= 0 is needed for phase-1-free simplex, let's do a simple
    check: first find ALL extreme FSP distributions? Even simpler: use 2-phase simplex
    OR test vertices by minimizing coverage of a target vertex x* in D!
    """
    pass

def two_phase_simplex_min(c, A_ub, b_ub, A_eq, b_eq):
    """
    Exact Fraction two-phase simplex for:
      minimize c^T x  subject to  A_ub x <= b_ub, A_eq x = b_eq, x >= 0.
    Returns (status, opt_val, x) where status in ('optimal', 'infeasible', 'unbounded').
    """
    k = len(c)
    m_ub = len(b_ub)
    m_eq = len(b_eq)
    # Convert inequalities to equalities with slacks s_0..s_{m_ub-1} >= 0
    # Ensure RHS >= 0 on every row by flipping signs if needed.
    rows = []
    rhs = []
    art_cols = []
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
    for i in range(m_eq):
        row = [Fraction(a) for a in A_eq[i]] + [Fraction(0)] * m_ub
        bval = Fraction(b_eq[i])
        if bval < 0:
            row = [-x for x in row]
            bval = -bval
        rows.append(row)
        rhs.append(bval)

    m = len(rows)
    # Add artificial variable for every row
    tot_cols = n_vars + m
    T = [[Fraction(0)] * (tot_cols + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n_vars):
            T[i][j] = rows[i][j]
        T[i][n_vars + i] = Fraction(1)
        T[i][tot_cols] = rhs[i]
    basis = [n_vars + i for i in range(m)]
    # Phase 1 objective: minimize sum of artificials => maximize -sum(art)
    # Row m stores reduced costs for minimization: c_j - c_B^T B^{-1} A_j
    # For min sum(art): initially c_art = 1, so subtract all m rows from row m.
    for j in range(tot_cols + 1):
        T[m][j] = -sum(T[i][j] for i in range(m))
    for i in range(m):
        T[m][n_vars + i] = Fraction(0)

    def run_simplex(T, basis, num_cols):
        m_rows = len(T) - 1
        while True:
            enter = -1
            for j in range(num_cols):
                if T[m_rows][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return 'optimal'
            leave = -1
            best_r = None
            for i in range(m_rows):
                if T[i][enter] > 0:
                    r = T[i][num_cols] / T[i][enter]
                    if best_r is None or r < best_r or (r == best_r and basis[i] < basis[leave]):
                        best_r = r
                        leave = i
            if leave == -1:
                return 'unbounded'
            piv = T[leave][enter]
            rl = T[leave]
            for j in range(num_cols + 1):
                rl[j] /= piv
            for i in range(m_rows + 1):
                if i != leave and T[i][enter] != 0:
                    f = T[i][enter]
                    ri = T[i]
                    for j in range(num_cols + 1):
                        ri[j] -= f * rl[j]
            basis[leave] = enter

    st = run_simplex(T, basis, tot_cols)
    # Note: T[m][tot_cols] is -(Phase 1 obj)
    if T[m][tot_cols] < 0:
        return 'infeasible', None, None
    # Drive any degenerate artificials out of basis
    for i in range(m):
        if basis[i] >= n_vars:
            # find nonzero non-artificial column
            piv_col = -1
            for j in range(n_vars):
                if T[i][j] != 0:
                    piv_col = j
                    break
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

    # Build Phase 2 tableau (drop artificial columns)
    # Keep only rows whose basis is < n_vars (redundant 0=0 rows dropped)
    keep_rows = [i for i in range(m) if basis[i] < n_vars]
    m2 = len(keep_rows)
    T2 = [[Fraction(0)] * (n_vars + 1) for _ in range(m2 + 1)]
    basis2 = [basis[i] for i in keep_rows]
    for idx, i in enumerate(keep_rows):
        for j in range(n_vars):
            T2[idx][j] = T[i][j]
        T2[idx][n_vars] = T[i][tot_cols]
    # Phase 2 objective: minimize c^T x
    for j in range(k):
        T2[m2][j] = Fraction(c[j])
    for idx in range(m2):
        bcol = basis2[idx]
        if bcol < k and T2[m2][bcol] != 0:
            f = T2[m2][bcol]
            for j in range(n_vars + 1):
                T2[m2][j] -= f * T2[idx][j]

    st2 = run_simplex(T2, basis2, n_vars)
    if st2 != 'optimal':
        return st2, None, None
    x = [Fraction(0)] * k
    for idx in range(m2):
        if basis2[idx] < k:
            x[basis2[idx]] = T2[idx][n_vars]
    return 'optimal', -T2[m2][n_vars], x

# Quick test of adversarial mu_R on a specific target vertex x*!
# For a graph D and target vertex x*, choose for EVERY residual R an FSP dist mu_R
# that MINIMIZES the 1-coverage of x* in the lifted distribution mu_{v,s1}!
def test_adversarial_target(n, adj, x_star):
    in_nb = [{u for u in range(n) if v in adj[u]} for v in range(n)]
    dists = []

    def adv_fsp_on_R(R_verts, qk_cost_fn):
        if not R_verts:
            return {frozenset(): Fraction(1)}
        vl, sub = induced_subgraph(adj, R_verts)
        qks = all_qks(len(vl), sub)
        m_q = len(qks)
        mapped_qks = [frozenset(vl[idx] for idx in q) for q in qks]
        c = [Fraction(qk_cost_fn(mq)) for mq in mapped_qks]
        # Constraints: sum p_i = 1, sum p_i (2|Q_i| - |R|) <= 0, -sum_{cov x} p_i <= -1/2
        A_ub = [[Fraction(2 * len(q) - len(vl)) for q in qks]]
        b_ub = [Fraction(0)]
        covs = []
        for q in qks:
            c1 = set(q)
            for u in q:
                c1.update(sub[u])
            covs.append(c1)
        for x in range(len(vl)):
            A_ub.append([Fraction(-1) if x in covs[i] else Fraction(0) for i in range(m_q)])
            b_ub.append(Fraction(-1, 2))
        A_eq = [[Fraction(1)] * m_q]
        b_eq = [Fraction(1)]
        st, opt, x_sol = two_phase_simplex_min(c, A_ub, b_ub, A_eq, b_eq)
        assert st == 'optimal', f"Subgraph FSP failed: {st}"
        dist = {}
        for i, mq in enumerate(mapped_qks):
            if x_sol[i] > 0:
                dist[mq] = x_sol[i]
        return dist

    def cov_x(Q):
        if x_star in Q:
            return 1
        for u in Q:
            if x_star in adj[u]:
                return 1
        return 0

    for v in range(n):
        Av, Sv, Uv = get_A_S_U(n, adj, v)
        if not Sv:
            R = set(range(n)) - Av
            def cost_fn(qr):
                Q = qr if (qr & in_nb[v]) else (qr | {v})
                return cov_x(Q)
            mu_R = adv_fsp_on_R(R, cost_fn)
            mu_v = {}
            for qr, prob in mu_R.items():
                Q = qr if (qr & in_nb[v]) else (qr | {v})
                mu_v[Q] = mu_v.get(Q, Fraction(0)) + prob
            dists.append(('Sv=0', v, None, mu_v))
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
                mu_R1 = adv_fsp_on_R(R1, lambda q1: cov_x(build_lifts_for_pair(n, adj, v, s1, q1, frozenset())['Q1']))
                mu_R2 = adv_fsp_on_R(R2, lambda q2: cov_x(build_lifts_for_pair(n, adj, v, s1, frozenset(), q2)['Q2']))
                mu_avg = {}
                for q1, p1 in mu_R1.items():
                    Q1 = build_lifts_for_pair(n, adj, v, s1, q1, frozenset())['Q1']
                    mu_avg[Q1] = mu_avg.get(Q1, Fraction(0)) + p1 / 2
                for q2, p2 in mu_R2.items():
                    Q2 = build_lifts_for_pair(n, adj, v, s1, frozenset(), q2)['Q2']
                    mu_avg[Q2] = mu_avg.get(Q2, Fraction(0)) + p2 / 2
                dists.append(('avg', v, s1, mu_avg))
    ok, opt, dual = check_dist_mix_fsp(n, adj, dists)
    return ok, opt, dists

print("=== PART 1: Adversarial mu_R test on 60 sink-free SF digraphs (n=4..7) ===")
rng = random.Random(77)
adv_fails = []
adv_tested = 0
for n in [4, 5, 6, 7]:
    for trial in range(15):
        p = rng.uniform(0.2, 0.5)
        for _ in range(300):
            adj = [[] for _ in range(n)]
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < p:
                        if trial % 2 == 1 and u > v and u in adj[v]:
                            continue
                        adj[u].append(v)
            if is_source_free(n, adj) and is_sink_free(n, adj):
                break
        else:
            continue
        adv_tested += 1
        # Test adversarial x_star = 0 (and 1)
        for xs in range(min(n, 3)):
            ok, opt, _ = test_adversarial_target(n, adj, xs)
            if not ok:
                adv_fails.append((n, xs, opt, adj))
                break

print(f"Adversarial mu_R screen: {len(adv_fails)}/{adv_tested} failures")
if adv_fails:
    print(f"  FIRST ADVERSARIAL FAILURE: n={adv_fails[0][0]}, x*={adv_fails[0][1]}, opt={adv_fails[0][2]}, adj={adv_fails[0][3]}")

# ============================================================
# PART 2 (Target 3): Odd-order S_init(v) <= Z sink-core analysis
# ============================================================
print("\n=== PART 2 (Target 3): Odd-order S_init(v) <= Z sink-core lift comparison ===")
# Construct P_7 + sinks (odd order): e.g. 2 sinks per vertex on 6 vertices + 2 sinks? No, 3 sinks per vertex on 6 vertices + 2 on 1 => 7 + 20 = 27!
# Even smaller: P_7 + 1 sink per vertex (7+7=14 even), or P_7 + 2 sinks on 6 verts + 0 on 1?
# Better: P_7 + 3 sinks on 1 vertex? Let's check when S_init(v) <= Z at EVERY non-sink minimizer!
# Take H = P_7 (n=7). Since S_init^H(v) = empty for EVERY v in P_7, adding ANY sinks Z where each z in Z has N^-(z) <= H
# automatically has S_init^D(v) <= Z for EVERY v in H!
# For instance, attach k sinks to EACH vertex u of P_7 (i.e. N^-(z) = {u} for k sinks per u).
# Wait: if N^-(z) = {u}, then for v with u in N^+(v), z is in S_init(v)!
# On P_7, d^+(v) = 3, so S_init(v) has 3k sinks (plus k sinks in N^+(v) if z in N^+(v)? No, N^-(z)={u}, so z in N^+(v) iff u=v!).
# Let's test k=1 (n=14), and odd-order: attach 1 sink to 6 vertices and 2 sinks to 1 vertex? Wait: 7 + 8 = 15 (odd)!
# Or attach 2 sinks to 6 vertices and 1 sink to 1 vertex => 7 + 13 = 20 (even); attach 2 sinks to all 7 => 21 (odd)!
P7 = [[(i+r)%7 for r in (1,2,4)] for i in range(7)]
for sinks_per_v in [[2,2,2,2,2,2,2], [1,1,1,1,1,1,2], [3,3,3,3,3,3,2]]:
    h = 7
    z = sum(sinks_per_v)
    n = h + z
    adj = [list(a) for a in P7] + [[] for _ in range(z)]
    cur = h
    for u, cnt in enumerate(sinks_per_v):
        for _ in range(cnt):
            adj[u].append(cur)
            cur += 1
    # Check minimizers of f on H
    fvals = {}
    for u in range(h):
        _, S, U = get_A_S_U(n, adj, u)
        fvals[u] = len(S) - len(U)
        assert S <= set(range(h, n)) and U == set()
    vmin = min(range(h), key=lambda u: fvals[u])
    Av, Sv, _ = get_A_S_U(n, adj, vmin)
    # Check H_v = H - N^+_H[v]
    Hv = set(range(h)) - Av
    vh, subh = induced_subgraph(adj, Hv)
    assert is_source_free(len(vh), subh)
    qks_hv = [frozenset(vh[i] for i in q) for q in all_qks(len(vh), subh)]
    small_hv = [q for q in qks_hv if 2*len(q) <= len(Hv)]
    # Lift each small QK of H_v to D:
    best_hv_lift = 999
    in_v = {u for u in range(h) if vmin in adj[u]}
    for q in small_hv:
        Q = q if (q & in_v) else (q | {vmin})
        # add uncovered sinks
        c1 = set(Q)
        for u in Q:
            c1.update(adj[u])
        c2 = set(c1)
        for u in c1:
            c2.update(adj[u])
        unc = [s for s in range(h, n) if s not in c2]
        best_hv_lift = min(best_hv_lift, len(Q) + len(unc))
    print(f"P7 + {sinks_per_v} (n={n}, odd={n%2==1}): min f({vmin})={fvals[vmin]}, |Hv|={len(Hv)}, best Hv-lift |Q|={best_hv_lift} vs n/2={n/2}")
