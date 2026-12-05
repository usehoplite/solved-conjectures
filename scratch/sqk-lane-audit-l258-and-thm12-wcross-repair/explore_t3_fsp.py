from fractions import Fraction
import random
from itertools import combinations

# Exact Rational Simplex Solver for FSP:
# Given a list of distributions/QKs, each represented as (cov_vec, exp_size) where
# cov_vec[u] = Pr[u in N^+[Q]] (Fraction), exp_size = E[|Q|] (Fraction).
# Maximize t subject to:
#   sum_j p_j = 1, p_j >= 0
#   sum_j p_j * exp_size_j <= n/2
#   sum_j p_j * cov_vec_j[u] >= t   for all u in 0..n-1
#
# Dual:
# Minimize sum_u w_u * 0 + (n/2) * lam + alpha   (wait: let's write exact dual!)
# Primal: max t
#   s.t.  sum_j p_j = 1                  (dual var alpha, free)
#         sum_j p_j * exp_size_j <= n/2  (dual var lam >= 0)
#         t - sum_j p_j * cov_j[u] <= 0  (dual var w_u >= 0)
# Dual: min alpha + (n/2) * lam
#   s.t.  sum_u w_u = 1, w_u >= 0, lam >= 0
#         alpha + lam * exp_size_j - sum_u w_u * cov_j[u] >= 0  for all j
# i.e. t* = min_{w>=0, sum w=1, lam>=0} max_j (sum_u w_u * cov_j[u] - lam * (exp_size_j - n/2)).

def solve_fsp_exact(n, dists):
    """
    Exact Fraction two-phase simplex for FSP value t* and optimal primal p, dual (w, lam).
    dists: list of (cov_vec [len n of Fraction], exp_size [Fraction]).
    Returns (t_star, p_vec, w_vec, lam) or None if infeasible (no dist has E|Q|<=n/2).
    """
    m = len(dists)
    if m == 0:
        return None
    half_n = Fraction(n, 2)
    # Check feasibility of E|Q| <= n/2
    if min(d[1] for d in dists) > half_n:
        return None

    # Standard form for maximization of t:
    # Variables: p_0..p_{m-1} >= 0, t >= 0 (note t* >= 0 always since cov >= 0),
    #            s_0..s_{n-1} >= 0 (slack for sum p_j cov_j[u] - t - s_u = 0),
    #            s_sz >= 0 (slack for sum p_j sz_j + s_sz = n/2).
    # Constraints (n + 2 rows):
    #   Row 0..n-1:  sum_j cov_j[u] p_j - t - s_u = 0   -> wait: better write -sum cov p + t + s_u = 0!
    #                Wait: with RHS = 0, we can put s_u as basic? No, we want +s_u >= 0, so:
    #                t - sum_j cov_j[u] p_j + s_u = 0 (s_u basic with value 0!)
    #   Row n:       sum_j sz_j p_j + s_sz = n/2
    #   Row n+1:     sum_j p_j = 1
    # Let's use a clean Phase I / Phase II tableau!
    num_p = m
    col_t = m
    col_s = m + 1        # n slacks s_0..s_{n-1}
    col_ssz = m + 1 + n  # 1 slack for size
    col_art = m + 2 + n  # 1 artificial var for sum p_j = 1
    total_vars = m + 3 + n

    # Build tableau: rows 0..n+1, last col is RHS
    rows = n + 2
    T = [[Fraction(0)] * (total_vars + 1) for _ in range(rows + 1)]
    for u in range(n):
        for j in range(m):
            T[u][j] = -dists[j][0][u]
        T[u][col_t] = Fraction(1)
        T[u][col_s + u] = Fraction(1)
        T[u][-1] = Fraction(0)
    for j in range(m):
        T[n][j] = dists[j][1]
    T[n][col_ssz] = Fraction(1)
    T[n][-1] = half_n
    for j in range(m):
        T[n + 1][j] = Fraction(1)
    T[n + 1][col_art] = Fraction(1)
    T[n + 1][-1] = Fraction(1)

    basis = [col_s + u for u in range(n)] + [col_ssz, col_art]

    def pivot(r, c):
        piv = T[r][c]
        row_r = T[r]
        for j in range(len(row_r)):
            row_r[j] /= piv
        for i in range(len(T)):
            if i != r and T[i][c] != 0:
                f = T[i][c]
                row_i = T[i]
                for j in range(len(row_r)):
                    row_i[j] -= f * row_r[j]
        basis[r] = c

    def run_simplex(active_cols):
        # Minimize T[rows][*] (we put -obj in T[rows] so negative reduced cost enters, Bland's rule)
        while True:
            enter = -1
            for c in active_cols:
                if T[rows][c] < 0:
                    enter = c
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(rows):
                if T[i][enter] > 0:
                    ratio = T[i][-1] / T[i][enter]
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return False
            pivot(leave, enter)

    # Phase I: minimize art (T[rows][col_art] = 1, eliminate basis[n+1] = col_art)
    T[rows] = [Fraction(0)] * (total_vars + 1)
    T[rows][col_art] = Fraction(1)
    for j in range(total_vars + 1):
        T[rows][j] -= T[n + 1][j]
    run_simplex(range(total_vars))
    if T[rows][-1] < 0: # wait: min art -> T[rows][-1] = -art_val
        pass
    art_val = -T[rows][-1]
    if art_val != 0:
        return None
    # If col_art still in basis with value 0, pivot it out
    for i in range(rows):
        if basis[i] == col_art:
            for c in range(total_vars - 1):
                if T[i][c] != 0:
                    pivot(i, c)
                    break

    # Phase II: maximize t <=> minimize -t
    T[rows] = [Fraction(0)] * (total_vars + 1)
    T[rows][col_t] = Fraction(-1)
    for i in range(rows):
        c = basis[i]
        if T[rows][c] != 0:
            f = T[rows][c]
            for j in range(total_vars + 1):
                T[rows][j] -= f * T[i][j]
    run_simplex(range(total_vars - 1))

    # Extract primal and dual
    x = [Fraction(0)] * total_vars
    for i in range(rows):
        x[basis[i]] = T[i][-1]
    t_star = x[col_t]
    p_vec = x[:m]
    # Dual values sit in T[rows] at slack columns!
    w_vec = [T[rows][col_s + u] for u in range(n)]
    lam = T[rows][col_ssz]
    # Verify strong duality!
    assert sum(w_vec) == 1 and all(w >= 0 for w in w_vec) and lam >= 0
    max_dual = max(sum(w_vec[u] * dists[j][0][u] for u in range(n)) - lam * (dists[j][1] - half_n) for j in range(m))
    assert max_dual == t_star, f"Dual mismatch: {max_dual} != {t_star}"
    return t_star, p_vec, w_vec, lam

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj

def is_indep_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        if adj[u] & Q: return False
    c1 = set(Q)
    for u in Q: c1 |= adj[u]
    c2 = set(c1)
    for u in c1: c2 |= adj[u]
    return len(c2) == n

def all_indep_qks(n, adj):
    res = []
    for mask in range(1, 1 << n):
        Q = [i for i in range(n) if (mask >> i) & 1]
        if is_indep_qk(n, adj, Q):
            res.append(frozenset(Q))
    return res

def qk_to_dist(n, adj, Q):
    c1 = set(Q)
    for u in Q: c1 |= adj[u]
    return ([Fraction(1) if u in c1 else Fraction(0) for u in range(n)], Fraction(len(Q)))

def nif_peel(n, adj, B):
    rem = set(range(n)) - set(B)
    I, J, W = set(), set(), set()
    while True:
        in_deg = {u: 0 for u in rem}
        for u in rem:
            for v in adj[u]:
                if v in rem: in_deg[v] += 1
        srcs = [u for u in rem if in_deg[u] == 0]
        if not srcs: break
        non_iso = [u for u in srcs if any(v in rem for v in adj[u])]
        if non_iso:
            w = min(non_iso)
            I.add(w)
            out_w = {v for v in adj[w] if v in rem}
            J |= out_w
            rem -= ({w} | out_w)
        else:
            for w in srcs:
                W.add(w); rem.remove(w)
            break
    return I, J, W, rem

def get_fsp_dist_on_sub(n, adj, R):
    """Compute an exact FSP distribution on D[R] (list of (Q_R, prob))."""
    R = sorted(R)
    m = len(R)
    if m == 0:
        return [(frozenset(), Fraction(1))]
    idx = {u: i for i, u in enumerate(R)}
    sub_adj = [set() for _ in range(m)]
    for i, u in enumerate(R):
        for v in adj[u]:
            if v in idx: sub_adj[i].add(idx[v])
    qks = all_indep_qks(m, sub_adj)
    dists = [qk_to_dist(m, sub_adj, q) for q in qks]
    res = solve_fsp_exact(m, dists)
    assert res is not None and res[0] >= Fraction(1, 2)
    t_star, p_vec, _, _ = res
    return [(frozenset(R[i] for i in qks[j]), p_vec[j]) for j in range(len(qks)) if p_vec[j] > 0]

def pure_v_lift_dist(n, adj, radj, v):
    """1-step Pure v-Deletion FSP lift: delete A_v, NIF peel, lift FSP dist on R."""
    Av = {v} | adj[v]
    I, J, W, R = nif_peel(n, adj, Av)
    mu_R = get_fsp_dist_on_sub(n, adj, R)
    cov = [Fraction(0)] * n
    exp_sz = Fraction(0)
    for QR, prob in mu_R:
        Q_base = I | QR
        c1 = set(Q_base)
        for u in Q_base: c1 |= adj[u]
        c2 = set(c1)
        for u in c1: c2 |= adj[u]
        W_bad = {w for w in W if w not in c2}
        if (Q_base & radj[v]) == set():
            # Case 2: add v (v 2-covers all of W!)
            Q = Q_base | {v}
        else:
            # Case 1: v not added, add W_bad
            Q = Q_base | W_bad
        assert is_indep_qk(n, adj, Q)
        c1Q = set(Q)
        for u in Q: c1Q |= adj[u]
        for u in c1Q: cov[u] += prob
        exp_sz += prob * len(Q)
    return (cov, exp_sz)

def seed_Sv_lift_dist(n, adj, radj, v):
    """1-step Seed-S_v FSP lift: put S_v in Q, delete A_v U N^+[S_v], NIF peel, lift FSP dist on R."""
    Av = {v} | adj[v]
    Sv = {x for x in range(n) if x not in Av and radj[x].issubset(Av)}
    B = set(Av) | Sv
    for s in Sv: B |= adj[s]
    I, J, W, R = nif_peel(n, adj, B)
    mu_R = get_fsp_dist_on_sub(n, adj, R)
    cov = [Fraction(0)] * n
    exp_sz = Fraction(0)
    for QR, prob in mu_R:
        Q_base = Sv | I | QR
        if (Q_base & radj[v]) == set():
            Q = Q_base | {v}
        else:
            Q = Q_base
        assert is_indep_qk(n, adj, Q)
        c1Q = set(Q)
        for u in Q: c1Q |= adj[u]
        for u in c1Q: cov[u] += prob
        exp_sz += prob * len(Q)
    return (cov, exp_sz)

# Test on 150 random sink-free SF digraphs (n=4..8) + P_7!
rng = random.Random(260)
pure_fails = []
combo_fails = []

def test_graph_fsp(n, adj, name=""):
    radj = in_adj(n, adj)
    pure_dists = [pure_v_lift_dist(n, adj, radj, v) for v in range(n)]
    seed_dists = [seed_Sv_lift_dist(n, adj, radj, v) for v in range(n)]
    r_pure = solve_fsp_exact(n, pure_dists)
    r_combo = solve_fsp_exact(n, pure_dists + seed_dists)
    if r_pure is None or r_pure[0] < Fraction(1, 2):
        pure_fails.append((name, n, adj, r_pure))
    if r_combo is None or r_combo[0] < Fraction(1, 2):
        combo_fails.append((name, n, adj, r_combo))
    return r_pure, r_combo

# Test P_7
n = 7
adj_P7 = [{(u + d) % 7 for d in (1, 2, 4)} for u in range(7)]
rp, rc = test_graph_fsp(7, adj_P7, "P_7")
print(f"P_7: L-Pure t*={rp[0]}, L-Pure+SeedSv t*={rc[0]}")

# Test 200 random sink-free SF digraphs (oriented and general, n=4..8)
tested = 0
for trial in range(200):
    n = rng.randint(4, 8)
    ori = (trial % 2 == 0)
    adj = [set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i + 1) % n)
    p = rng.uniform(0.1, 0.45)
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p:
                if ori and u in adj[v]:
                    continue
                adj[u].add(v)
    test_graph_fsp(n, adj, f"rand_{trial}")
    tested += 1

print(f"Tested {tested} sink-free SF digraphs (n=4..8):")
print(f"  L-Pure fails: {len(pure_fails)}")
print(f"  L-Pure + Seed-S_v fails: {len(combo_fails)}")
if pure_fails:
    name, n, adj, r = pure_fails[0]
    print(f"  First L-Pure fail: {name} (n={n}), t*={r[0] if r else None}, dual w={r[2] if r else None}, lam={r[3] if r else None}")
    print(f"    adj={[sorted(a) for a in adj]}")
if combo_fails:
    name, n, adj, r = combo_fails[0]
    print(f"  First L-Pure+Seed-S_v fail: {name} (n={n}), t*={r[0] if r else None}, dual w={r[2] if r else None}, lam={r[3] if r else None}")
    print(f"    adj={[sorted(a) for a in adj]}")
