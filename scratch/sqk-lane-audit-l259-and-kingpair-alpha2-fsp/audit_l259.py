from fractions import Fraction
from itertools import combinations

def bits(mask, n):
    return [i for i in range(n) if (mask >> i) & 1]

def is_oriented(adj):
    n = len(adj)
    for i in range(n):
        if (adj[i] >> i) & 1:
            return False
        for j in range(i + 1, n):
            if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                return False
    return True

def is_sc(adj):
    n = len(adj)
    for s in range(n):
        seen = 1 << s
        stack = [s]
        while stack:
            u = stack.pop()
            m = adj[u] & ~seen
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                seen |= lb
                stack.append(v)
                m ^= lb
        if seen != (1 << n) - 1:
            return False
    return True

def alpha_le_2(adj):
    n = len(adj)
    for a, b, c in combinations(range(n), 3):
        if not (((adj[a] >> b) & 1) or ((adj[b] >> a) & 1) or
                ((adj[a] >> c) & 1) or ((adj[c] >> a) & 1) or
                ((adj[b] >> c) & 1) or ((adj[c] >> b) & 1)):
            return False
    return True

def n_plus_closed(adj, S):
    mask = 0
    for u in S:
        mask |= (1 << u) | adj[u]
    return mask

def n_pp_closed(adj, S):
    n = len(adj)
    m1 = n_plus_closed(adj, S)
    m2 = m1
    for u in bits(m1, n):
        m2 |= adj[u]
    return m2

def all_is(adj):
    n = len(adj)
    res = []
    def bt(idx, cur_list):
        if cur_list:
            res.append(tuple(cur_list))
        for v in range(idx, n):
            ok = True
            for u in cur_list:
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    ok = False
                    break
            if ok:
                bt(v + 1, cur_list + [v])
    bt(0, [])
    return res

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [S for S in all_is(adj) if n_pp_closed(adj, S) == full]

def exact_lp_min_max(rows):
    m = len(rows)
    n = len(rows[0])
    for j in range(n):
        if all(rows[i][j] == 0 for i in range(m)):
            w = [Fraction(0)] * n
            w[j] = Fraction(1)
            mu = [Fraction(1)] + [Fraction(0)] * (m - 1)
            return Fraction(0), w, mu

    num_vars = n + m
    tab = []
    for i in range(m):
        row = [Fraction(rows[i][j]) for j in range(n)] + [Fraction(1 if k == i else 0) for k in range(m)] + [Fraction(1)]
        tab.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = [n + i for i in range(m)]

    while True:
        enter = -1
        for col in range(num_vars):
            if tab[m][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][num_vars] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave:
                f = tab[r][enter]
                if f != 0:
                    tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter

    val = tab[m][num_vars]
    t_opt = Fraction(1) / val
    z = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            z[basis[r]] = tab[r][num_vars]
    w_opt = [zj * t_opt for zj in z]
    y = [tab[m][n + i] for i in range(m)]
    mu_opt = [yi * t_opt for yi in y]

    assert sum(w_opt) == 1 and all(x >= 0 for x in w_opt)
    assert sum(mu_opt) == 1 and all(x >= 0 for x in mu_opt)
    for i in range(m):
        assert sum(rows[i][j] * w_opt[j] for j in range(n)) <= t_opt
    for j in range(n):
        assert sum(mu_opt[i] * rows[i][j] for i in range(m)) >= t_opt
    return t_opt, w_opt, mu_opt

def check_graph(name, adj):
    n = len(adj)
    qks = all_qks(adj)
    cov_rows = []
    phi_rows = []
    for Q in qks:
        m_plus = n_plus_closed(adj, Q)
        q_mask = sum(1 << u for u in Q)
        cov_rows.append([1 if (m_plus >> j) & 1 else 0 for j in range(n)])
        phi_rows.append([(2 if (q_mask >> j) & 1 else (1 if (m_plus >> j) & 1 else 0)) for j in range(n)])
    t_cov, w_cov, _ = exact_lp_min_max(cov_rows)
    t_phi, w_phi, _ = exact_lp_min_max(phi_rows)
    print(f"=== {name} (n={n}) ===")
    print(f"  oriented={is_oriented(adj)}, SC={is_sc(adj)}, alpha<=2={alpha_le_2(adj)}, #QKs={len(qks)}")
    print(f"  QK half-cov LP = {t_cov}, worst w = {[str(x) for x in w_cov]}")
    print(f"  QK Phi (FSP*) LP = {t_phi}, worst w = {[str(x) for x in w_phi]}")

D6 = [14, 20, 8, 2, 45, 1]
D8 = [60, 52, 8, 2, 108, 78, 143, 49]
G9_KR = [384, 260, 264, 258, 161, 193, 145, 270, 112]
W11_both = [240, 512, 304, 0, 165, 139, 0, 262, 1544, 1, 80]

check_graph("D6*", D6)
check_graph("D8", D8)
check_graph("G_9^KR", G9_KR)

w_kr = [Fraction(0), Fraction(7, 31), Fraction(7, 31), Fraction(7, 31),
        Fraction(10, 93), Fraction(10, 93), Fraction(10, 93), Fraction(0), Fraction(0)]
assert sum(w_kr) == 1
iss = all_is(G9_KR)
best_val = max(sum(w_kr[v] for v in bits(n_plus_closed(G9_KR, S), 9)) for S in iss)
max_iss = [S for S in iss if sum(w_kr[v] for v in bits(n_plus_closed(G9_KR, S), 9)) == best_val]
print(f"\nG_9^KR under w_kr: max IS cov = {best_val}, maximizers = {max_iss}")
S = max_iss[0]
U = [v for v in range(9) if not ((n_pp_closed(G9_KR, S) >> v) & 1)]
print(f"  U = {U}")
u_star = U[0]
B = [v for v in range(9) if v != u_star and not ((G9_KR[u_star] >> v) & 1) and not ((G9_KR[v] >> u_star) & 1)]
M = [v for v in range(9) if ((n_pp_closed(G9_KR, S) >> v) & 1) and not ((n_plus_closed(G9_KR, S) >> v) & 1)]
M_minus = [v for v in M if (G9_KR[v] >> u_star) & 1]
print(f"  u*={u_star}, B={B}, M={M}, M^-={M_minus}")
qks_g9 = set(all_qks(G9_KR))
for b in B:
    pair = tuple(sorted((u_star, b)))
    cov = sum(w_kr[v] for v in bits(n_plus_closed(G9_KR, pair), 9))
    print(f"  KR pair {pair}: is_QK={pair in qks_g9}, cov={cov}")
pair14 = (1, 4)
cov14 = sum(w_kr[v] for v in bits(n_plus_closed(G9_KR, pair14), 9))
print(f"  B x M^- pair {pair14}: is_QK={pair14 in qks_g9}, cov={cov14}")

print(f"\n=== W_11^both (n=11) ===")
n = 11
W = list(range(8))
R = [8, 9, 10]
W_mask = sum(1 << v for v in W)
sf_W = all(any((W11_both[u] >> v) & 1 for u in W) for v in W)
print(f"  D[W] source-free: {sf_W}")
for idx, Q in enumerate([(0, 3), (1, 4)]):
    m1 = 0
    for u in Q:
        m1 |= (1 << u) | (W11_both[u] & W_mask)
    m2 = m1
    for u in bits(m1, n):
        m2 |= (W11_both[u] & W_mask)
    is_qk_W = (m2 == W_mask)
    full_m2 = n_pp_closed(W11_both, Q)
    U_Q = [v for v in range(n) if not ((full_m2 >> v) & 1)]
    print(f"  Side {idx} Q={Q}: is_QK_W={is_qk_W}, U_Q={U_Q}")
    for r in U_Q:
        in_W = [v for v in W if (W11_both[v] >> r) & 1]
        out_W = [v for v in W if (W11_both[r] >> v) & 1]
        print(f"    r={r}: in_from_W={in_W}, out_to_W={out_W}")
print("  Arcs in D[W] among {2,5,7}:")
for u in [2, 5, 7]:
    print(f"    {u} -> {[v for v in [2, 5, 7] if (W11_both[u] >> v) & 1]}")
qks_w11 = all_qks(W11_both)
print(f"  (0,2) is QK of W_11^both: {(0, 2) in qks_w11}")
