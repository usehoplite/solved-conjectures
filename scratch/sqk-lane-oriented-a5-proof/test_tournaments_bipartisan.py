import random
from fractions import Fraction

def is_source_free(n, adj):
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True

def two_kings(n, adj, subset_mask):
    kings = 0
    for x in range(n):
        if not ((subset_mask >> x) & 1):
            continue
        out1 = adj[x] & subset_mask
        out2 = out1 | (1 << x)
        tmp = out1
        while tmp:
            lsb = tmp & -tmp
            y = lsb.bit_length() - 1
            out2 |= (adj[y] & subset_mask)
            tmp ^= lsb
        if (out2 & subset_mask) == subset_mask:
            kings |= (1 << x)
    return kings

def compute_K_in(n, adj):
    K_in = 0
    for u in range(n):
        in_u = 0
        for v in range(n):
            if (adj[v] >> u) & 1:
                in_u |= (1 << v)
        if in_u:
            K_in |= two_kings(n, adj, in_u)
    return K_in

# Simple floating-point simplex for max_p min_v p(N^-[v] cap S)
# i.e. maximize t s.t. sum_{x in S} M[v][x] p[x] >= t, sum p[x] = 1, p >= 0
# Equivalently, minimize sum_{x in S} y[x] s.t. sum_{x in S} M[v][x] y[x] >= 1, y >= 0; val = 1 / sum y
def solve_lp_minimax(M):
    # M is m x k matrix with entries in {0, 1}
    # Use dual simplex / multiplicative weights + exact verification or simple two-phase simplex
    # Actually let's write a clean exact-enough float simplex (Bland's rule) for small m, k <= 25
    m = len(M)
    k = len(M[0])
    # Primal: maximize sum_{i=0..m-1} w_i * 0? Wait:
    # Let's solve: maximize sum_{i} u_i s.t. sum_{i} M[i][j] u_i <= 1 for j=0..k-1, u_i >= 0
    # Wait: if sum_i M[i][j] u_i <= 1, then max_j (M^T u)_j <= 1, so max_j (M^T w)_j = 1 / (sum u_i)!
    # Here w_i = u_i / sum u_i is the adversary weight on V(T), and we want to MINIMIZE max_j (M^T w)_j,
    # which is MAXIMIZING sum u_i s.t. M^T u <= 1, u >= 0!
    # That is a standard-form LP with ALL-POSITIVE RHS = 1, so u = 0 is IMMEDIATELY FEASIBLE! No phase 1 needed!
    # Tableau: k constraints, m vars + k slacks, 1 objective row
    # Minimize -sum u_i
    ncols = m + k + 1
    tab = [[0.0] * ncols for _ in range(k + 1)]
    for j in range(k):
        for i in range(m):
            tab[j][i] = float(M[i][j])
        tab[j][m + j] = 1.0
        tab[j][-1] = 1.0
    for i in range(m):
        tab[k][i] = -1.0
    basis = [m + j for j in range(k)]
    for _ in range(500):
        # entering var (Bland)
        ent = -1
        for c in range(m + k):
            if tab[k][c] < -1e-11:
                ent = c
                break
        if ent == -1:
            break
        # leaving var
        lv = -1
        best_ratio = 1e100
        for r in range(k):
            if tab[r][ent] > 1e-11:
                ratio = tab[r][-1] / tab[r][ent]
                if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and basis[r] < basis[lv]):
                    best_ratio = ratio
                    lv = r
        if lv == -1:
            return 0.0, None, None
        piv = tab[lv][ent]
        for c in range(ncols):
            tab[lv][c] /= piv
        for r in range(k + 1):
            if r != lv and abs(tab[r][ent]) > 1e-13:
                f = tab[r][ent]
                for c in range(ncols):
                    tab[r][c] -= f * tab[lv][c]
        basis[lv] = ent
    obj = tab[k][-1] # = sum u_i
    val = 1.0 / obj if obj > 1e-12 else 1.0
    # Dual solution p_j = tab[k][m+j] / obj
    p = [tab[k][m + j] / obj for j in range(k)]
    # Primal solution w_i = u_i / obj
    u = [0.0] * m
    for r in range(k):
        if basis[r] < m:
            u[basis[r]] = tab[r][-1]
    w = [x / obj for x in u]
    return val, w, p

def random_sf_tournament(n, rng):
    while True:
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        if is_source_free(n, adj):
            return adj

# Check B(T) subseteq K_in(T) and val(K_in(T)) >= 1/2
rng = random.Random(123)
min_val = 1.0
min_inst = None
bipartisan_outside_Kin = 0
bipartisan_outside_ex = None
total = 0

for n in range(3, 14):
    trials = 400 if n <= 10 else 150
    for _ in range(trials):
        adj = random_sf_tournament(n, rng)
        total += 1
        K_in = compute_K_in(n, adj)
        K_list = [x for x in range(n) if (K_in >> x) & 1]
        # Matrix M[v][j] = 1 iff x_j in N^-[v] (i.e. x_j == v or x_j -> v)
        M = [[1 if (x == v or ((adj[x] >> v) & 1)) else 0 for x in K_list] for v in range(n)]
        val, w, p = solve_lp_minimax(M)
        if val < min_val:
            min_val = val
            min_inst = (n, adj, K_list, val, w, p)
        # Also compute Bipartisan Set of T: solve on ALL V(T)
        M_all = [[1 if (x == v or ((adj[x] >> v) & 1)) else 0 for x in range(n)] for v in range(n)]
        _, _, p_all = solve_lp_minimax(M_all)
        # Wait: Bipartisan set is p* with sum_{x in N^-(v)} p*(x) >= sum_{x in N^+(v)} p*(x)
        # Note p_all maximizes min_v p(N^-[v]), which on a tournament may differ slightly from Bipartisan set
        # Let's check support of p_all vs K_in
        supp_out = [x for x in range(n) if p_all[x] > 1e-6 and not ((K_in >> x) & 1)]
        if supp_out:
            bipartisan_outside_Kin += 1
            if bipartisan_outside_ex is None:
                bipartisan_outside_ex = (n, adj, K_list, supp_out, p_all)

print(f"Tested {total} random source-free tournaments (n=3..13)")
print(f"Minimum over all T of (min_w max_{{x in K_in(T)}} w(N^+[x])): {min_val:.8f}")
if min_inst:
    n, adj, K_list, val, w, p = min_inst
    print(f"  Achieved at n={n}, |K_in|={len(K_list)}, val={val:.8f}, 1-val={1-val:.8f}")
print(f"Instances where LP-opt p_all support had vertex outside K_in(T): {bipartisan_outside_Kin}")
if bipartisan_outside_ex:
    n, adj, K_list, supp_out, p_all = bipartisan_outside_ex
    print(f"  Example: n={n}, K_in={K_list}, supp_out={supp_out}, p_all={[round(x,4) for x in p_all]}")
