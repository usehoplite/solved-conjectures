import random
from fractions import Fraction

def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))

def two_kings(n, adj, subset_mask):
    kings = 0
    for x in range(n):
        if not ((subset_mask >> x) & 1): continue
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
            if (adj[v] >> u) & 1: in_u |= (1 << v)
        if in_u: K_in |= two_kings(n, adj, in_u)
    return K_in

def solve_quotient_lp(n0, adj0, K0, m):
    k = len(K0)
    ncols = n0 + k + 1
    tab = [[0.0] * ncols for _ in range(k + 1)]
    diag = (m + 1.0) / (2.0 * m) if m < 10**8 else 0.5
    for j, v in enumerate(K0):
        for u in range(n0):
            if u == v: tab[j][u] = diag
            elif (adj0[v] >> u) & 1: tab[j][u] = 1.0
            else: tab[j][u] = 0.0
        tab[j][n0 + j] = 1.0
        tab[j][-1] = 1.0
    for u in range(n0): tab[k][u] = -1.0
    basis = [n0 + j for j in range(k)]
    for _ in range(800):
        ent = -1
        for c in range(n0 + k):
            if tab[k][c] < -1e-11: ent = c; break
        if ent == -1: break
        lv = -1; best_ratio = 1e100
        for r in range(k):
            if tab[r][ent] > 1e-11:
                ratio = tab[r][-1] / tab[r][ent]
                if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and basis[r] < basis[lv]):
                    best_ratio = ratio; lv = r
        if lv == -1: return 0.0, None
        piv = tab[lv][ent]
        for c in range(ncols): tab[lv][c] /= piv
        for r in range(k + 1):
            if r != lv and abs(tab[r][ent]) > 1e-13:
                f = tab[r][ent]
                for c in range(ncols): tab[r][c] -= f * tab[lv][c]
        basis[lv] = ent
    obj = tab[k][-1]
    val = 1.0 / obj
    W = [0.0] * n0
    for r in range(k):
        if basis[r] < n0: W[basis[r]] = tab[r][-1] / obj
    return val, W

# First check T_8 threshold m
adj0 = [162, 148, 81, 103, 9, 86, 19, 124]
K0 = [0, 1, 2, 3, 4, 5, 7]
for m in range(13, 40, 2):
    val, W = solve_quotient_lp(8, adj0, K0, m)
    if val < 0.5:
        print(f"T_8 first hits < 1/2 at m={m}: val={val:.8f}, A5-pruned={1-val:.8f}, supp_K_size={sum(1 for v in K0 if W[v]>1e-6)}")
        # Total vertices if we only blow up vertices in K0 with W[v]>0!
        supp_k = sum(1 for v in K0 if W[v] > 1e-6)
        print(f"  N = {supp_k * m + (8 - supp_k)} (core) => {2 * (supp_k * m + (8 - supp_k))} vertices in T^+")
        break

# Now scan random base tournaments n0 = 7..11 to find the LOWEST asymptotic limit val(m=inf) and SMALLEST finite N!
rng = random.Random(20261204)
best_lim = 1.0
best_N = 10**9
best_cand = None

for n0 in [7, 8, 9, 10, 11]:
    trials = 4000 if n0 <= 9 else 2500
    for _ in range(trials):
        adj = [0] * n0
        for i in range(n0):
            for j in range(i + 1, n0):
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        if not is_source_free(n0, adj): continue
        K_in = compute_K_in(n0, adj)
        K_list = [x for x in range(n0) if (K_in >> x) & 1]
        if len(K_list) == n0: continue
        val_inf, W_inf = solve_quotient_lp(n0, adj, K_list, 10**9)
        if val_inf < 0.5 - 1e-6:
            # Find smallest odd m giving < 0.5
            for m in range(3, 51, 2):
                vm, Wm = solve_quotient_lp(n0, adj, K_list, m)
                if vm < 0.5 - 1e-7:
                    # Also check blowing up ONLY vertices in K_list with Wm[v] > 1e-6?
                    # Careful: vertices in K_list with Wm[v] == 0 don't need blowup!
                    # Wait: we must make sure for every x in K_list, w(N^+[x]) < 1/2!
                    # If Wm[x] == 0, x's self-weight is 0, so blowing up x doesn't affect x's constraint at all!
                    supp_k = sum(1 for v in K_list if Wm[v] > 1e-6)
                    N = supp_k * m + (n0 - supp_k)
                    if N < best_N or (N == best_N and vm < best_lim):
                        best_N = N
                        best_lim = vm
                        best_cand = (n0, adj, K_list, m, vm, val_inf, Wm, N)
                        print(f"NEW BEST: n0={n0}, |K0|={len(K_list)}, m={m}, supp_k={supp_k}, N={N} (|V(T^+)|={2*N}), "
                              f"val(m)={vm:.8f}, A5={1-vm:.8f}, val(inf)={val_inf:.8f}")
                    break
