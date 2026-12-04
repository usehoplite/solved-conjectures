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

# Compute true Bipartisan Set p*:
# maximize sum u_i s.t. sum_i (1 + A[i][j]) u_i <= 1, u_i >= 0
# Wait: since A[i][j] in {-1, 0, +1}, M[i][j] = 1 + A[i][j] in {0, 1, 2}!
# Since A is skew-symmetric, minimax value of M = 1 + A is EXACTLY 1!
# So optimal u has sum u_i = 1, and p = u satisfies sum_i (1 + A[i][j]) p_i <= 1 => sum_i A[i][j] p_i <= 0 for all j!
# Wait: A[i][j] = +1 if i->j, -1 if j->i. We want sum_{x -> v} p(x) >= sum_{v -> x} p(x),
# i.e. sum_x A[v][x] p(x) <= 0! So M[i][j] = 1 + A[j][i] = 2 if j->i, 1 if j=i, 0 if i->j!
# Wait: let's check: sum_i M[i][j] p_i = 1 + sum_i A[j][i] p_i <= 1 iff sum_i A[j][i] p_i <= 0 iff p(N^+(j)) <= p(N^-(j))!
def solve_bipartisan(n, adj):
    # M[i][j] = 2 if j->i, 1 if i==j, 0 if i->j
    m = n
    k = n
    ncols = m + k + 1
    tab = [[0.0] * ncols for _ in range(k + 1)]
    for j in range(k):
        for i in range(m):
            if i == j:
                val = 1.0
            elif (adj[j] >> i) & 1:
                val = 2.0
            else:
                val = 0.0
            tab[j][i] = val
        tab[j][m + j] = 1.0
        tab[j][-1] = 1.0
    for i in range(m):
        tab[k][i] = -1.0
    basis = [m + j for j in range(k)]
    for _ in range(500):
        ent = -1
        for c in range(m + k):
            if tab[k][c] < -1e-11:
                ent = c
                break
        if ent == -1:
            break
        lv = -1
        best_ratio = 1e100
        for r in range(k):
            if tab[r][ent] > 1e-11:
                ratio = tab[r][-1] / tab[r][ent]
                if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and basis[r] < basis[lv]):
                    best_ratio = ratio
                    lv = r
        if lv == -1:
            break
        piv = tab[lv][ent]
        for c in range(ncols):
            tab[lv][c] /= piv
        for r in range(k + 1):
            if r != lv and abs(tab[r][ent]) > 1e-13:
                f = tab[r][ent]
                for c in range(ncols):
                    tab[r][c] -= f * tab[lv][c]
        basis[lv] = ent
    obj = tab[k][-1]
    u = [0.0] * m
    for r in range(k):
        if basis[r] < m:
            u[basis[r]] = tab[r][-1]
    p = [x / obj for x in u]
    return p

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

rng = random.Random(777)
bip_out = 0
bip_ex = None
# Also check: what about the Bipartisan Set p_K of T[K_in(T)]? Does p_K(N^-[v]) >= 1/2 for all v in V(T)?
pK_fails = 0
pK_ex = None
total = 0

for n in range(3, 15):
    trials = 500 if n <= 11 else 200
    for _ in range(trials):
        adj = random_sf_tournament(n, rng)
        total += 1
        K_in = compute_K_in(n, adj)
        p = solve_bipartisan(n, adj)
        # verify p is bipartisan
        for v in range(n):
            in_w = sum(p[x] for x in range(n) if (adj[x] >> v) & 1)
            out_w = sum(p[x] for x in range(n) if (adj[v] >> x) & 1)
            assert in_w + 1e-7 >= out_w
        out = [x for x in range(n) if p[x] > 1e-6 and not ((K_in >> x) & 1)]
        if out:
            bip_out += 1
            if bip_ex is None:
                bip_ex = (n, adj, K_in, out, p)
        # Check p_K on T[K_in]
        K_list = [x for x in range(n) if (K_in >> x) & 1]
        k = len(K_list)
        sub_adj = [0] * k
        for i, u in enumerate(K_list):
            for j, v in enumerate(K_list):
                if (adj[u] >> v) & 1:
                    sub_adj[i] |= (1 << j)
        pK = solve_bipartisan(k, sub_adj)
        ok = True
        for v in range(n):
            cov = sum(pK[i] for i, u in enumerate(K_list) if u == v or ((adj[u] >> v) & 1))
            if cov < 0.5 - 1e-7:
                ok = False
                if pK_ex is None:
                    pK_ex = (n, adj, K_list, v, cov, pK)
                break
        if not ok:
            pK_fails += 1

print(f"Tested {total} random source-free tournaments (n=3..14)")
print(f"Bipartisan Set supp(p*) NOT subseteq K_in(T): {bip_out}")
if bip_ex:
    n, adj, K_in, out, p = bip_ex
    print(f"  Example: n={n}, K_in={[x for x in range(n) if (K_in>>x)&1]}, out={out}, p={[round(x,4) for x in p]}")
print(f"Bipartisan Set p_K of T[K_in(T)] fails p_K(N^-[v]) >= 1/2: {pK_fails}")
if pK_ex:
    n, adj, K_list, v, cov, pK = pK_ex
    print(f"  Example: n={n}, K_in={K_list}, v={v}, cov={cov:.6f}")
