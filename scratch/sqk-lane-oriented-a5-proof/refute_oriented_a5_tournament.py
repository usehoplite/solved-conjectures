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

def solve_bipartisan(n, adj):
    m = n; k = n; ncols = m + k + 1
    tab = [[0.0] * ncols for _ in range(k + 1)]
    for j in range(k):
        for i in range(m):
            if i == j: val = 1.0
            elif (adj[j] >> i) & 1: val = 2.0
            else: val = 0.0
            tab[j][i] = val
        tab[j][m + j] = 1.0
        tab[j][-1] = 1.0
    for i in range(m): tab[k][i] = -1.0
    basis = [m + j for j in range(k)]
    for _ in range(500):
        ent = -1
        for c in range(m + k):
            if tab[k][c] < -1e-11: ent = c; break
        if ent == -1: break
        lv = -1; best_ratio = 1e100
        for r in range(k):
            if tab[r][ent] > 1e-11:
                ratio = tab[r][-1] / tab[r][ent]
                if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and basis[r] < basis[lv]):
                    best_ratio = ratio; lv = r
        if lv == -1: break
        piv = tab[lv][ent]
        for c in range(ncols): tab[lv][c] /= piv
        for r in range(k + 1):
            if r != lv and abs(tab[r][ent]) > 1e-13:
                f = tab[r][ent]
                for c in range(ncols): tab[r][c] -= f * tab[lv][c]
        basis[lv] = ent
    obj = tab[k][-1]
    u = [0.0] * m
    for r in range(k):
        if basis[r] < m: u[basis[r]] = tab[r][-1]
    return [x / obj for x in u]

def solve_minimax_float(n, adj, K_list):
    m = n; k = len(K_list); ncols = m + k + 1
    tab = [[0.0] * ncols for _ in range(k + 1)]
    for j, x in enumerate(K_list):
        for i in range(m):
            tab[j][i] = 1.0 if (i == x or ((adj[x] >> i) & 1)) else 0.0
        tab[j][m + j] = 1.0
        tab[j][-1] = 1.0
    for i in range(m): tab[k][i] = -1.0
    basis = [m + j for j in range(k)]
    for _ in range(2000):
        ent = -1
        for c in range(m + k):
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
    u = [0.0] * m
    for r in range(k):
        if basis[r] < m: u[basis[r]] = tab[r][-1]
    w = [x / obj for x in u]
    return 1.0 / obj, w

# Step 1: Find a SMALL tournament T_base where some z not in K_in(T_base) has p_K(N^-(z)) < 1/2!
rng = random.Random(777)
found_base = None
for n in range(7, 12):
    for _ in range(3000):
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        if not is_source_free(n, adj): continue
        K_in = compute_K_in(n, adj)
        K_list = [x for x in range(n) if (K_in >> x) & 1]
        if len(K_list) == n: continue
        k = len(K_list)
        sub_adj = [0] * k
        for i, u in enumerate(K_list):
            for j, v in enumerate(K_list):
                if (adj[u] >> v) & 1: sub_adj[i] |= (1 << j)
        pK = solve_bipartisan(k, sub_adj)
        for z in range(n):
            if (K_in >> z) & 1: continue
            cov = sum(pK[i] for i, u in enumerate(K_list) if (adj[u] >> z) & 1)
            if cov < 0.5 - 1e-5:
                found_base = (n, adj, K_list, z, cov, pK)
                break
        if found_base: break
    if found_base: break

assert found_base is not None, "No base tournament found!"
n0, adj0, K0, z0, cov0, pK0 = found_base
print(f"Found base tournament T_{n0}: |K_in|={len(K0)}, z={z0} not in K_in, p_K(N^-(z))={cov0:.6f} < 1/2!")
print(f"  K0 = {K0}")
print(f"  pK0 = {[round(x, 4) for x in pK0]}")
print(f"  adj0 = {adj0}")

# Step 2: Blow up ONLY the vertices in supp(pK0) (or all K0) into C_3 (or C_5(1,2) or Paley_7)!
def make_reg_tourney(m):
    # regular circulant tournament on m (odd): i -> i+1..i+(m-1)//2
    a = [0] * m
    half = (m - 1) // 2
    for i in range(m):
        for d in range(1, half + 1):
            a[i] |= (1 << ((i + d) % m))
    return a

def blowup(n0, adj0, sizes):
    # sizes[v] is odd >= 1
    offsets = []
    cur = 0
    for s in sizes:
        offsets.append(cur)
        cur += s
    N = cur
    adj = [0] * N
    for u in range(n0):
        ru = make_reg_tourney(sizes[u])
        for a in range(sizes[u]):
            for b in range(sizes[u]):
                if (ru[a] >> b) & 1:
                    adj[offsets[u] + a] |= (1 << (offsets[u] + b))
        for v in range(n0):
            if u != v and ((adj0[u] >> v) & 1):
                for a in range(sizes[u]):
                    for b in range(sizes[v]):
                        adj[offsets[u] + a] |= (1 << (offsets[v] + b))
    return N, adj, offsets

supp_K = [K0[i] for i in range(len(K0)) if pK0[i] > 1e-6]
print(f"  supp(pK0) = {supp_K} (size {len(supp_K)})")

for m in [3, 5, 7]:
    sizes = [m if v in supp_K else 1 for v in range(n0)]
    N, adj, offsets = blowup(n0, adj0, sizes)
    assert is_source_free(N, adj)
    K_in = compute_K_in(N, adj)
    K_list = [x for x in range(N) if (K_in >> x) & 1]
    z_new = offsets[z0]
    val, w = solve_minimax_float(N, adj, K_list)
    print(f"Blowup supp(pK0) by C_{m}: N={N}, |K_in|={len(K_list)}, z_new in K_in? {bool((K_in>>z_new)&1)}, "
          f"min_w max_{{x in K_in}} w(N^+[x]) = {val:.8f}, A5-pruned = {1-val:.8f}")
    if val < 0.5 - 1e-7:
        print("  *** BOOM!!! ORIENTED A5-pruned(opt-IS) > 1/2 REFUTED ON A TOURNAMENT-CORE SINK-Q DIGRAPH T^+!! ***")
        break
