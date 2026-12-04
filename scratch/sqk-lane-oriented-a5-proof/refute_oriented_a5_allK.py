from fractions import Fraction

adj0 = [162, 148, 81, 103, 9, 86, 19, 124]
n0 = 8
z0 = 6
K0 = [0, 1, 2, 3, 4, 5, 7]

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

def make_reg_tourney(m):
    a = [0] * m
    half = (m - 1) // 2
    for i in range(m):
        for d in range(1, half + 1):
            a[i] |= (1 << ((i + d) % m))
    return a

def blowup(n0, adj0, sizes):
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
    for _ in range(4000):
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

# Even simpler: check the QUOTIENT LP first!
# If every v in K0 is blown up by m, then for symmetric w (equal weight W[v]/m on each copy of v):
# For x in block v (v in K0), w(N^+[x]) = sum_{u in N^+_{T8}(v)} W[u] + ((m+1)/(2m)) * W[v]!
# Check the EXACT limit as m -> inf (i.e. m=3, 5, 7, 9, 11, inf)!
for m in [1, 3, 5, 7, 9, 11, 1000000]:
    # Solve quotient LP on the 8 blocks!
    # Variables W[0..7] >= 0, constraints for each v in K0:
    # sum_{u != v, v->u} W[u] + ((m+1)/(2m)) W[v] <= 1, maximize sum W[u]
    # val = 1 / (sum W[u])
    k = len(K0)
    ncols = 8 + k + 1
    tab = [[0.0] * ncols for _ in range(k + 1)]
    diag = (m + 1.0) / (2.0 * m)
    for j, v in enumerate(K0):
        for u in range(8):
            if u == v: tab[j][u] = diag
            elif (adj0[v] >> u) & 1: tab[j][u] = 1.0
            else: tab[j][u] = 0.0
        tab[j][8 + j] = 1.0
        tab[j][-1] = 1.0
    for u in range(8): tab[k][u] = -1.0
    basis = [8 + j for j in range(k)]
    for _ in range(500):
        ent = -1
        for c in range(8 + k):
            if tab[k][c] < -1e-11: ent = c; break
        if ent == -1: break
        lv = -1; best_ratio = 1e100
        for r in range(k):
            if tab[r][ent] > 1e-11:
                ratio = tab[r][-1] / tab[r][ent]
                if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and basis[r] < basis[lv]):
                    best_ratio = ratio; lv = r
        piv = tab[lv][ent]
        for c in range(ncols): tab[lv][c] /= piv
        for r in range(k + 1):
            if r != lv and abs(tab[r][ent]) > 1e-13:
                f = tab[r][ent]
                for c in range(ncols): tab[r][c] -= f * tab[lv][c]
        basis[lv] = ent
    obj = tab[k][-1]
    val = 1.0 / obj
    U_sol = [0.0] * 8
    for r in range(k):
        if basis[r] < 8: U_sol[basis[r]] = tab[r][-1] / obj
    print(f"Quotient LP m={m:7d}: max_x w(N^+[x]) = {val:.8f}, A5-pruned = {1-val:.8f}, W={[round(x,4) for x in U_sol]}")
