from fractions import Fraction

# T10 + blowup [1, 1, 5, 5, 1, 1, 5, 5, 3, 5] -> T32
adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
sizes = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]

def build_T32():
    n = sum(sizes)
    offsets = []
    cur = 0
    for s in sizes:
        offsets.append(cur)
        cur += s
    adj = [0] * n
    for i in range(10):
        for j in range(10):
            if i == j:
                s = sizes[i]
                for a in range(s):
                    for d in range(1, (s - 1) // 2 + 1):
                        b = (a + d) % s
                        adj[offsets[i] + a] |= (1 << (offsets[i] + b))
            elif (adj0[i] >> j) & 1:
                for a in range(sizes[i]):
                    for b in range(sizes[j]):
                        adj[offsets[i] + a] |= (1 << (offsets[j] + b))
    return n, adj, offsets

n32, adj32, off32 = build_T32()
z_idx = off32[4] # vertex 12
print(f"T32 built: n={n32}, z_idx={z_idx}")

# Compute exact Bipartisan / LP weights on T10[K_in] -> T32
# Wait: let's solve the 10-variable rational LP or linear system for T10[K_in] (9 vertices, 0..9 except 4)!
# Wait: in T32, the 31 vertices in K_in are grouped into 9 blocks (sizes 1,1,5,5, 1,5,5,3,5).
# By symmetry of the regular circulant C_s, the optimal weight w32 is constant on each block!
# Let's solve the 9x9 skew-symmetric / minimax system directly with exact Fraction!
# Wait: for a vertex x in block i of size s_i, w(N^+[x]) = (s_i+1)/2 * w_i + sum_{j: i->j} s_j * w_j
# Let W_i = s_i * w_i be the total weight on block i (sum W_i = 1, W_4 = 0).
# Then for x in block i (i != 4):
#   cov(i) = ((s_i + 1) / (2 * s_i)) * W_i + sum_{j != 4, i->j} W_j.
# Let's check which blocks are in the support by solving exact subsets or simplex in pure Python!

def exact_simplex_min_max(M):
    """Solve min t s.t. M @ W <= t * 1, sum W = 1, W >= 0 using exact Fraction simplex."""
    # Standardize: maximize -t, or solve via dual: max v s.t. M^T p >= v * 1, sum p = 1, p >= 0
    # Better: simple exact simplex on (W, t) with m rows, n cols
    m = len(M)
    n = len(M[0])
    # Since t > 0, substitute y_j = W_j / t >= 0: maximize sum y_j s.t. M @ y <= 1, y >= 0!
    # Then t = 1 / (sum y_j), W_j = y_j * t!
    # Tableau: rows 0..m-1 are M y + s = 1, row m is objective -sum y_j = 0
    cols = n + m + 1
    tab = []
    for i in range(m):
        row = [Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if j == i else 0) for j in range(m)] + [Fraction(1)]
        tab.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * (m + 1)
    tab.append(obj)
    basis = list(range(n, n + m))
    while True:
        # Bland's rule: first negative entry in obj
        piv_col = -1
        for j in range(n + m):
            if tab[m][j] < 0:
                piv_col = j
                break
        if piv_col == -1:
            break
        piv_row = -1
        best_ratio = None
        for i in range(m):
            if tab[i][piv_col] > 0:
                ratio = tab[i][n + m] / tab[i][piv_col]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    piv_row = i
        assert piv_row != -1
        # Pivot
        pv = tab[piv_row][piv_col]
        tab[piv_row] = [x / pv for x in tab[piv_row]]
        for i in range(m + 1):
            if i != piv_row and tab[i][piv_col] != 0:
                f = tab[i][piv_col]
                tab[i] = [tab[i][j] - f * tab[piv_row][j] for j in range(cols)]
        basis[piv_row] = piv_col
    y = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            y[basis[i]] = tab[i][n + m]
    sum_y = sum(y)
    t = Fraction(1) / sum_y
    W = [yi * t for yi in y]
    return t, W

# Build 9x10 matrix M (rows = blocks i != 4, cols = all 10 blocks)
rows_idx = [i for i in range(10) if i != 4]
M = []
for i in rows_idx:
    row = []
    for j in range(10):
        if i == j:
            row.append(Fraction(sizes[i] + 1, 2 * sizes[i]))
        elif (adj0[i] >> j) & 1:
            row.append(Fraction(1))
        else:
            row.append(Fraction(0))
    M.append(row)

t_opt, W_opt = exact_simplex_min_max(M)
print(f"Exact LP val_CL1(T32) = {t_opt} = {float(t_opt):.10f}")
assert t_opt == Fraction(441, 884)
print("Block weights W_opt:", [str(x) for x in W_opt])
cov12 = sum(W_opt[j] for j in range(10) if j == 4 or ((adj0[4] >> j) & 1))
print(f"Exact w(N^+[12]) = {cov12} = {float(cov12):.10f}")
assert cov12 == Fraction(149, 221)
