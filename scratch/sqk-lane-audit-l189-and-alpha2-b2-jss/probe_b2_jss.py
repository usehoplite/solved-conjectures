import random
from fractions import Fraction

def kings_and_U(n, adj):
    all_v = (1 << n) - 1
    U = []
    K = []
    for u in range(n):
        r1 = (1 << u) | adj[u]
        r2 = r1
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r2 |= adj[v]
            m ^= lsb
        uncov = all_v ^ r2
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U

def in_masks(n, adj):
    inm = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            inm[v] |= (1 << u)
            m ^= lsb
    return inm

def all_qks_alpha2(n, adj, K, U):
    # For alpha<=2, QKs have size 1 or 2
    qks = []
    for k in K:
        qks.append((1 << k, (1 << k) | adj[k]))
    for a in range(n):
        for b in range(a + 1, n):
            if not ((adj[a] >> b) & 1) and not ((adj[b] >> a) & 1):
                if (U[a] & U[b]) == 0:
                    qks.append(((1 << a) | (1 << b), (1 << a) | (1 << b) | adj[a] | adj[b]))
    return qks

# Fast simplex to maximize t subject to:
# sum_j p_j = 1, p_j >= 0
# for each v: sum_{j: v in N+[Q_j]} p_j >= t
# for each v: sum_{j: v in Q_j} p_j <= 1 - t   (Wait: JSS is >= 1/2 and <= 1/2, so check t >= 1/2!)
# Actually let's maximize t s.t. Pr[v in N+[Q]] >= t and Pr[v not in Q] >= t (equiv to Pr[v in Q] <= 1-t).
# JSS holds iff max t >= 1/2!
# Use two-phase simplex in float (for speed), then verify with Fraction if needed.
def solve_jss_lp_float(n, qks):
    m = len(qks)
    # Maximize t s.t.
    # sum_j p_j = 1
    # for v in 0..n-1: sum_j A[v,j] p_j - t >= 0   (where A[v,j] = 1[v in N+[Q_j]])
    # for v in 0..n-1: sum_j B[v,j] p_j - t >= 0   (where B[v,j] = 1[v not in Q_j])
    # Wait: even simpler, multiplicative weights / Frank-Wolfe? No, simplex with 2n+1 rows and m+1 cols is tiny!
    # Standard form for dual!
    # Dual: minimize y_0 s.t.
    # sum_v a_v + sum_v b_v = 1, a_v, b_v >= 0
    # for each j: sum_v a_v A[v,j] + sum_v b_v B[v,j] <= y_0
    # Even simpler: primal simplex for maximizing t with slack variables!
    # Let's use revised/tableau simplex on primal with p_0..p_{m-1}, t (substitute p_0 = 1 - sum_{j>=1} p_j? No, keep equality).
    # Actually for m <= 60, n <= 10, let's just do standard 2-phase simplex on the dual or primal!
    # Wait: primal has 2n inequality rows + 1 equality row, m+1 vars.
    # Let's do a super clean primal-dual or tableau simplex:
    # Variables: p_0..p_{m-1} >= 0, t >= 0.
    # Constraints:
    # (row 0..2n-1): -sum_j C[r,j] p_j + t <= 0  -> with slack s_r >= 0: -sum_j C[r,j] p_j + t + s_r = 0
    # (row 2n): sum_j p_j = 1  -> initial basic var p_0 = 1, eliminate p_0 from other rows!
    # Wait: if p_0 = 1 - sum_{j>=1} p_j, then p_0 >= 0 is just sum_{j>=1} p_j <= 1!
    # And for each r: t - sum_{j>=1} (C[r,j] - C[r,0]) p_j <= C[r,0]!
    # Since C[r,0] >= 0 for ALL r, setting p_1=..=p_{m-1}=0, t=0 gives ALL slacks >= 0!!
    # ZERO PHASE 1 NEEDED!! That's a 15-line exact simplex!
    rows = 2 * n + 1
    cols = m  # vars: p_1..p_{m-1} (m-1 vars) and t (1 var) -> total m vars!
    # Tableau: rows x (cols + 1), last col is RHS
    tab = [[0.0] * (cols + 1) for _ in range(rows + 1)]
    # row 0..n-1: N+[Q]
    # row n..2n-1: V \ Q
    C0 = [0.0] * (2 * n)
    for v in range(n):
        C0[v] = 1.0 if ((qks[0][1] >> v) & 1) else 0.0
        C0[n + v] = 0.0 if ((qks[0][0] >> v) & 1) else 1.0
    for r in range(2 * n):
        tab[r][cols] = C0[r]
        tab[r][cols - 1] = 1.0  # +t
        for j in range(1, m):
            if r < n:
                cj = 1.0 if ((qks[j][1] >> r) & 1) else 0.0
            else:
                cj = 0.0 if ((qks[j][0] >> (r - n)) & 1) else 1.0
            tab[r][j - 1] = -(cj - C0[r])
    # row 2n: sum_{j>=1} p_j <= 1
    for j in range(1, m):
        tab[2 * n][j - 1] = 1.0
    tab[2 * n][cols] = 1.0
    # objective row (row rows): maximize t -> -t in obj row
    tab[rows][cols - 1] = -1.0

    # Simplex with Bland's rule
    basis = [cols + r for r in range(rows)]
    nonbasis = list(range(cols))
    # Actually full tableau with slacks is easier? No, let's just include slack cols explicitly (rows + cols <= 85, tiny!).
    W = cols + rows
    T = [[0.0] * (W + 1) for _ in range(rows + 1)]
    for r in range(rows):
        for c in range(cols):
            T[r][c] = tab[r][c]
        T[r][cols + r] = 1.0
        T[r][W] = tab[r][cols]
    T[rows][cols - 1] = -1.0
    B = [cols + r for r in range(rows)]
    EPS = 1e-11
    for _ in range(500):
        # entering col: most negative (or Bland)
        ent = -1
        best = -EPS
        for c in range(W):
            if T[rows][c] < best:
                best = T[rows][c]
                ent = c
        if ent == -1:
            break
        # leaving row
        lv = -1
        best_ratio = 1e30
        for r in range(rows):
            if T[r][ent] > EPS:
                ratio = T[r][W] / T[r][ent]
                if ratio < best_ratio - 1e-12:
                    best_ratio = ratio
                    lv = r
        if lv == -1:
            break
        # pivot (lv, ent)
        piv = T[lv][ent]
        row_lv = T[lv]
        for c in range(W + 1):
            row_lv[c] /= piv
        for r in range(rows + 1):
            if r == lv:
                continue
            fac = T[r][ent]
            if abs(fac) > 1e-15:
                row_r = T[r]
                for c in range(W + 1):
                    row_r[c] -= fac * row_lv[c]
        B[lv] = ent
    return T[rows][W]

random.seed(42)
samples = []
for trial in range(300000):
    if len(samples) >= 1000:
        break
    n = random.randint(5, 10)
    k = random.randint(2, n - 2)
    adj = [0] * n
    A = [0] + list(range(2, k + 1))
    Bp = [1] + list(range(k + 1, n))
    for cl in (A, Bp):
        for i in range(len(cl)):
            for j in range(i + 1, len(cl)):
                a, b = cl[i], cl[j]
                r = random.random()
                if r < 0.45: adj[a] |= (1 << b)
                elif r < 0.90: adj[b] |= (1 << a)
                else: adj[a] |= (1 << b); adj[b] |= (1 << a)
    for a in A:
        for b in Bp:
            if a == 0 and b == 1:
                continue
            r = random.random()
            if r < 0.25: adj[a] |= (1 << b)
            elif r < 0.50: adj[b] |= (1 << a)
            elif r < 0.55: adj[a] |= (1 << b); adj[b] |= (1 << a)
    inm = in_masks(n, adj)
    if min(x.bit_count() for x in inm) < 1:
        continue
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if U[v] != 0]
    if len(B) != 2:
        continue
    u1, u2 = B
    if ((adj[u1] >> u2) & 1) or ((adj[u2] >> u1) & 1):
        continue
    Z = U[u1] & U[u2]
    if Z == 0:
        continue
    samples.append((n, adj, K, U, u1, u2, Z))

kings_fail = 0
full_fail = 0
min_kings_t = 1.0
min_full_t = 1.0
kings_fail_ex = None

for idx, (n, adj, K, U, u1, u2, Z) in enumerate(samples):
    qks_k = [(1 << k, (1 << k) | adj[k]) for k in K]
    tk = solve_jss_lp_float(n, qks_k)
    if tk < min_kings_t:
        min_kings_t = tk
    if tk < 0.5 - 1e-7:
        kings_fail += 1
        if kings_fail_ex is None:
            kings_fail_ex = (n, adj, K, U, u1, u2, Z, tk)
    qks_all = all_qks_alpha2(n, adj, K, U)
    ta = solve_jss_lp_float(n, qks_all)
    if ta < min_full_t:
        min_full_t = ta
    if ta < 0.5 - 1e-7:
        full_fail += 1

print(f"Tested {len(samples)} non-adj |B|=2 (Z!=empty) digraphs:")
print(f"  Kings-only JSS fails: {kings_fail} / {len(samples)} (min t = {min_kings_t:.6f})")
print(f"  Full (kings + 2-QKs) JSS fails: {full_fail} / {len(samples)} (min t = {min_full_t:.6f})")
if kings_fail_ex:
    n, adj, K, U, u1, u2, Z, tk = kings_fail_ex
    print(f"  First kings-only fail: n={n}, u1={u1}, u2={u2}, |K|={len(K)}, |Z|={Z.bit_count()}, t_kings={tk:.6f}")
