from fractions import Fraction
import random

def make_paley(p):
    qr = {(x * x) % p for x in range(1, p)}
    out = [0] * p
    for u in range(p):
        for d in qr:
            out[u] |= (1 << ((u + d) % p))
    return out

def make_plus(m, out_H):
    n = 2 * m
    out = [0] * n
    for u in range(m):
        out[u] = out_H[u] | (1 << (m + u))
    return n, out

def all_qks(n, out):
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    undir = [out[u] | in_adj[u] for u in range(n)]
    full = (1 << n) - 1

    def npp(S):
        r1 = S
        t = S
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            r1 |= out[u]
        r2 = r1
        t = r1
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            r2 |= out[u]
        return r2

    qks = []
    def dfs(idx, cur, forb):
        if idx == n:
            if cur and npp(cur) == full:
                qks.append(cur)
            return
        if not ((forb >> idx) & 1):
            dfs(idx + 1, cur | (1 << idx), forb | undir[idx])
        dfs(idx + 1, cur, forb)
    dfs(0, 0, 0)
    return qks

def run_scarf_exact(m, qks, pref_rank):
    """Exact Fraction Scarf pivoting solver."""
    N = len(qks)
    total_cols = m + N
    B = list(range(m))
    in_B = [i < m for i in range(total_cols)]
    Binv = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]

    O = list(range(m))
    in_O = [1 <= i < m for i in range(total_cols)]
    j_star = max((j for j in range(total_cols) if not in_O[j]), key=lambda j: pref_rank[0][j])
    O[0] = j_star
    in_O[j_star] = True

    row_min_col = [min(O, key=lambda col: pref_rank[i][col]) for i in range(m)]
    enter_col = j_star
    pivots = 0

    while True:
        pivots += 1
        if enter_col < m:
            d = [Binv[i][enter_col] for i in range(m)]
        else:
            mask = qks[enter_col - m]
            rows = [r for r in range(m) if (mask >> r) & 1]
            d = [sum(Binv[i][r] for r in rows) for i in range(m)]
        xB = [sum(Binv[i]) for i in range(m)]

        leave_pos = None
        best_key = None
        for i in range(m):
            if d[i] > 0:
                key = (xB[i] / d[i],) + tuple(Binv[i][c] / d[i] for c in range(m))
                if best_key is None or key < best_key:
                    best_key = key
                    leave_pos = i
        assert leave_pos is not None
        leave_col = B[leave_pos]
        B[leave_pos] = enter_col
        in_B[leave_col] = False
        in_B[enter_col] = True

        piv = d[leave_pos]
        Binv[leave_pos] = [v / piv for v in Binv[leave_pos]]
        for i in range(m):
            if i == leave_pos or d[i] == 0:
                continue
            f = d[i]
            Binv[i] = [Binv[i][c] - f * Binv[leave_pos][c] for c in range(m)]

        if not in_O[leave_col]:
            break

        in_O[leave_col] = False
        pos_in_O = O.index(leave_col)
        i_r = row_min_col.index(leave_col)
        u = min((O[t] for t in range(m) if t != pos_in_O), key=lambda col: pref_rank[i_r][col])
        i_u = next(i for i in range(m) if i != i_r and row_min_col[i] == u)
        min_excl = [pref_rank[i][u] if i == i_r else pref_rank[i][row_min_col[i]] for i in range(m)]

        j_new = None
        best_iu = -1
        for j in range(total_cols):
            if in_O[j] or j == leave_col:
                continue
            if pref_rank[i_u][j] <= best_iu:
                continue
            if all(pref_rank[i][j] > min_excl[i] for i in range(m) if i != i_u):
                best_iu = pref_rank[i_u][j]
                j_new = j
        assert j_new is not None
        O[pos_in_O] = j_new
        in_O[j_new] = True
        row_min_col[i_r] = u
        row_min_col[i_u] = j_new
        if in_B[j_new]:
            break
        enter_col = j_new

    xB = [sum(Binv[i]) for i in range(m)]
    supp = []
    row_sum = [Fraction(0)] * m
    for i in range(m):
        if B[i] >= m and xB[i] > 0:
            q = B[i] - m
            supp.append((q, xB[i]))
            for r in range(m):
                if (qks[q] >> r) & 1:
                    row_sum[r] += xB[i]
    sum_x = sum(v for _, v in supp)
    max_row = max(row_sum)
    assert max_row <= 1
    # Verify domination
    for q in range(N):
        ok = False
        for v in range(m):
            if ((qks[q] >> v) & 1) and row_sum[v] == 1:
                if all(pref_rank[v][m + sq] >= pref_rank[v][m + q] for sq, _ in supp if (qks[sq] >> v) & 1):
                    ok = True
                    break
        assert ok, f"QK {q} not dominated!"
    return sum_x, max_row / sum_x, supp, row_sum, pivots

def build_pref_tplus(m, qks, sigma):
    n = 2 * m
    N = len(qks)
    total_cols = n + N
    pref = [[0] * total_cols for _ in range(n)]
    tmask = (1 << m) - 1
    qsize = [bin(q).count("1") for q in qks]
    qking = [(q & tmask).bit_length() - 1 for q in qks]
    for v in range(n):
        u = v if v < m else v - m
        cont = [q for q in range(N) if (qks[q] >> v) & 1]
        notc = [q for q in range(N) if not ((qks[q] >> v) & 1)]
        # Sort worst to best
        cont.sort(key=lambda q: (-qsize[q], -((sigma[qking[q]] - sigma[u]) % m), -q))
        pref[v][v] = 0
        for idx, q in enumerate(cont):
            pref[v][n + q] = idx + 1
        for idx, q in enumerate(notc):
            pref[v][n + q] = N + 1 + idx
        sc = 0
        for k in range(n):
            if k != v:
                pref[v][k] = 2 * N + 1 + sc
                sc += 1
    return pref

# Find exact 5/3 witness on Paley_7+
out7 = make_paley(7)
n7, out14 = make_plus(7, out7)
qks14 = all_qks(n7, out14)
rng = random.Random(42)
for trial in range(300):
    sigma = list(range(7))
    rng.shuffle(sigma)
    pref = build_pref_tplus(7, qks14, sigma)
    sx, mp, supp, rsum, piv = run_scarf_exact(14, qks14, pref)
    if sx < 2:
        print(f"Paley_7+ coordinated cyclic FAIL (trial {trial}): sigma={sigma}")
        print(f"  exact sum_x = {sx}, maxP = {mp}, |supp| = {len(supp)}, piv = {piv}")
        for q, val in supp:
            verts = [v for v in range(14) if (qks14[q] >> v) & 1]
            print(f"    x[{verts}] = {val}")
        tight = [v for v in range(14) if rsum[v] == 1]
        print(f"  tight rows = {tight}")
        break

# Find exact 3/2 witness on Paley_11+
out11 = make_paley(11)
n22, out22 = make_plus(11, out11)
qks22 = all_qks(n22, out22)
for trial in range(100):
    sigma = list(range(11))
    rng.shuffle(sigma)
    pref = build_pref_tplus(11, qks22, sigma)
    sx, mp, supp, rsum, piv = run_scarf_exact(22, qks22, pref)
    if sx <= Fraction(3, 2):
        print(f"\nPaley_11+ coordinated cyclic FAIL (trial {trial}): sigma={sigma}")
        print(f"  exact sum_x = {sx}, maxP = {mp}, |supp| = {len(supp)}, piv = {piv}")
        for q, val in supp:
            verts = [v for v in range(22) if (qks22[q] >> v) & 1]
            print(f"    x[{verts}] = {val}")
        tight = [v for v in range(22) if rsum[v] == 1]
        print(f"  tight rows = {tight}")
        break
