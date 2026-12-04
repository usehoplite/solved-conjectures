from fractions import Fraction
import random

# Exact rational simplex to find an optimal strategy p in Delta(n) for skew-symmetric matrix B (B p <= 0)
# Equivalently: max 0 s.t. sum_j B[i][j] p_j <= 0, sum p_j = 1, p_j >= 0.
# Even simpler: solve min t s.t. B p <= t, sum p = 1, p >= 0 (optimal t = 0).
# Or just use iterative fictitious play / LP to test quickly in float!

def solve_skew_eq(B):
    """Find p in Delta(n) with B p <= 0 (so p^T B >= 0) via simplex on max sum x s.t. (B + 2) x <= 1?
    Wait: B_ij in {-1, 0, 1}, so A_ij = B_ij + 2 in {1, 2, 3} > 0.
    Then max sum x s.t. A x <= 1, x >= 0 has optimal value 1/2 (since min_p max_i (A p)_i = 2),
    and p = x / sum(x) satisfies (B p)_i <= 0 for all i!"""
    n = len(B)
    # Simplex: max sum x_j s.t. sum_j (B[i][j] + 2) x_j <= 1, x_j >= 0
    T = [[0.0] * (n + 1) for _ in range(n + 1)]
    for i in range(n):
        for j in range(n):
            T[i][j] = float(B[i][j] + 2)
        T[i][n] = 1.0
    for j in range(n):
        T[n][j] = -1.0
    B_var = list(range(n, 2 * n))
    N_var = list(range(n))
    EPS = 1e-11
    for _ in range(2000):
        e = -1
        best = -EPS
        for j in range(n):
            if T[n][j] < best:
                best = T[n][j]
                e = j
        if e == -1:
            break
        l = -1
        br = 1e300
        for i in range(n):
            if T[i][e] > EPS:
                r = T[i][n] / T[i][e]
                if r < br - 1e-13:
                    br = r
                    l = i
        if l == -1:
            break
        inv = 1.0 / T[l][e]
        for j in range(n + 1):
            T[l][j] *= inv
        T[l][e] = inv
        for i in range(n + 1):
            if i == l:
                continue
            f = T[i][e]
            if abs(f) < 1e-15:
                continue
            T[i][e] = 0.0
            for j in range(n + 1):
                if j == e:
                    T[i][j] = -f * inv
                else:
                    T[i][j] -= f * T[l][j]
        B_var[l], N_var[e] = N_var[e], B_var[l]
    x = [0.0] * n
    for i in range(n):
        if B_var[i] < n:
            x[B_var[i]] = T[i][n]
    s = sum(x)
    return [v / s for v in x]

def check_bipartisan_support(n, out):
    """Check for a source-free alpha<=2 digraph whether every u in supp(p)
    either is a king OR has a v in I(u) such that {u, v} is a QK!"""
    B = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            uv = (out[u] >> v) & 1
            vu = (out[v] >> u) & 1
            B[u][v] = uv - vu
    p = solve_skew_eq(B)
    full = (1 << n) - 1
    def two_out(mask):
        n1 = 0
        for u in range(n):
            if (mask >> u) & 1:
                n1 |= out[u]
        n2 = 0
        for u in range(n):
            if (n1 >> u) & 1:
                n2 |= out[u]
        return mask | n1 | n2

    # Check: for every u in supp(p), does u extend to at least one QK (either {u} or {u, v})?
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_mask[v] |= (1 << u)

    bad_u = []
    for u in range(n):
        if p[u] > 1e-6:
            if two_out(1 << u) == full:
                continue
            # Check non-neighbors I(u)
            adj = out[u] | in_mask[u] | (1 << u)
            iu = full & ~adj
            ok = False
            for v in range(n):
                if (iu >> v) & 1:
                    if two_out((1 << u) | (1 << v)) == full:
                        ok = True
                        break
            if not ok:
                bad_u.append(u)
    return p, bad_u

# Test on all n=5 oriented source-free alpha<=2 digraphs!
pairs = [(u, v) for u in range(5) for v in range(u + 1, 5)]
cnt = 0
bad_cnt = 0
first_bad = None
for mask in range(3**10):
    out = [0] * 5
    in_m = [0] * 5
    m = mask
    for u, v in pairs:
        st = m % 3
        m //= 3
        if st == 1:
            out[u] |= (1 << v)
            in_m[v] |= (1 << u)
        elif st == 2:
            out[v] |= (1 << u)
            in_m[u] |= (1 << v)
    if any(x == 0 for x in in_m):
        continue
    # Check alpha <= 2
    adj = [out[u] | in_m[u] | (1 << u) for u in range(5)]
    has_ind3 = False
    for a in range(5):
        for b in range(a + 1, 5):
            if (adj[a] >> b) & 1:
                continue
            for c in range(b + 1, 5):
                if not ((adj[a] >> c) & 1) and not ((adj[b] >> c) & 1):
                    has_ind3 = True
                    break
            if has_ind3:
                break
        if has_ind3:
            break
    if has_ind3:
        continue
    cnt += 1
    p, bad = check_bipartisan_support(5, out)
    if bad:
        bad_cnt += 1
        if first_bad is None:
            edges = [(u, v) for u in range(5) for v in range(5) if (out[u] >> v) & 1]
            first_bad = (edges, p, bad)

print(f"n=5 oriented alpha<=2: cnt={cnt}, bad_support={bad_cnt}")
if first_bad:
    print("First bad:", first_bad)
