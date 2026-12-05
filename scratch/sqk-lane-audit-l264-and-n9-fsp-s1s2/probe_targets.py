import random
from fractions import Fraction
from itertools import combinations

def get_qks(n, adj):
    """Return all independent quasi-kernels of D as bitmasks, along with N^+[Q]."""
    full = (1 << n) - 1
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    qks = []
    # Backtrack independent sets
    def bt(v, cur, cov1):
        if v == n:
            if cur == 0:
                return
            # Compute cov2
            cov2 = cov1
            m = cov1
            while m:
                lb = m & -m
                x = lb.bit_length() - 1
                cov2 |= adj[x]
                m ^= lb
            if cov2 == full:
                qks.append((cur, cov1))
            return
        bt(v + 1, cur, cov1)
        if (undir[v] & cur) == 0:
            bt(v + 1, cur | (1 << v), cov1 | (1 << v) | adj[v])
    bt(0, 0, 0)
    return qks

def is_sc(n, adj):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        st = [s]
        while st:
            u = st.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                vis |= lb
                st.append(lb.bit_length() - 1)
                nxt ^= lb
        if vis != full:
            return False
    return True

def solve_wlqk_lp(n, qks):
    """Exact Fraction Simplex for max t s.t. sum_i p_i = 1, p >= 0, sum_i p_i * 1[v in N^+[Q_i]] >= t.
    Returns (t_opt, dual_w) where dual_w minimizes max_i w(N^+[Q_i]).
    Uses exact rational simplex on the primal:
    Variables: p_0..p_{m-1}, t, slacks s_0..s_{n-1}.
    Even simpler: solve dual min z s.t. sum_v w_v = 1, w_v >= 0, w(N^+[Q_i]) <= z for all i.
    Actually primal has n+1 constraints (small n <= 11!), so primal tableau is tiny!
    Let's do exact Phase I / Phase II Simplex on primal:
    Maximize t s.t.
      sum_j A_{vj} p_j - t - s_v = 0  (v = 0..n-1)
      sum_j p_j = 1
      p_j >= 0, s_v >= 0, t >= 0
    Eliminate p_0 = 1 - sum_{j>=1} p_j? Even simpler: standard Big-M or two-phase simplex!
    """
    # Deduplicate cov1 masks
    covs = sorted(set(c for _, c in qks))
    m = len(covs)
    # Dual LP: min z s.t. sum_v w_v = 1, w_v >= 0, sum_{v in cov_j} w_v <= z.
    # Equivalently, set y_v = w_v / z >= 0: MAXIMIZE sum_v y_v s.t. sum_{v in cov_j} y_v <= 1 for all j!
    # Then t_opt = 1 / max(sum y_v), and w_v = y_v * t_opt!
    # WAIT A SECOND! That has NO equality constraints and y = 0 is immediately feasible!
    # Let's check: since every cov_j is nonempty and covers at least 1 vertex, wait: could some v be in NO cov_j?
    # If some v is in no cov_j, then t_opt = 0!
    union_cov = 0
    for c in covs:
        union_cov |= c
    if union_cov != (1 << n) - 1:
        w = [Fraction(0)] * n
        for v in range(n):
            if not ((union_cov >> v) & 1):
                w[v] = Fraction(1)
                break
        return Fraction(0), w

    # Standard Simplex: max sum_{v=0}^{n-1} y_v s.t. A y + s = 1, y >= 0, s >= 0
    # Rows: m constraints, Cols: n + m variables + RHS
    rows = m
    cols = n + m
    tab = [[Fraction(0)] * (cols + 1) for _ in range(rows + 1)]
    for i, c in enumerate(covs):
        for v in range(n):
            if (c >> v) & 1:
                tab[i][v] = Fraction(1)
        tab[i][n + i] = Fraction(1)
        tab[i][cols] = Fraction(1)
    for v in range(n):
        tab[rows][v] = Fraction(-1)
    basis = [n + i for i in range(rows)]

    while True:
        # Bland's rule: first negative reduced cost
        piv_c = -1
        for c in range(cols):
            if tab[rows][c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for r in range(rows):
            a = tab[r][piv_c]
            if a > 0:
                ratio = tab[r][cols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[piv_r]):
                    best_ratio = ratio
                    piv_r = r
        assert piv_r != -1, "Unbounded LP"
        # Pivot
        pv = tab[piv_r][piv_c]
        row_p = [x / pv for x in tab[piv_r]]
        tab[piv_r] = row_p
        for r in range(rows + 1):
            if r != piv_r and tab[r][piv_c] != 0:
                fac = tab[r][piv_c]
                tab[r] = [tab[r][j] - fac * row_p[j] for j in range(cols + 1)]
        basis[piv_r] = piv_c

    obj = tab[rows][cols]
    y = [Fraction(0)] * n
    for r in range(rows):
        if basis[r] < n:
            y[basis[r]] = tab[r][cols]
    t_opt = Fraction(1) / obj
    w = [yv * t_opt for yv in y]
    return t_opt, w

def gen_oriented_sc_alpha2(rng, n_B, n_A, n_M):
    """Generate an oriented SC alpha<=2 digraph with u*=0, B={1..n_B}, A={..}, M={..}."""
    n = 1 + n_B + n_A + n_M
    B = list(range(1, 1 + n_B))
    A = list(range(1 + n_B, 1 + n_B + n_A))
    M = list(range(1 + n_B + n_A, n))
    for _ in range(500):
        adj = [0] * n
        # u*=0 -> A, M -> u*
        for a in A:
            adj[0] |= (1 << a)
        for m in M:
            adj[m] |= (1 << 0)
        # B is a tournament (no non-edges inside B)
        for i in range(len(B)):
            for j in range(i + 1, len(B)):
                u, v = B[i], B[j]
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        # Remaining pairs among B x A, B x M, A x A, A x M, M x M:
        # Ensure G = D_bar is triangle-free!
        # Start with all pairs adjacent, then optionally delete some arcs (keeping G triangle-free)
        # Actually, easier: track non-adj mask g[u], start with g[0]=B, g[b]=1<<0
        g = [0] * n
        for b in B:
            g[0] |= (1 << b)
            g[b] |= 1
        pairs = []
        for u in range(1, n):
            for v in range(u + 1, n):
                if u in B and v in B:
                    continue
                pairs.append((u, v))
        rng.shuffle(pairs)
        for u, v in pairs:
            # Can make non-adjacent iff (g[u] & g[v]) == 0
            if (g[u] & g[v]) == 0 and rng.random() < 0.25:
                g[u] |= (1 << v)
                g[v] |= (1 << u)
            else:
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(n, adj):
            return n, adj, B, A, M
    return None

def test_shapes():
    rng = random.Random(269)
    for (n_B, n_A, n_M, count) in [
        (3, 2, 1, 100), (4, 2, 1, 100),
        (3, 2, 2, 100), (3, 3, 2, 50),
        (4, 2, 2, 100), (3, 2, 3, 100),
        (5, 2, 2, 50),
    ]:
        min_t = Fraction(1)
        min_inst = None
        n_tested = 0
        for _ in range(count):
            res = gen_oriented_sc_alpha2(rng, n_B, n_A, n_M)
            if res is None:
                continue
            n, adj, B, A, M = res
            qks = get_qks(n, adj)
            t_opt, w = solve_wlqk_lp(n, qks)
            n_tested += 1
            if t_opt < min_t:
                min_t = t_opt
                min_inst = (n, adj, w, t_opt)
        print(f"Shape (|B|={n_B}, |A|={n_A}, |M-|={n_M}): tested={n_tested}, min t_WLQK = {min_t} (float {float(min_t):.4f})")

def test_K3_u_S():
    """Test K3 u S (S1 u S2 with |S1|=3, arbitrary digons, no SF)."""
    rng = random.Random(333)
    min_ratio = Fraction(10)
    min_t = Fraction(1)
    for n_S in [3, 4, 5, 6]:
        n = 3 + n_S
        for _ in range(40):
            adj = [0] * n
            # S1 = {0,1,2} semicomplete (allow digons)
            for i in range(3):
                for j in range(i + 1, 3):
                    r = rng.random()
                    if r < 0.45:
                        adj[i] |= (1 << j)
                    elif r < 0.90:
                        adj[j] |= (1 << i)
                    else:
                        adj[i] |= (1 << j)
                        adj[j] |= (1 << i)
            # S2 = {3..n-1} semicomplete
            for i in range(3, n):
                for j in range(i + 1, n):
                    r = rng.random()
                    if r < 0.45:
                        adj[i] |= (1 << j)
                    elif r < 0.90:
                        adj[j] |= (1 << i)
                    else:
                        adj[i] |= (1 << j)
                        adj[j] |= (1 << i)
            # Between S1 and S2: arbitrary (arc, rev, digon, or non-edge)
            for i in range(3):
                for j in range(3, n):
                    r = rng.random()
                    if r < 0.35:
                        pass
                    elif r < 0.65:
                        adj[i] |= (1 << j)
                    elif r < 0.95:
                        adj[j] |= (1 << i)
                    else:
                        adj[i] |= (1 << j)
                        adj[j] |= (1 << i)
            qks = get_qks(n, adj)
            t_opt, w = solve_wlqk_lp(n, qks)
            thresh = Fraction(n + 1, 2 * n)
            if t_opt < min_t:
                min_t = t_opt
            if t_opt / thresh < min_ratio:
                min_ratio = t_opt / thresh
    print(f"K3 u S (160 instances, digons, no SF): min t_WLQK = {min_t}, min t_WLQK / ((n+1)/(2n)) = {min_ratio}")

if __name__ == "__main__":
    test_shapes()
    test_K3_u_S()
