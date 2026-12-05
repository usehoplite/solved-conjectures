from fractions import Fraction

def exact_jss_lp(n, out_masks, qks, covs):
    """
    Maximize y subject to:
      sum_k p_k = 1, p_k >= 0
      for each v: sum_{k: v in Q_k} p_k <= 1 - y   (wait: we want p_in <= 1/2, p_cov >= 1/2)
    Actually let's maximize t subject to:
      sum_k p_k = 1, p_k >= 0
      for each v: sum_{k: v in Q_k} p_k + t <= 1   (so if t >= 1/2, then sum <= 1/2!)
      for each v: -sum_{k: v in N^+[Q_k]} p_k + t <= 0  (so sum >= t >= 1/2!)
    Wait: standard form for Simplex:
      Maximize t
      s.t.  sum_k p_k = 1
            sum_{k: v in Q_k} p_k + t + s_v = 1        (v=0..n-1)
            -sum_{k: v in cov_k} p_k + t + r_v = 0     (v=0..n-1)
            p_k, t, s_v, r_v >= 0
    """
    K = len(qks)
    # Variables: p_0..p_{K-1}, t, s_0..s_{n-1}, r_0..r_{n-1}
    # Wait: use a clean two-phase exact Fraction simplex!
    # Actually, let's put constraints in <= form with RHS >= 0:
    # We want to maximize t s.t.:
    #   sum_k p_k <= 1
    #   -sum_k p_k <= -1
    #   sum_{k: v in Q_k} p_k + t <= 1
    #   -sum_{k: v in cov_k} p_k + t <= 0
    # Even simpler: eliminate p_0 = 1 - sum_{k>=1} p_k? No, just two-phase simplex!
    num_vars = K + 1 # x[0..K-1]=p_k, x[K]=t
    # Equality: sum p_k = 1
    # Inequalities:
    #   sum_{v in Q_k} p_k + t + s_v = 1  (n rows)
    #   t - sum_{v in cov_k} p_k + r_v = 0 (n rows) -> wait: if RHS=0, r_v >= 0 is basic with value 0!
    # So ONLY the equality row sum p_k = 1 needs an artificial variable a_0!
    # Total cols: K + 1 (p, t) + 2n (slacks s, r) + 1 (artificial a_0) + 1 (RHS)
    m = 1 + 2 * n
    tot = num_vars + 2 * n + 1
    T = [[Fraction(0) for _ in range(tot + 1)] for _ in range(m + 1)]
    basis = [0] * m
    # Row 0: sum p_k + a_0 = 1
    for k in range(K):
        T[0][k] = Fraction(1)
    art_col = num_vars + 2 * n
    T[0][art_col] = Fraction(1)
    T[0][tot] = Fraction(1)
    basis[0] = art_col
    # Rows 1..n: sum_{v in Q_k} p_k + t + s_v = 1
    for v in range(n):
        row = 1 + v
        for k in range(K):
            if (qks[k] >> v) & 1:
                T[row][k] = Fraction(1)
        T[row][K] = Fraction(1)
        scol = num_vars + v
        T[row][scol] = Fraction(1)
        T[row][tot] = Fraction(1)
        basis[row] = scol
    # Rows n+1..2n: -sum_{v in cov_k} p_k + t + r_v = 0
    for v in range(n):
        row = 1 + n + v
        for k in range(K):
            if (covs[k] >> v) & 1:
                T[row][k] = Fraction(-1)
        T[row][K] = Fraction(1)
        rcol = num_vars + n + v
        T[row][rcol] = Fraction(1)
        T[row][tot] = Fraction(0)
        basis[row] = rcol

    def pivot(pr, pc):
        pv = T[pr][pc]
        T[pr] = [x / pv for x in T[pr]]
        for r in range(m + 1):
            if r != pr and T[r][pc] != 0:
                f = T[r][pc]
                T[r] = [T[r][c] - f * T[pr][c] for c in range(tot + 1)]
        basis[pr] = pc

    def solve_phase(num_cols):
        while True:
            # Bland's rule: first col with obj < 0 (we minimize objective row? Let's maximize -> reduced cost > 0? Wait: standard: maximize c^T x, obj row has -c, enter most negative / first negative)
            pc = -1
            for c in range(num_cols):
                if T[m][c] < 0:
                    pc = c
                    break
            if pc == -1:
                return True
            pr = -1
            best_ratio = None
            for r in range(m):
                if T[r][pc] > 0:
                    ratio = T[r][tot] / T[r][pc]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[pr]):
                        best_ratio = ratio
                        pr = r
            if pr == -1:
                return False
            pivot(pr, pc)

    # Phase 1: maximize -a_0 -> obj row starts with +1 at art_col, subtract row 0
    T[m][art_col] = Fraction(1)
    for c in range(tot + 1):
        T[m][c] -= T[0][c]
    solve_phase(tot)
    assert T[m][tot] == 0, f"Phase 1 failed: {T[m][tot]}"
    # If art_col in basis, pivot it out
    for r in range(m):
        if basis[r] == art_col:
            for c in range(tot - 1):
                if T[r][c] != 0:
                    pivot(r, c)
                    break
    # Phase 2: maximize t -> obj row has -1 at col K
    T[m] = [Fraction(0) for _ in range(tot + 1)]
    T[m][K] = Fraction(-1)
    for r in range(m):
        if basis[r] == K:
            for c in range(tot + 1):
                T[m][c] += T[r][c]
    solve_phase(tot - 1)
    sol = [Fraction(0)] * tot
    for r in range(m):
        sol[basis[r]] = T[r][tot]
    t_val = sol[K]
    mu = [sol[k] for k in range(K)]
    return t_val, mu

def analyze(name, n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
        inn[v] |= 1 << u
    full = (1 << n) - 1
    # Reach2
    reach2 = [0] * n
    kings = []
    qks, covs = [], []
    for i in range(n):
        r1 = (1 << i) | out[i]
        r2 = r1
        for j in range(n):
            if (out[i] >> j) & 1:
                r2 |= out[j]
        reach2[i] = r2
        if r2 == full:
            kings.append(i)
            qks.append(1 << i)
            covs.append(r1)
    for i in range(n):
        for j in range(i + 1, n):
            if ((out[i] >> j) & 1) or ((out[j] >> i) & 1):
                continue
            if (reach2[i] | reach2[j]) == full:
                qks.append((1 << i) | (1 << j))
                covs.append((1 << i) | out[i] | (1 << j) | out[j])
    # Distances
    dist = [[99]*n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = [s]
        for u in q:
            for v in range(n):
                if ((out[u] >> v) & 1) and dist[s][v] == 99:
                    dist[s][v] = dist[s][u] + 1
                    q.append(v)
    diam = max(max(row) for row in dist)
    t_val, mu = exact_jss_lp(n, out, qks, covs)
    # Also check kings-only JSS!
    king_qks = [q for q in qks if q.bit_count() == 1]
    king_covs = [covs[i] for i, q in enumerate(qks) if q.bit_count() == 1]
    t_kings, _ = exact_jss_lp(n, out, king_qks, king_covs) if king_qks else (Fraction(0), [])
    supp = [(bin(qks[k]).count('1'), [v for v in range(n) if (qks[k]>>v)&1], mu[k]) for k in range(len(qks)) if mu[k] > 0]
    non_kings = [v for v in range(n) if v not in kings]
    print(f"{name}: n={n} diam={diam} |K|={len(kings)} non_kings={non_kings} #QKs={len(qks)} max_t={t_val} ({float(t_val):.4f}) kings_only_t={t_kings}")
    print(f"   support: {supp}")

witnesses = [
    ("W8_nonSP_diam3", 8, [(0,1),(0,6),(0,7),(1,3),(1,4),(1,5),(1,7),(2,0),(2,1),(2,4),(2,5),(3,0),(3,2),(3,7),(4,0),(4,3),(4,5),(4,6),(5,0),(5,7),(6,1),(6,2),(6,3),(6,5),(7,2),(7,4),(7,6)]),
    ("W9_nonSP_diam3", 9, [(0,2),(0,4),(0,8),(1,0),(1,6),(1,8),(2,1),(2,3),(2,4),(2,6),(2,7),(3,7),(4,1),(4,3),(4,5),(4,7),(4,8),(5,0),(5,1),(5,2),(5,7),(6,0),(6,4),(6,5),(7,0),(7,1),(7,6),(7,8),(8,2),(8,3),(8,5),(8,6)]),
    ("W9_nonSP_diam4", 9, [(0,2),(0,3),(0,4),(0,7),(0,8),(1,0),(1,4),(1,6),(1,8),(2,1),(2,3),(2,6),(2,7),(2,8),(3,8),(4,2),(4,3),(4,5),(4,6),(4,8),(5,0),(5,1),(5,2),(5,3),(5,8),(6,0),(6,3),(6,5),(6,7),(7,1),(7,3),(7,4),(7,5),(7,8),(8,6)]),
    ("W12_nonSP_diam4_noGID", 12, [(0,2),(0,4),(0,5),(0,7),(1,2),(1,8),(2,3),(2,5),(2,6),(2,7),(2,9),(2,10),(3,0),(3,1),(3,5),(3,11),(4,1),(4,2),(4,3),(5,1),(5,4),(5,8),(5,9),(5,11),(6,0),(6,1),(6,4),(6,5),(6,10),(6,11),(7,3),(8,0),(8,2),(8,3),(8,4),(8,6),(8,7),(8,11),(9,0),(9,1),(9,3),(9,4),(9,6),(9,8),(9,10),(10,0),(10,1),(10,3),(10,4),(10,5),(10,8),(11,0),(11,1),(11,2),(11,4),(11,7),(11,9),(11,10)]),
]
for name, n, arcs in witnesses:
    analyze(name, n, arcs)
