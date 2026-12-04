from fractions import Fraction

def exact_lp_min_max(A):
    """
    Given m x n matrix A of Fractions (rows = QKs, cols = vertices, A[i][j] = 1 if j in Q_i else 0):
    Solve Full FSQK:
      min v  s.t.  sum_i p_i A[i][j] <= v  for all j,  sum_i p_i = 1, p_i >= 0
    Dual:
      max v  s.t.  sum_j w_j A[i][j] >= v  for all i,  sum_j w_j = 1, w_j >= 0
    Wait: solve max sum y_i s.t. sum_i y_i (A[i][j] + 1) <= 1 for all j, y_i >= 0.
    Then sum y_i = 1 / (v* + 1), p_i = y_i / sum y_i, dual w_j = dual_j / sum dual_j.
    """
    m = len(A)
    n = len(A[0])
    # m variables y_0..y_{m-1}, n constraints j=0..n-1
    tab = []
    for j in range(n):
        row = [A[i][j] + Fraction(1) for i in range(m)] + [Fraction(1 if k == j else 0) for k in range(n)] + [Fraction(1)]
        tab.append(row)
    obj = [Fraction(-1)] * m + [Fraction(0)] * n + [Fraction(0)]
    tab.append(obj)
    basis = list(range(m, m + n))
    cols = m + n
    while True:
        enter = -1
        for c in range(cols):
            if tab[n][c] < 0:
                enter = c; break
        if enter == -1: break
        leave = -1
        best_r = None
        for r in range(n):
            if tab[r][enter] > 0:
                rat = tab[r][cols] / tab[r][enter]
                if best_r is None or rat < best_r or (rat == best_r and basis[r] < basis[leave]):
                    best_r = rat; leave = r
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(n + 1):
            if r == leave: continue
            f = tab[r][enter]
            if f != 0:
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    opt_sum = tab[n][cols]
    y = [Fraction(0)] * m
    for r in range(n):
        if basis[r] < m: y[basis[r]] = tab[r][cols]
    p = [v / opt_sum for v in y]
    w_raw = [tab[n][m + j] for j in range(n)]
    sw = sum(w_raw)
    w = [v / sw for v in w_raw]
    v_opt = Fraction(1) / opt_sum - Fraction(1)
    return v_opt, p, w

def analyze_mcomp_fsqk(name, out):
    n = len(out)
    in_n = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]: in_n[v].add(u)
    adj = [out[u] | in_n[u] for u in range(n)]
    all_v = set(range(n))
    def npp_sub(u, sub):
        o = out[u] & sub
        return {u} | o | set().union(*(out[v] & sub for v in o))
    def all_qks(sub):
        verts = sorted(sub)
        res = []
        def dfs(idx, cur, forb, cov):
            if cov == sub: res.append(frozenset(cur))
            for i in range(idx, len(verts)):
                v = verts[i]
                if v in forb: continue
                dfs(i + 1, cur | {v}, forb | adj[v] | {v}, cov | npp_sub(v, sub))
        dfs(0, set(), set(), set())
        return res
    npp = [npp_sub(u, all_v) for u in range(n)]
    # All QKs
    all_q = set(all_qks(all_v))
    # Unpruned M-Completion
    mc_unp = set()
    # D-pruned M-Completion: start from {u} U Q_M, greedily drop any y in Q_M with N^{++}[Q \ {y}] == V
    mc_pruned = set()
    for u in range(n):
        mu = all_v - {u} - adj[u]
        for qm in all_qks(mu):
            q = frozenset({u} | qm)
            if set().union(*(npp[v] for v in q)) == all_v:
                mc_unp.add(q)
                # Find all minimal subsets of q containing u that are still QKs of D
                # (for small n, check all subsets of qm)
                qml = sorted(qm)
                for mask in range(1 << len(qml)):
                    sub_q = frozenset({u} | {qml[i] for i in range(len(qml)) if (mask >> i) & 1})
                    if set().union(*(npp[v] for v in sub_q)) == all_v:
                        mc_pruned.add(sub_q)
    # CL1
    cl1 = set()
    for u in range(n):
        sub = all_v - {u} - out[u]
        for qp in all_qks(sub):
            q = set(qp)
            if not (in_n[u] & q): q.add(u)
            cl1.add(frozenset(q))
    print(f"=== {name} (n={n}) ===")
    for label, fam in [("ALL_QK", all_q), ("M-Comp(unpruned)", mc_unp), ("M-Comp(D-pruned)", mc_pruned), ("M-Comp U CL1", mc_unp | cl1)]:
        fl = sorted(fam, key=lambda s: (len(s), sorted(s)))
        A = [[Fraction(1 if j in q else 0) for j in range(n)] for q in fl]
        v, p, w = exact_lp_min_max(A)
        print(f"  {label:18s}: |Q|={len(fl):2d}, exact val_FSQK = {v} ({float(v):.6f}), w*={[str(x) for x in w]}")
        if label == "M-Comp(unpruned)":
            print(f"    QKs = {[sorted(q) for q in fl]}")

analyze_mcomp_fsqk("G4_MComp_FSQK_CE", [{3}, {0, 2}, {0, 1}, set()])
analyze_mcomp_fsqk("G5_MComp_FSQK_CE", [{4}, {0, 4}, {1, 4}, {1, 2}, {3}])
