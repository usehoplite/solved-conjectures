from fractions import Fraction

def exact_simplex_max(c, A, b):
    """Maximize c^T x s.t. A x <= b, x >= 0 (assuming b >= 0) using exact Fraction arithmetic."""
    m = len(A)
    n = len(c)
    T = [[Fraction(0) for _ in range(n + m + 1)] for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            T[i][j] = Fraction(A[i][j])
        T[i][n + i] = Fraction(1)
        T[i][n + m] = Fraction(b[i])
    for j in range(n):
        T[m][j] = -Fraction(c[j])
    basis = [n + i for i in range(m)]
    while True:
        enter = -1
        for j in range(n + m):
            if T[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            if T[i][enter] > 0:
                ratio = T[i][n + m] / T[i][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return None, None
        piv = T[leave][enter]
        T[leave] = [v / piv for v in T[leave]]
        for i in range(m + 1):
            if i != leave and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [T[i][j] - f * T[leave][j] for j in range(n + m + 1)]
        basis[leave] = enter
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][n + m]
    return T[m][n + m], x

def exact_maximin(M_rows):
    m = len(M_rows)
    if m == 0:
        return Fraction(1)
    k = len(M_rows[0])
    if k == 0:
        return Fraction(0)
    for r in M_rows:
        if all(v == 0 for v in r):
            return Fraction(0)
    AT = [[M_rows[i][j] for i in range(m)] for j in range(k)]
    c = [Fraction(1)] * m
    b = [Fraction(1)] * k
    opt, y = exact_simplex_max(c, AT, b)
    if opt is None or opt == 0:
        return Fraction(0)
    return Fraction(1) / opt

def analyze(name, n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v)
        inn[v].add(u)
    indom = [(u, v) for u in range(n) for v in out[u] if inn[u].issubset(inn[v])]
    weak_indom = [(u, v) for u in range(n) for v in range(n) if u != v and inn[u].issubset(inn[v])]
    outdom = [(u, v) for u in range(n) for v in range(n) if u != v and (out[v] | {v}).issubset(out[u] | {u})]
    sources = [v for v in range(n) if not inn[v]]

    sym = [out[i] | inn[i] | {i} for i in range(n)]
    qks = []
    def dfs(idx, cur):
        p1 = set(cur)
        for u in cur: p1 |= out[u]
        p2 = set(p1)
        for u in p1: p2 |= out[u]
        if len(p2) == n:
            qks.append(frozenset(cur))
        for v in range(idx, n):
            if all(v not in sym[u] for u in cur):
                cur.append(v)
                dfs(v + 1, cur)
                cur.pop()
    dfs(0, [])
    qk_np1 = [set(Q) | set().union(*(out[u] for u in Q)) for Q in qks]

    print(f"\n================ {name} (n={n}, |A|={len(arcs)}, |Q(D)|={len(qks)}) ================")
    print(f"  indom_pairs={indom}, weak_indom={weak_indom}, outdom={outdom}, sources={sources}")

    x = 0
    npx = out[x] | {x}
    np2x = set(npx) | set().union(*(out[u] for u in npx))
    Bx = inn[x] - np2x
    Mx = set(range(n)) - (npx | inn[x])
    Q1 = [i for i in range(len(qks)) if x in qk_np1[i]]
    Q1cov = [i for i in Q1 if npx.issubset(qk_np1[i])]
    Qxplus = [i for i in Q1cov if x in qks[i]]

    print(f"  x=0: N+(0)={sorted(out[0])}, N-(0)={sorted(inn[0])}, B(0)={sorted(Bx)}, M(0)={sorted(Mx)}")
    print(f"  |Q_1(0)|={len(Q1)}, |Q_1cov(0)|={len(Q1cov)}, |Q_xplus(0)|={len(Qxplus)}")
    for i in Q1cov:
        print(f"    Q in Q_1cov(0): {sorted(qks[i])}, N+[Q]={sorted(qk_np1[i])}, N+[Q] cap M(0)={sorted(qk_np1[i] & Mx)}")
    uncov = Mx - set().union(*(qk_np1[i] for i in Q1cov)) if Q1cov else Mx
    print(f"  Uncovered in M(0) by ALL Q_1cov(0): {sorted(uncov)}")

    if not Q1cov:
        t1cov = Fraction(0)
    else:
        rows = [[Fraction(2) if z in qk_np1[i] else Fraction(0) for i in Q1cov] for z in sorted(Mx)]
        t1cov = exact_maximin(rows)

    rows_full = []
    for y in sorted(out[0]):
        rows_full.append([Fraction(1) if y in qk_np1[i] else Fraction(0) for i in Q1])
    for z in sorted(Mx):
        rows_full.append([Fraction(2) if z in qk_np1[i] else Fraction(0) for i in Q1])
    t_full = exact_maximin(rows_full)
    print(f"  EXACT t_1cov(0) = {t1cov}, EXACT full t(0) = {t_full} (float {float(t_full):.6f})")

    bad_verts = []
    for v in range(n):
        npv = out[v] | {v}
        Mv = set(range(n)) - (npv | inn[v])
        Q1v = [i for i in range(len(qks)) if v in qk_np1[i]]
        Q1cov_v = [i for i in Q1v if npv.issubset(qk_np1[i])]
        r_v = [[Fraction(2) if z in qk_np1[i] else Fraction(0) for i in Q1cov_v] for z in sorted(Mv)]
        tv = exact_maximin(r_v) if Q1cov_v else Fraction(0)
        if tv < 1:
            bad_verts.append((v, tv, len(Q1cov_v)))
    print(f"  Vertices with t_1cov(v) < 1: {bad_verts}")

cases = [
    ("4col_n8", 8, [(0,1), (0,3), (1,4), (1,6), (2,0), (3,1), (4,3), (4,5), (4,6), (5,0), (5,7), (6,3), (6,7), (7,1), (7,2), (7,4)]),
    ("alpha2_n9", 9, [(0,3), (0,6), (1,4), (1,8), (2,0), (2,3), (2,4), (2,6), (3,4), (3,5), (4,5), (4,7), (5,1), (5,2), (5,6), (6,3), (6,4), (7,0), (7,1), (7,2), (8,0), (8,7)]),
    ("4col_n10_weak_indom_free", 10, [(0,6), (0,9), (1,0), (1,3), (2,0), (2,1), (2,8), (2,9), (3,0), (3,2), (4,2), (4,6), (4,7), (5,3), (5,4), (6,5), (6,7), (6,8), (6,9), (7,1), (7,2), (7,5), (9,4), (9,7), (9,8)]),
    ("cobip_n12_weak_indom_free", 12, [(0,2), (0,7), (0,8), (0,10), (1,0), (1,2), (1,3), (1,4), (1,6), (1,10), (2,4), (2,6), (2,9), (3,0), (3,2), (3,9), (4,0), (4,3), (4,5), (5,0), (5,1), (5,2), (5,3), (5,9), (6,4), (6,5), (6,9), (7,6), (7,8), (7,10), (8,2), (8,6), (8,10), (8,11), (9,1), (9,7), (9,8), (9,11), (10,2), (10,6), (10,9), (10,11), (11,3), (11,4), (11,6), (11,7)]),
]
for name, n, arcs in cases:
    analyze(name, n, arcs)
