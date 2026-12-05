from fractions import Fraction

def solve_jss_exact(n, adj, qks):
    m = len(qks)
    A = []
    for v in range(n):
        A.append([Fraction(0 if v in Q else 1) for Q in qks])
    for v in range(n):
        row = []
        for Q in qks:
            cov = any(q == v or ((adj[q] >> v) & 1) for q in Q)
            row.append(Fraction(1 if cov else 0))
        A.append(row)

    num_vars = 2 * n
    num_cons = m
    cols = num_vars + num_cons + 1
    tab = []
    for j in range(m):
        row = [A[i][j] for i in range(num_vars)] + [Fraction(0)] * num_cons + [Fraction(1)]
        row[num_vars + j] = Fraction(1)
        tab.append(row)
    obj = [Fraction(-1)] * num_vars + [Fraction(0)] * (num_cons + 1)
    tab.append(obj)
    basis = [num_vars + j for j in range(m)]

    while True:
        enter = -1
        for c in range(cols - 1):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][cols - 1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return Fraction(0)
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                factor = tab[r][enter]
                tab[r] = [tab[r][c] - factor * tab[leave][c] for c in range(cols)]
        basis[leave] = enter

    dual_opt = tab[m][cols - 1]
    return Fraction(1) / dual_opt

def all_qks(n, adj):
    full = (1 << n) - 1
    reach2 = []
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r |= adj[v]
            m ^= lsb
        reach2.append(r)
    qks = []
    for u in range(n):
        if reach2[u] == full:
            qks.append((u,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (reach2[u] | reach2[v]) == full:
                qks.append((u, v))
    return qks

cases = [
    ("D6", 6, [
        (0,1),(1,2),(2,0),(5,0),(5,1),(5,2),(5,3),(4,5),(3,4),(0,3),(1,3),(2,3)
    ]),
    ("Witness1_NoQy", 7, [
        (0,1),(1,2),(2,0),(3,0),(3,1),(3,2),(3,6),(4,3),(4,0),(4,1),(4,2),
        (5,4),(5,3),(5,0),(5,1),(5,2),(6,5),(0,5),(1,5),(2,5)
    ]),
    ("CatchB_7v_arbUb", 7, [
        (0,1),(1,2),(2,0),(3,0),(3,1),(3,2),(3,6),(4,3),(4,0),(4,1),(4,2),
        (5,4),(5,3),(6,5),(6,3)
    ]),
    ("CatchB_8v_exactUb", 8, [
        (0,1),(1,2),(2,0),(3,0),(3,1),(3,2),(3,6),(4,3),(4,0),(4,1),(4,2),
        (5,4),(5,3),(6,5),(6,3),(0,7),(1,7),(2,7),(7,3),(7,4),(7,5),(6,7),(5,7)
    ]),
]
for name, n, edges in cases:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
    qks = all_qks(n, adj)
    t_star = solve_jss_exact(n, adj, qks)
    print(f"{name}: n={n}, |QKs|={len(qks)}, exact JSS t* = {t_star} ({float(t_star):.4f})")
