from fractions import Fraction

def find_qks(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    undir = [adj[u] | in_adj[u] for u in range(n)]
    indep = []
    def bt(i, cur, forbidden):
        if i == n:
            if cur:
                indep.append(frozenset(cur))
            return
        bt(i + 1, cur, forbidden)
        if i not in forbidden:
            cur.append(i)
            bt(i + 1, cur, forbidden | undir[i])
            cur.pop()
    bt(0, [], set())
    qks = []
    all_v = set(range(n))
    for Q in indep:
        n1 = set()
        for u in Q:
            n1 |= adj[u]
        n2 = set()
        for u in n1:
            n2 |= adj[u]
        if (Q | n1 | n2) == all_v:
            qks.append((Q, Q | n1))
    return qks

def substitute(nS, adjS, v_sub, nH, adjH):
    s_map = {}
    idx = 0
    for u in range(nS):
        if u != v_sub:
            s_map[u] = idx
            idx += 1
    h_start = idx
    N = nS - 1 + nH
    adj = [set() for _ in range(N)]
    for u in range(nS):
        if u == v_sub:
            continue
        for w in adjS[u]:
            if w == v_sub:
                for h in range(nH):
                    adj[s_map[u]].add(h_start + h)
            else:
                adj[s_map[u]].add(s_map[w])
    for w in adjS[v_sub]:
        for h in range(nH):
            adj[h_start + h].add(s_map[w])
    for h1 in range(nH):
        for h2 in adjH[h1]:
            adj[h_start + h1].add(h_start + h2)
    return N, adj

def solve_lp_max_t(n, qks, mode="jss"):
    m = len(qks)
    rows = [[Fraction(1)] * m + [Fraction(0)]]
    rhs = [Fraction(1)]
    ineq_types = []
    ineq_rows = []
    ineq_rhs = []
    if mode == "jss":
        for v in range(n):
            r = [Fraction(1 if v in Q else 0) for Q, _ in qks] + [Fraction(0)]
            ineq_rows.append(r)
            ineq_rhs.append(Fraction(1, 2))
            ineq_types.append("<=")
        for v in range(n):
            r = [Fraction(1 if v in Np else 0) for _, Np in qks] + [Fraction(-1)]
            ineq_rows.append(r)
            ineq_rhs.append(Fraction(0))
            ineq_types.append(">=")
    elif mode == "jss_sym":
        for v in range(n):
            r = [Fraction(0 if v in Q else 1) for Q, _ in qks] + [Fraction(-1)]
            ineq_rows.append(r)
            ineq_rhs.append(Fraction(0))
            ineq_types.append(">=")
        for v in range(n):
            r = [Fraction(1 if v in Np else 0) for _, Np in qks] + [Fraction(-1)]
            ineq_rows.append(r)
            ineq_rhs.append(Fraction(0))
            ineq_types.append(">=")
    elif mode == "joint_sim":
        r = [Fraction(len(Q)) for Q, _ in qks] + [Fraction(0)]
        ineq_rows.append(r)
        ineq_rhs.append(Fraction(n, 2))
        ineq_types.append("<=")
        for v in range(n):
            r = [Fraction(1 if v in Np else 0) for _, Np in qks] + [Fraction(-1)]
            ineq_rows.append(r)
            ineq_rhs.append(Fraction(0))
            ineq_types.append(">=")
    elif mode == "strong_sim":
        for v in range(n):
            r = [Fraction(0 if v in Q else 1) for Q, _ in qks] + [Fraction(-1)]
            ineq_rows.append(r)
            ineq_rhs.append(Fraction(0))
            ineq_types.append(">=")
    elif mode == "plain_sim":
        for v in range(n):
            r = [Fraction(1 if v in Np else 0) for _, Np in qks] + [Fraction(-1)]
            ineq_rows.append(r)
            ineq_rhs.append(Fraction(0))
            ineq_types.append(">=")
    else:
        raise ValueError(mode)

    num_base = m + 1
    num_slack = len(ineq_rows)
    total_orig = num_base + num_slack
    A = [rows[0] + [Fraction(0)] * num_slack]
    b = [rhs[0]]
    for idx, (r, val, tp) in enumerate(zip(ineq_rows, ineq_rhs, ineq_types)):
        row = r + [Fraction(0)] * num_slack
        row[num_base + idx] = Fraction(1) if tp == "<=" else Fraction(-1)
        if val < 0:
            row = [-x for x in row]
            val = -val
        A.append(row)
        b.append(val)

    num_rows = len(A)
    num_art = num_rows
    num_cols = total_orig + num_art
    tab = []
    for i in range(num_rows):
        row = A[i] + [Fraction(0)] * num_art + [b[i]]
        row[total_orig + i] = Fraction(1)
        tab.append(row)
    basis = [total_orig + i for i in range(num_rows)]
    obj = [Fraction(0)] * (num_cols + 1)
    for i in range(num_rows):
        obj[total_orig + i] = Fraction(1)
        for j in range(num_cols + 1):
            obj[j] -= tab[i][j]
    tab.append(obj)

    def run_simplex(tab, basis, active_cols):
        nrows = len(tab) - 1
        while True:
            enter = -1
            for j in range(active_cols):
                if tab[-1][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(nrows):
                if tab[i][enter] > 0:
                    ratio = tab[i][-1] / tab[i][enter]
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        leave = i
                        best_ratio = ratio
            if leave == -1:
                return False
            piv = tab[leave][enter]
            tab[leave] = [x / piv for x in tab[leave]]
            for i in range(nrows + 1):
                if i != leave and tab[i][enter] != 0:
                    fac = tab[i][enter]
                    tab[i] = [tab[i][j] - fac * tab[leave][j] for j in range(len(tab[i]))]
            basis[leave] = enter

    run_simplex(tab, basis, num_cols)
    if tab[-1][-1] < 0:
        return None, None

    for i in range(num_rows):
        if basis[i] >= total_orig:
            piv_j = -1
            for j in range(total_orig):
                if tab[i][j] != 0:
                    piv_j = j
                    break
            if piv_j != -1:
                piv = tab[i][piv_j]
                tab[i] = [x / piv for x in tab[i]]
                for k in range(num_rows + 1):
                    if k != i and tab[k][piv_j] != 0:
                        fac = tab[k][piv_j]
                        tab[k] = [tab[k][j] - fac * tab[i][j] for j in range(len(tab[k]))]
                basis[i] = piv_j

    obj2 = [Fraction(0)] * (num_cols + 1)
    obj2[m] = Fraction(-1)
    for i in range(num_rows):
        if basis[i] == m:
            for j in range(num_cols + 1):
                obj2[j] += tab[i][j]
    tab[-1] = obj2
    run_simplex(tab, basis, total_orig)
    sol = [Fraction(0)] * total_orig
    for i in range(num_rows):
        if basis[i] < total_orig:
            sol[basis[i]] = tab[i][-1]
    return sol[m], sol[:m]

D4_adj = [{1, 3}, {2}, {0}, {1}]
C3_adj = [{1}, {2}, {0}]
P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
C5_adj = [{(i + 1) % 5} for i in range(5)]
I2_adj = [set(), set()]
K2_adj = [{1}, {0}]

for name, H_n, H_adj in [("C3", 3, C3_adj), ("C5", 5, C5_adj), ("P7", 7, P7_adj), ("I2", 2, I2_adj), ("K2<->", 2, K2_adj)]:
    N, adj = substitute(4, D4_adj, 2, H_n, H_adj)
    qks = find_qks(N, adj)
    print(f"=== D4[v2 <- {name}] (N={N}, #QKs={len(qks)}) ===")
    for mode in ["jss", "jss_sym", "joint_sim", "strong_sim", "plain_sim"]:
        t, mu = solve_lp_max_t(N, qks, mode)
        print(f"  {mode:10s}: t* = {t}")
    if len(qks) <= 10:
        for Q, Np in qks:
            print("    QK:", sorted(Q), "N+[Q]:", sorted(Np))
