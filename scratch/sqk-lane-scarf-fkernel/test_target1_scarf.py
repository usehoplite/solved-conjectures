#!/usr/bin/env python3
"""
Exact Scarf's Lemma solver + Aharoni-Holzman Fractional Kernel (S1)
and Direct Quasi-Kernel Scarf (S2) experiments.
All linear algebra uses exact fractions.Fraction.
"""
from fractions import Fraction
import random

# ---------------- Exact Two-Phase Simplex ----------------

def exact_lp_min(c, A_ub, b_ub, A_eq=None, b_eq=None):
    n_var = len(c)
    if A_eq is None:
        A_eq, b_eq = [], []
    m_ub = len(A_ub)
    m_eq = len(A_eq)
    m = m_ub + m_eq
    total_orig = n_var + m_ub
    art_cols = []
    basis = []
    mat = []
    rhs = []
    for i in range(m_ub):
        row = [Fraction(v) for v in A_ub[i]] + [Fraction(0)] * m_ub
        b = Fraction(b_ub[i])
        row[n_var + i] = Fraction(1)
        if b < 0:
            row = [-v for v in row]
            b = -b
            art_cols.append(i)
            basis.append(-1)
        else:
            basis.append(n_var + i)
        mat.append(row)
        rhs.append(b)
    for i in range(m_eq):
        row = [Fraction(v) for v in A_eq[i]] + [Fraction(0)] * m_ub
        b = Fraction(b_eq[i])
        if b < 0:
            row = [-v for v in row]
            b = -b
        art_cols.append(m_ub + i)
        basis.append(-1)
        mat.append(row)
        rhs.append(b)

    n_art = len(art_cols)
    n_tot = total_orig + n_art
    for r in range(m):
        mat[r].extend([Fraction(0)] * n_art)
    for k, r in enumerate(art_cols):
        col = total_orig + k
        mat[r][col] = Fraction(1)
        basis[r] = col

    def pivot(tab, basis, piv_r, piv_c):
        pv = tab[piv_r][piv_c]
        row_p = tab[piv_r]
        inv = Fraction(1) / pv
        for j in range(len(row_p)):
            row_p[j] *= inv
        for r in range(len(tab)):
            if r != piv_r and tab[r][piv_c] != 0:
                f = tab[r][piv_c]
                row_r = tab[r]
                for j in range(len(row_p)):
                    row_r[j] -= f * row_p[j]
        basis[piv_r] = piv_c

    def run_simplex(tab, basis, n_cols):
        m_rows = len(tab) - 1
        while True:
            enter = None
            for j in range(n_cols):
                if tab[m_rows][j] < 0:
                    enter = j
                    break
            if enter is None:
                return True
            leave = None
            best_ratio = None
            for r in range(m_rows):
                a = tab[r][enter]
                if a > 0:
                    ratio = tab[r][n_cols] / a
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                        best_ratio = ratio
                        leave = r
            if leave is None:
                return False
            pivot(tab, basis, leave, enter)

    if n_art > 0:
        tab = [mat[r] + [rhs[r]] for r in range(m)]
        obj = [Fraction(0)] * (n_tot + 1)
        for k in range(n_art):
            obj[total_orig + k] = Fraction(1)
        tab.append(obj)
        for r in range(m):
            if basis[r] >= total_orig:
                for j in range(n_tot + 1):
                    tab[m][j] -= tab[r][j]
        ok = run_simplex(tab, basis, n_tot)
        if not ok or -tab[m][n_tot] > 0:
            return None, None
        for r in range(m):
            if basis[r] >= total_orig:
                for j in range(total_orig):
                    if tab[r][j] != 0:
                        pivot(tab, basis, r, j)
                        break
        new_tab = []
        new_basis = []
        for r in range(m):
            if basis[r] >= total_orig:
                continue
            new_tab.append(tab[r][:total_orig] + [tab[r][n_tot]])
            new_basis.append(basis[r])
        tab = new_tab
        basis = new_basis
        m = len(tab)
    else:
        tab = [mat[r] + [rhs[r]] for r in range(m)]

    obj = [Fraction(c[j]) if j < n_var else Fraction(0) for j in range(total_orig)] + [Fraction(0)]
    tab.append(obj)
    for r in range(m):
        bcol = basis[r]
        if tab[m][bcol] != 0:
            f = tab[m][bcol]
            for j in range(total_orig + 1):
                tab[m][j] -= f * tab[r][j]
    ok = run_simplex(tab, basis, total_orig)
    if not ok:
        return None, None
    x = [Fraction(0)] * n_var
    for r in range(m):
        if basis[r] < n_var:
            x[basis[r]] = tab[r][total_orig]
    opt_val = sum(Fraction(c[j]) * x[j] for j in range(n_var))
    return opt_val, x

# ---------------- Exact Scarf's Lemma Pivoting Solver ----------------

def scarf_solve(A, b, prefs):
    m = len(b)
    n = len(A[0])
    N = m + n
    M = []
    for i in range(m):
        row = [Fraction(1 if j == i else 0) for j in range(m)] + [Fraction(A[i][j]) for j in range(n)]
        M.append(row)

    INF = 10**9
    rank = [[INF] * N for _ in range(m)]
    for i in range(m):
        for r_idx, j in enumerate(prefs[i]):
            assert M[i][m + j] > 0, f"Pref col {j} has A[{i}][{j}] == 0"
            rank[i][m + j] = r_idx
        rank[i][i] = len(prefs[i])

    U = [[0] * N for _ in range(m)]
    for i in range(m):
        U[i][i] = 0
        for k in range(m):
            if k != i:
                U[i][k] = 10**9 + k
        p_list = prefs[i]
        L = len(p_list)
        for idx, j in enumerate(p_list):
            U[i][m + j] = 10**6 + (L - idx)
        for j in range(n):
            if M[i][m + j] == 0:
                U[i][m + j] = 10**8 + j

    j_star = max(range(m, N), key=lambda col: U[0][col])
    C = list(range(m))
    O = list(range(1, m)) + [j_star]

    B_inv = [[Fraction(1 if r == c else 0) for c in range(m)] for r in range(m)]
    X_pert = [[Fraction(b[r])] + [Fraction(1 if c == r else 0) for c in range(m)] for r in range(m)]

    def cardinal_pivot(enter_col):
        d = [sum(B_inv[r][c] * M[c][enter_col] for c in range(m)) for r in range(m)]
        leave_r = None
        best_vec = None
        for r in range(m):
            if d[r] > 0:
                vec = [X_pert[r][k] / d[r] for k in range(m + 1)]
                if best_vec is None or vec < best_vec:
                    best_vec = vec
                    leave_r = r
        assert leave_r is not None, "Unbounded cardinal pivot!"
        leaving_col = C[leave_r]
        piv = d[leave_r]
        for c in range(m):
            B_inv[leave_r][c] /= piv
        for k in range(m + 1):
            X_pert[leave_r][k] /= piv
        for r in range(m):
            if r != leave_r and d[r] != 0:
                f = d[r]
                for c in range(m):
                    B_inv[r][c] -= f * B_inv[leave_r][c]
                for k in range(m + 1):
                    X_pert[r][k] -= f * X_pert[leave_r][k]
        C[leave_r] = enter_col
        return leaving_col

    def ordinal_pivot(drop_col):
        O_rem = [k for k in O if k != drop_col]
        u_rem = [min(U[i][k] for k in O_rem) for i in range(m)]
        argmin_rem = [min(O_rem, key=lambda k: U[i][k]) for i in range(m)]
        counts = {}
        for i, k in enumerate(argmin_rem):
            counts.setdefault(k, []).append(i)
        dup_rows = [rows for k, rows in counts.items() if len(rows) == 2]
        assert len(dup_rows) == 1, f"Expected unique dup row, got {counts}"
        r1, r2 = dup_rows[0]
        i_drop = r1 if U[r1][drop_col] < u_rem[r1] else r2
        r_other = r2 if i_drop == r1 else r1
        best_c = None
        best_val = -1
        for c in range(N):
            if c in O_rem:
                continue
            ok = True
            for i in range(m):
                if i != r_other and U[i][c] <= u_rem[i]:
                    ok = False
                    break
            if ok and U[r_other][c] > best_val:
                best_val = U[r_other][c]
                best_c = c
        assert best_c is not None, "Ordinal pivot failed!"
        O.remove(drop_col)
        O.append(best_c)
        return best_c

    enter_C = j_star
    steps = 0
    while True:
        steps += 1
        leave_C = cardinal_pivot(enter_C)
        if set(C) == set(O):
            break
        enter_C = ordinal_pivot(leave_C)
        if set(C) == set(O):
            break
        if steps > 100000:
            raise RuntimeError("Scarf pivoting exceeded 100000 steps")

    x = [Fraction(0)] * n
    for r in range(m):
        if C[r] >= m:
            x[C[r] - m] = X_pert[r][0]

    Ax = [sum(Fraction(A[i][j]) * x[j] for j in range(n)) for i in range(m)]
    for i in range(m):
        assert Ax[i] <= Fraction(b[i]), f"Feasibility violated at row {i}"
    B_real = [col - m for col in C if col >= m]
    for j in range(n):
        dominated = False
        for i in range(m):
            if A[i][j] > 0 and Ax[i] == Fraction(b[i]):
                if all(rank[i][m + k] <= rank[i][m + j] for k in B_real if A[i][k] > 0):
                    dominated = True
                    break
        assert dominated, f"Scarf dominance failed for column {j}!"
    return x, B_real, steps

# ---------------- Digraph Helpers ----------------

def make_digraph(n, arcs):
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            adj[u].add(v)
    return adj

def cycle_digraph(n):
    return make_digraph(n, [(i, (i + 1) % n) for i in range(n)])

def paley7():
    qr = {1, 2, 4}
    return make_digraph(7, [(i, (i + d) % 7) for i in range(7) for d in qr])

def d4_star():
    return make_digraph(4, [(0,1),(1,2),(2,3),(3,0),(0,2)])

def w5():
    return make_digraph(5, [(0,1),(1,2),(2,3),(3,0),(0,4),(4,2),(2,4)])

def all_transitive_cliques(adj):
    n = len(adj)
    cliques = []
    def dfs(path):
        cliques.append(tuple(path))
        for v in range(n):
            if v in path:
                continue
            if all(v in adj[u] for u in path):
                dfs(path + [v])
    for v in range(n):
        dfs([v])
    max_cliques = []
    clique_sets = [set(c) for c in cliques]
    for idx, c in enumerate(cliques):
        is_sub = False
        sc = clique_sets[idx]
        for idx2, c2 in enumerate(cliques):
            if len(c2) > len(c) and sc.issubset(clique_sets[idx2]):
                pos = {v: p for p, v in enumerate(c2)}
                if all(pos[c[t]] < pos[c[t+1]] for t in range(len(c)-1)):
                    is_sub = True
                    break
        if not is_sub:
            max_cliques.append(c)
    return max_cliques

def all_quasi_kernels(adj):
    n = len(adj)
    np = [adj[v] | {v} for v in range(n)]
    npp = [set(np[v]) for v in range(n)]
    for v in range(n):
        for u in adj[v]:
            npp[v] |= adj[u]
    qks = []
    all_v = set(range(n))
    def dfs(idx, cur, blocked, covered):
        if idx == n:
            if covered == all_v:
                qks.append(tuple(cur))
            return
        dfs(idx + 1, cur, blocked, covered)
        if idx not in blocked:
            if all(idx not in adj[u] and u not in adj[idx] for u in cur):
                dfs(idx + 1, cur + [idx], blocked | adj[idx], covered | npp[idx])
    dfs(0, [], set(), set())
    return qks

# ---------------- Target 1 (S1): Aharoni-Holzman Fractional Kernels ----------------

def test_s1():
    print("=== TARGET 1 (S1): Aharoni-Holzman Fractional Kernels ===")
    graphs = [
        ("C3", cycle_digraph(3)),
        ("C4", cycle_digraph(4)),
        ("C5", cycle_digraph(5)),
        ("D4*", d4_star()),
        ("W5", w5()),
        ("Paley7", paley7()),
    ]
    for k in [1, 3, 5]:
        p7 = paley7()
        arcs = [(u, v) for u in range(7) for v in p7[u]] + [(0, 7 + i) for i in range(k)]
        graphs.append((f"Paley7+{k}sinks", make_digraph(7 + k, arcs)))

    for name, adj in graphs:
        n = len(adj)
        cliques = all_transitive_cliques(adj)
        m = len(cliques)
        A = [[1 if v in K else 0 for v in range(n)] for K in cliques]
        b = [1] * m
        prefs = [list(K) for K in cliques]
        x_scarf, B_real, steps = scarf_solve(A, b, prefs)
        in_nb = [{u for u in range(n) if v in adj[u]} | {v} for v in range(n)]
        min_dom = min(sum(x_scarf[u] for u in in_nb[v]) for v in range(n))
        assert min_dom >= 1, f"AH out-domination failed on {name}!"

        A_ub = A + [[-1 if u in in_nb[v] else 0 for u in range(n)] for v in range(n)]
        b_ub = [1] * m + [-1] * n
        min_sum, x_min = exact_lp_min([1] * n, A_ub, b_ub)
        max_x0_neg, x_max0 = exact_lp_min([-1] + [0] * (n - 1), A_ub, b_ub)
        max_x0 = -max_x0_neg if max_x0_neg is not None else None
        print(f"{name:15s} (n={n:2d}, clq={m:2d}): Scarf sum(x)={str(sum(x_scarf)):>6s} (n/2={Fraction(n,2)}), "
              f"LP min sum(x)={str(min_sum):>6s}, max x_0={str(max_x0):>5s}, steps={steps}")
        if name.startswith("Paley7"):
            print(f"   Scarf x = {[str(v) for v in x_scarf]}")
            print(f"   LPmin x = {[str(v) for v in x_min]}")

# ---------------- Target 1 (S2): Direct Scarf on Q(D) ----------------

def test_s2():
    print("\n=== TARGET 1 (S2): Direct Scarf on Q(D) ===")
    graphs = [
        ("C3", cycle_digraph(3)),
        ("C4", cycle_digraph(4)),
        ("C5", cycle_digraph(5)),
        ("D4*", d4_star()),
        ("W5", w5()),
        ("Paley7", paley7()),
    ]
    rng = random.Random(42)
    for idx in range(5):
        n = 6 + (idx % 2)
        while True:
            arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.35]
            adj = make_digraph(n, arcs)
            if all(any(v in adj[u] for u in range(n)) for v in range(n)):
                break
        graphs.append((f"RandSF_{idx}(n={n})", adj))

    for name, adj in graphs:
        n = len(adj)
        qks = all_quasi_kernels(adj)
        nQ = len(qks)
        np_v = [adj[v] | {v} for v in range(n)]
        n_plus_Q = [set().union(*(np_v[u] for u in Q)) for Q in qks]

        A_fsqk = [[1 if v in Q else 0 for Q in qks] for v in range(n)]
        b = [1] * n
        if all(any(A_fsqk[v]) for v in range(n)):
            res_b = []
            for pname, keyfn in [
                ("small|Q|", lambda q: (len(qks[q]), q)),
                ("large|Q|", lambda q: (-len(qks[q]), q)),
                ("large|N+|", lambda q: (-len(n_plus_Q[q]), q)),
            ]:
                prefs = [sorted([q for q in range(nQ) if A_fsqk[v][q] > 0], key=keyfn) for v in range(n)]
                x, _, _ = scarf_solve(A_fsqk, b, prefs)
                sx = sum(x)
                max_p = max(sum(x[q] for q in range(nQ) if A_fsqk[v][q] > 0) for v in range(n)) / sx
                res_b.append(f"{pname}:sum={sx},maxP={max_p}")
            print(f"[S2b-FSQK] {name:15s} (|Q|={nQ:3d}): " + " | ".join(res_b))

        A_wlqk = [[1 if v in n_plus_Q[q] else 0 for q in range(nQ)] for v in range(n)]
        res_a = []
        for pname, keyfn in [
            ("inQ_first", lambda v, q: (0 if v in qks[q] else 1, -len(n_plus_Q[q]), q)),
            ("outN_first", lambda v, q: (1 if v in qks[q] else 0, -len(n_plus_Q[q]), q)),
        ]:
            prefs = [sorted([q for q in range(nQ) if A_wlqk[v][q] > 0], key=lambda q, v=v: keyfn(v, q)) for v in range(n)]
            x, _, _ = scarf_solve(A_wlqk, b, prefs)
            sx = sum(x)
            min_p = min(sum(x[q] for q in range(nQ) if A_wlqk[v][q] > 0) for v in range(n)) / sx
            res_a.append(f"{pname}:sum={sx},minP={min_p}")
        print(f"[S2a-WLQK] {name:15s} (|Q|={nQ:3d}): " + " | ".join(res_a))

if __name__ == "__main__":
    test_s1()
    test_s2()
