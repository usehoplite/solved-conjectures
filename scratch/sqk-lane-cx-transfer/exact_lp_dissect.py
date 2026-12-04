#!/usr/bin/env python3
"""
Exact Fraction Primal & Dual LP dissector for C_x Fractional Handshaking
on hard strong-in-domination-free witnesses (G10_4col_empty_1cov, G11_cobip_empty_1cov, etc.).
"""
from fractions import Fraction
import sys

def build_digraph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v
        out[u].add(v)
        inn[v].add(u)
    return n, out, inn

def check_props(n, out, inn):
    sf = all(len(inn[v]) > 0 for v in range(n))
    strong_if = True
    weak_if = True
    outdom_f = True
    for u in range(n):
        for v in range(n):
            if u == v: continue
            if inn[u].issubset(inn[v]):
                weak_if = False
                if v in out[u]:
                    strong_if = False
            if (out[v] | {v}).issubset(out[u] | {u}):
                outdom_f = False
    oriented = all(not (v in out[u] and u in out[v]) for u in range(n) for v in range(u+1, n))
    return dict(sf=sf, strong_if=strong_if, weak_if=weak_if, outdom_f=outdom_f, oriented=oriented)

def npp(n, out, x):
    r = {x} | out[x]
    for y in out[x]:
        r |= out[y]
    return r

def enum_qks(n, out, inn):
    npps = [npp(n, out, i) for i in range(n)]
    all_v = set(range(n))
    qks = []
    def dfs(idx, cur, forbid, dom2):
        if idx == n:
            if dom2 == all_v:
                qks.append(frozenset(cur))
            return
        rem = [v for v in range(idx, n) if v not in forbid]
        pot = set(dom2)
        for v in rem:
            pot |= npps[v]
        if pot != all_v:
            return
        if idx not in forbid:
            nf = forbid | {idx} | out[idx] | inn[idx]
            dfs(idx + 1, cur | {idx}, nf, dom2 | npps[idx])
        dfs(idx + 1, cur, forbid | {idx}, dom2)
    dfs(0, set(), set(), set())
    return qks

def cov1(out, Q):
    r = set(Q)
    for q in Q:
        r |= out[q]
    return r

def exact_simplex_max(c, A, b):
    """
    Maximize c^T x subject to A x <= b, x >= 0 (exact Fraction, Bland's rule, Phase I + II).
    Returns (opt_val, x_sol, y_dual) where y_dual >= 0, A^T y >= c, b^T y = opt_val.
    """
    m = len(A)
    n = len(c)
    # Convert to equality with slacks s_0..s_{m-1} >= 0
    # If any b_i < 0, multiply row by -1 and add artificial variable
    # Actually standard two-phase tableau:
    # Rows 0..m-1: constraints; row m: objective
    # Columns: x_0..x_{n-1}, s_0..s_{m-1}, a_0..a_{k-1}, RHS
    art_rows = [i for i in range(m) if b[i] < 0]
    k = len(art_rows)
    tot_vars = n + m + k
    tab = [[Fraction(0)] * (tot_vars + 1) for _ in range(m + 1)]
    basis = [0] * m
    art_idx = 0
    for i in range(m):
        if b[i] >= 0:
            for j in range(n):
                tab[i][j] = Fraction(A[i][j])
            tab[i][n + i] = Fraction(1)
            tab[i][-1] = Fraction(b[i])
            basis[i] = n + i
        else:
            for j in range(n):
                tab[i][j] = -Fraction(A[i][j])
            tab[i][n + i] = Fraction(-1)
            tab[i][n + m + art_idx] = Fraction(1)
            tab[i][-1] = -Fraction(b[i])
            basis[i] = n + m + art_idx
            art_idx += 1

    def pivot(r, col):
        piv = tab[r][col]
        inv = Fraction(1) / piv
        row_r = tab[r]
        for j in range(len(row_r)):
            row_r[j] *= inv
        for i in range(len(tab)):
            if i == r: continue
            f = tab[i][col]
            if f != 0:
                row_i = tab[i]
                for j in range(len(row_i)):
                    row_i[j] -= f * row_r[j]
        basis[r] = col

    def run_simplex(ncols):
        while True:
            # Bland's rule: first column with negative reduced cost
            enter = -1
            for j in range(ncols):
                if tab[m][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(m):
                if tab[i][enter] > 0:
                    ratio = tab[i][-1] / tab[i][enter]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return False # unbounded
            pivot(leave, enter)

    if k > 0:
        # Phase I: minimize sum of artificials <=> maximize -sum a_r
        # Reduced cost row: tab[m][j] = +1 for art vars initially, then subtract basis art rows
        for j in range(tot_vars + 1):
            tab[m][j] = Fraction(0)
        for r in range(m):
            if basis[r] >= n + m:
                tab[m][basis[r]] = Fraction(1)
        for r in range(m):
            if basis[r] >= n + m:
                for j in range(tot_vars + 1):
                    tab[m][j] -= tab[r][j]
        ok = run_simplex(tot_vars)
        assert ok and tab[m][-1] == 0, f"Infeasible LP: Phase I obj = {tab[m][-1]}"
        # Remove any artificials still in basis
        for r in range(m):
            if basis[r] >= n + m:
                for j in range(n + m):
                    if tab[r][j] != 0:
                        pivot(r, j)
                        break

    # Phase II: maximize c^T x (so tab[m][j] = -c[j], then eliminate basic vars)
    for j in range(n + m):
        tab[m][j] = -Fraction(c[j]) if j < n else Fraction(0)
    for j in range(n + m, tot_vars):
        tab[m][j] = Fraction(0)
    tab[m][-1] = Fraction(0)
    for r in range(m):
        bc = basis[r]
        if tab[m][bc] != 0:
            f = tab[m][bc]
            for j in range(n + m):
                tab[m][j] -= f * tab[r][j]
            tab[m][-1] -= f * tab[r][-1]

    ok = run_simplex(n + m)
    assert ok, "Unbounded LP"
    x = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            x[basis[r]] = tab[r][-1]
    # Duals are in tab[m][n..n+m-1] (with sign flip for negated rows)
    y = [Fraction(0)] * m
    for i in range(m):
        val = tab[m][n + i]
        y[i] = val if b[i] >= 0 else -val
    return tab[m][-1], x, y

def solve_t0(n, out, inn, qks, x=0):
    n0p = {x} | out[x]
    m0 = set(range(n)) - n0p - inn[x]
    q1 = [Q for Q in qks if x in cov1(out, Q)]
    q1cov = [Q for Q in q1 if n0p.issubset(cov1(out, Q))]
    # Variables: t (idx 0), mu_0..mu_{K-1} (idx 1..K)
    K = len(q1)
    targets = [(y, Fraction(1)) for y in sorted(out[x])] + [(z, Fraction(2)) for z in sorted(m0)]
    # Maximize t s.t.
    # sum mu_k <= 1, -sum mu_k <= -1
    # t - sum_{k: v in cov1(Q_k)} mult * mu_k <= 0
    c = [Fraction(1)] + [Fraction(0)] * K
    A = []
    b = []
    A.append([Fraction(0)] + [Fraction(1)] * K); b.append(Fraction(1))
    A.append([Fraction(0)] + [Fraction(-1)] * K); b.append(Fraction(-1))
    covs = [cov1(out, Q) for Q in q1]
    for v, mult in targets:
        row = [Fraction(1)] + [-mult if v in covs[k] else Fraction(0) for k in range(K)]
        A.append(row); b.append(Fraction(0))
    val, sol, _ = exact_simplex_max(c, A, b)
    return val, len(q1), len(q1cov)

def solve_fh(n, out, inn, qks, use_cx=True):
    # Families F_x for each x
    fams = []
    for x in range(n):
        Bx = inn[x] - npp(n, out, x)
        if use_cx:
            Fx = [Q for Q in qks if (x in Q) or (len(Q & Bx) > 0)]
        else:
            Fx = [Q for Q in qks if x in cov1(out, Q)]
        fams.append(Fx)
    # Variables: v (idx 0), then mu_{x, k}
    offsets = []
    idx = 1
    for x in range(n):
        offsets.append(idx)
        idx += len(fams[x])
    nvars = idx
    c = [Fraction(1)] + [Fraction(0)] * (nvars - 1)
    A = []
    b = []
    # sum_k mu_{x, k} = 1
    for x in range(n):
        r1 = [Fraction(0)] * nvars
        r2 = [Fraction(0)] * nvars
        for k in range(len(fams[x])):
            r1[offsets[x] + k] = Fraction(1)
            r2[offsets[x] + k] = Fraction(-1)
        A.append(r1); b.append(Fraction(1))
        A.append(r2); b.append(Fraction(-1))
    # Pair constraints: v - Pr_x[y in N+[Q]] - Pr_y[x in N+[Q]] <= 0
    covs = [[cov1(out, Q) for Q in fams[x]] for x in range(n)]
    pairs = []
    for x in range(n):
        for y in range(x + 1, n):
            pairs.append((x, y))
            row = [Fraction(0)] * nvars
            row[0] = Fraction(1)
            for k in range(len(fams[x])):
                if y in covs[x][k]:
                    row[offsets[x] + k] = Fraction(-1)
            for k in range(len(fams[y])):
                if x in covs[y][k]:
                    row[offsets[y] + k] = Fraction(-1)
            A.append(row); b.append(Fraction(0))
    val, sol, dual = exact_simplex_max(c, A, b)
    # Extract mu_x
    mus = []
    for x in range(n):
        d = {}
        for k, Q in enumerate(fams[x]):
            p = sol[offsets[x] + k]
            if p > 0:
                d[Q] = p
        mus.append(d)
    # Extract W_{xy} from dual[2*n:]
    W = {}
    for idx_p, (x, y) in enumerate(pairs):
        w = dual[2 * n + idx_p]
        if w > 0:
            W[(x, y)] = w
    return val, mus, W, fams

def analyze_graph(name, n, arcs):
    n, out, inn = build_digraph(n, arcs)
    props = check_props(n, out, inn)
    qks = enum_qks(n, out, inn)
    t0, nq1, nq1cov = solve_t0(n, out, inn, qks, 0)
    print(f"=== {name} (n={n}, m={len(arcs)}, |Q|={len(qks)}) ===")
    print(f"Props: {props}")
    print(f"Vertex 0: N+(0)={sorted(out[0])}, B(0)={sorted(inn[0]-npp(n,out,0))}, M(0)={sorted(set(range(n))-{0}-out[0]-inn[0])}")
    print(f"  |Q1(0)|={nq1}, |Q1cov(0)|={nq1cov}, exact t(0) = {t0}")
    val_cx, mus, W, fams = solve_fh(n, out, inn, qks, use_cx=True)
    print(f"  exact val_FH(C_x) = {val_cx}")
    print(f"  Dual W support (sum={sum(W.values())}):")
    for (x, y), w in sorted(W.items()):
        print(f"    W[{x},{y}] = {w}  (arc: {'x->y' if y in out[x] else ('y->x' if x in out[y] else 'nonadj')})")
    print(f"  Primal mu_0 (in C_0):")
    for Q, p in sorted(mus[0].items(), key=lambda kv: sorted(kv[0])):
        print(f"    Q={sorted(Q)} (cov1={sorted(cov1(out, Q))}): prob={p}")
    # Check how each y in N+(0) is paid for!
    print(f"  Pair coverage for vertex 0:")
    for y in range(1, n):
        p0y = sum(p for Q, p in mus[0].items() if y in cov1(out, Q))
        py0 = sum(p for Q, p in mus[y].items() if 0 in cov1(out, Q))
        rel = 'N+(0)' if y in out[0] else ('B(0)' if y in (inn[0]-npp(n,out,0)) else ('A(0)' if y in inn[0] else 'M(0)'))
        print(f"    (0, {y:2d}) [{rel:5s}]: Pr_0[{y}]={str(p0y):>5s} + Pr_{y}[0]={str(py0):>5s} = {p0y+py0}")
    print()

if __name__ == "__main__":
    # 1. G10_4col_empty_1cov (n=10, 4-colorable, weak-indom-free, outdom-free)
    arcs_g10 = [
        (0,1), (0,2), (0,3),
        (4,0), (5,0), (6,0),
        (4,1), (4,2), (5,2), (5,3), (6,3), (6,1),
        (7,4), (8,5), (9,6),
        (7,8), (8,9), (9,7),
        (1,7), (2,8), (3,9),
    ]
    analyze_graph("G10_4col_empty_1cov", 10, arcs_g10)

    # 2. G11_cobip_empty_1cov: S1 = {0,1,2,3,10}, S2 = {4,5,6,7,8,9}
    # On S1: 0->1,2,3; 10->0; 1->2->3->1; 1,2,3->10 (so 10 is in A(0), 10->0, and 1->10 etc.)
    # Wait: 10->4,5,6 so 4,5,6 have in-neighbor 10 in N^-(0) cap S1!
    # On S2: 4->5->6->4; 7->8->9->7; 7->4, 8->5, 9->6;
    # For remaining pairs in S2: 4->8,9? Wait: if 4->8, then 7->4->8 (ok); if 4->9, then 7->4->9 (ok).
    # Make sure no m in {7,8,9} 2-dominates all of {4,5,6}!
    # If 7->4, 4->5, and 5->6, then 7 2-dominates 4 and 5 (NOT 6 if 7->6 is absent and 8->6 is absent!).
    # So in S2: 6->7, 4->8, 5->9 (wait: if 6->7, then 7 doesn't beat 6; 4->8, 5->9, and 5->7, 6->8, 4->9!).
    # Check 7's out-neighbors in S2: 7->4 and 7->8.
    # Out-neighbors of 4 in S2: 4->5, 4->8, 4->9.
    # Out-neighbors of 8 in S2: 8->5, 8->9.
    # So 7 2-dominates {7, 4, 8, 5, 9} -> MISSES 6!!
    # By 3-fold symmetry: 8 misses 4, 9 misses 5!!
    arcs_g11 = [
        # S1 = {0,1,2,3,10} tournament
        (0,1), (0,2), (0,3), (10,0),
        (1,2), (2,3), (3,1),
        (1,10), (2,10), (3,10),
        # S2 = {4,5,6,7,8,9} tournament (3-fold symmetric!)
        (4,5), (5,6), (6,4),
        (7,8), (8,9), (9,7),
        (7,4), (8,5), (9,6),
        (4,8), (5,9), (6,7),
        (4,9), (5,7), (6,8),
        # Cross arcs: B(0)={4,5,6}->0, partial 1-cov of {1,2,3}, and 1->7, 2->8, 3->9
        (4,0), (5,0), (6,0),
        (4,1), (4,2), (5,2), (5,3), (6,3), (6,1),
        (1,7), (2,8), (3,9),
        (10,4), (10,5), (10,6),
    ]
    analyze_graph("G11_cobip_empty_1cov", 11, arcs_g11)
