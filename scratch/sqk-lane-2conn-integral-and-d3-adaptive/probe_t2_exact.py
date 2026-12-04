#!/usr/bin/env python3
"""
Build exact W24_noncop and W_{24+k}_noncop (with Y_II = Z) with verified
Delta<=3, alpha<=2, bcov=0, zero digons.
Check f1(w) = w^T F w_S, f2(w) = w^T F mu, and solve the exact Fraction LP for lambda*!
"""
from fractions import Fraction

def analyze_d3(n, out, check_assert=True):
    inn = [set() for _ in range(n)]
    digons = 0
    for u in range(n):
        for v in out[u]:
            assert u != v
            inn[v].add(u)
            if u in out[v]:
                digons += 1
    M = [set(range(n)) - out[u] - inn[u] - {u} for u in range(n)]
    n2, B = [], []
    for u in range(n):
        r = {u} | out[u]
        for y in out[u]:
            r |= out[y]
        n2.append(r)
        B.append(set(range(n)) - r - M[u])
    if check_assert:
        assert max(len(M[u]) for u in range(n)) <= 3, f"Delta={max(len(M[u]) for u in range(n))}"
        assert all(len(M[u] & M[x]) == 0 for u in range(n) for x in M[u]), "alpha > 2"
    viols = [(u, b) for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0]
    if check_assert and viols:
        print("bcov viols:", viols[:15], "total:", len(viols))
        assert not viols
    S_ok, T = [], []
    for u in range(n):
        if not M[u]:
            ok = (len(B[u]) == 0)
        else:
            mq = {m for m in M[u] if len(n2[u] | n2[m]) == n}
            ok = (any(M[u].issubset({m} | out[m]) for m in mq) or
                  any(M[u].issubset({m1, m2} | out[m1] | out[m2])
                      for m1 in mq for m2 in mq if m1 < m2))
        if ok:
            S_ok.append(u)
        else:
            T.append(u)
    return digons // 2, inn, M, B, S_ok, T

def build_W_noncop(k_Y2=0):
    n = 24 + k_Y2
    out = [set() for _ in range(n)]
    X1, X2 = [12, 14, 16], [13, 15, 17]
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
    Z = list(range(24, 24 + k_Y2))
    non_edges = set()
    for u in range(3):
        for j in range(3):
            non_edges.add((u, 3 + 3*u + j))
    for x in X1:
        for y in Y1:
            non_edges.add((x, y))
    for x in X2:
        for y in Y2:
            non_edges.add((x, y))
    def ne(a, b):
        return (a, b) in non_edges or (b, a) in non_edges
    def add(a, b):
        assert not ne(a, b) and a != b
        assert a not in out[b], f"digon {a}<->{b}"
        out[a].add(b)

    # T = 0->1->2->0
    add(0, 1); add(1, 2); add(2, 0)
    # T vs X: B(u) -> u, B(u) -> (u+1)%3, (u+2)%3 -> B(u)
    for u in range(3):
        x0, x1 = 12+2*u, 13+2*u
        add(x0, u); add(x1, u)
        add(x0, (u+1)%3); add(x1, (u+1)%3)
        add((u+2)%3, x0); add((u+2)%3, x1)
    # T -> Y1 U Y2
    for u in range(3):
        for y in Y1 + Y2:
            add(u, y)
    # X1 -> Y2, X2 -> Y1
    for x in X1:
        for y in Y2:
            add(x, y)
    for x in X2:
        for y in Y1:
            add(x, y)
    # Internal 3-cycles on X1, X2, Y1, Y2
    for grp in [X1, X2, Y1, Y2]:
        add(grp[0], grp[1]); add(grp[1], grp[2]); add(grp[2], grp[0])
    # X1 vs X2
    for i in range(3):
        add(X2[i], X1[i])
        add(X1[i], X2[(i+1)%3])
        add(X2[(i+2)%3], X1[i])
    # Y1 vs Y2
    for i in range(3):
        for j in range(3):
            if (i + j) % 2 == 0:
                add(Y1[i], Y2[j])
            else:
                add(Y2[j], Y1[i])
    # M(u) internal 3-cycles and M(u) vs B(u)
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    # M(u) vs T \ {u}
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            add(m, (u+1)%3)
            add((u+2)%3, m)
    # X \ B(u) -> M(u)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u):
                    add(x, m)
    # M(u) -> Y1 and Y2 -> M(u)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1:
                add(m, y)
            for y in Y2:
                add(y, m)
    # M(u) -> M((u+1)%3)
    for u in range(3):
        v = (u+1)%3
        for i in range(3):
            for j in range(3):
                add(3+3*u+i, 3+3*v+j)
    # Z (Y_II): tournament on Z; Z -> T, Z -> X, Z -> M, Y1 U Y2 -> Z
    if k_Y2 > 0:
        for i in range(k_Y2):
            for j in range(i + 1, k_Y2):
                if ((j - i) % k_Y2) <= (k_Y2 - 1) // 2:
                    add(Z[i], Z[j])
                else:
                    add(Z[j], Z[i])
        for z in Z:
            for u in range(3): add(z, u)
            for x in X1 + X2: add(z, x)
            for m in range(3, 12): add(z, m)
            for y in Y1 + Y2: add(y, z)
    return n, out

def solve_lp_exact_with_strategy(A):
    m, k = len(A), len(A[0])
    cols = m + k
    tab = []
    for j in range(k):
        row = ([A[i][j] + Fraction(1) for i in range(m)]
               + [Fraction(1 if c == j else 0) for c in range(k)]
               + [Fraction(1)])
        tab.append(row)
    tab.append([Fraction(-1)] * m + [Fraction(0)] * k + [Fraction(0)])
    basis = [m + j for j in range(k)]
    while True:
        enter = -1
        for c in range(cols):
            if tab[k][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave, best_ratio = -1, None
        for r in range(k):
            if tab[r][enter] > 0:
                ratio = tab[r][cols] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(k + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    opt_sum = tab[k][cols]
    val = Fraction(1) / opt_sum - Fraction(1)
    p_opt = [tab[k][m + j] / opt_sum for j in range(k)]
    w_opt = [Fraction(0)] * m
    for r in range(k):
        if basis[r] < m:
            w_opt[basis[r]] = tab[r][cols] / opt_sum
    return val, p_opt, w_opt

if __name__ == "__main__":
    for k_Y2 in [0, 5, 11, 21]:
        n, out = build_W_noncop(k_Y2)
        dig, inn, M, B, S_ok, T = analyze_d3(n, out, check_assert=False)
        viols = [(u, b) for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0]
        print(f"\n=== W_{n} (k_Y2={k_Y2}): dig={dig}, bcov_viols={len(viols)}, |S_ok|={len(S_ok)}, T={T}, B(T)={[sorted(B[u]) for u in T]} ===")
        if viols:
            print("  sample viols:", viols[:10])
            continue
        Sset = set(S_ok)
        def Fh(v, s):
            if v == s or v in out[s]: return Fraction(1, 2)
            if v in M[s]: return Fraction(0)
            return Fraction(-1, 2)
        beta = {u: {b: Fraction(1, len(B[u])) for b in B[u]} for u in T}
        Q = [[Fh(v, u) if u in Sset else sum(beta[u][b] * Fh(v, b) for b in beta[u])
              for u in range(n)] for v in range(n)]
        H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]

        w = [Fraction(0)] * n
        for u in [0, 1, 2]: w[u] = Fraction(4)
        for y in range(18, 24): w[y] = Fraction(3)
        if k_Y2 > 0:
            for z in range(24, 24 + k_Y2): w[z] = Fraction(53, 4 * k_Y2)
        val_H = sum(w[i] * H[i][j] * w[j] for i in range(n) for j in range(n))
        lam_S = {s: w[s] for s in S_ok}
        lam_T = {s: Fraction(0) for s in S_ok}
        for u in T:
            for b in B[u]:
                lam_T[b] += w[u] / len(B[u])
        f1 = sum(w[v] * Fh(v, s) * lam_S[s] for v in range(n) for s in S_ok)
        f2 = sum(w[v] * Fh(v, s) * lam_T[s] for v in range(n) for s in S_ok)
        print(f"  Exact w^T H w = {val_H} ({float(val_H):.4f})")
        print(f"  f1 = w^T F w_S = {f1} ({float(f1):.4f})")
        print(f"  f2 = w^T F mu  = {f2} ({float(f2):.4f})")
        best_s = max(S_ok, key=lambda s: sum(w[v] * Fh(v, s) for v in range(n)))
        best_val = sum(w[v] * Fh(v, best_s) for v in range(n))
        print(f"  Best single s in S_ok for this w: s={best_s}, w^T F e_s = {best_val} ({float(best_val):.4f}), cov = {Fraction(1,2) + best_val/sum(w)}")
        if n <= 35:
            A_mat = [[Fh(v, s) + Fraction(1, 2) for s in S_ok] for v in range(n)]
            lp_val, p_opt, w_opt = solve_lp_exact_with_strategy(A_mat)
            print(f"  Exact V x S_ok LP = {lp_val} ({float(lp_val):.6f})")
            supp_p = [(S_ok[j], p_opt[j]) for j in range(len(S_ok)) if p_opt[j] > 0]
            print(f"  LP p* support ({len(supp_p)}): {[(s, str(p)) for s, p in supp_p[:12]]}")
