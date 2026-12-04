#!/usr/bin/env python3
"""
Exact integer / fractions.Fraction verification suite for:
  scratch/sqk-lane-r1-existcl-and-copositive-d3/
Zero floating-point approximations in any theorem or counterexample certificate.
"""
from fractions import Fraction


def solve_game_exact(A):
    """Exact rational maximin value of matrix A (m x k): max t s.t. A p >= t, sum p = 1, p >= 0."""
    m, k = len(A), len(A[0])
    cols = m + k
    tab = []
    for j in range(k):
        row = ([A[i][j] + Fraction(1) for i in range(m)]
               + [Fraction(1 if c == j else 0) for c in range(k)]
               + [Fraction(1)])
        tab.append(row)
    tab.append([Fraction(-1)] * m + [Fraction(0)] * k + [Fraction(0)])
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
        assert leave != -1, "Unbounded LP"
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(k + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
    return Fraction(1) / tab[k][cols] - Fraction(1)


def eval_tournament_exact(n, out, w):
    """Exact Fraction evaluation of R1, Exist-CL, R_in_kstar, R_min_inB on a strict tournament."""
    for i in range(n):
        assert i not in out[i]
        for j in range(i + 1, n):
            assert (j in out[i]) ^ (i in out[j]), f"Not a strict tournament on ({i},{j})"
    W = sum(w)
    assert W > 0
    covD = [Fraction(w[u] + sum(w[x] for x in out[u]), W) for u in range(n)]
    max_cov = max(covD)
    kstars = [u for u in range(n) if covD[u] == max_cov]
    B = [u for u in range(n) if covD[u] < Fraction(1, 2)]

    best_lift = []
    for v in range(n):
        H = [u for u in range(n) if u != v and u not in out[v]]
        if not H:
            best_lift.append(Fraction(1))
            continue
        Hset = set(H)
        WH = sum(w[u] for u in H)
        bl = Fraction(0)
        for q in H:
            oq = out[q] & Hset
            r2 = {q} | oq
            for z in oq:
                r2 |= (out[z] & Hset)
            if r2 == Hset:
                cH = w[q] + sum(w[u] for u in oq)
                if 2 * cH >= WH and covD[q] > bl:
                    bl = covD[q]
        best_lift.append(bl)

    r1 = min(max(best_lift[v] for v in ({k} | out[k])) for k in kstars)
    r_in = min(max(best_lift[v] for v in range(n) if v == k or k in out[v]) for k in kstars)
    exist_cl = max(best_lift)
    return kstars, r1, exist_cl, r_in


def build_paley(p):
    qr = {(x * x) % p for x in range(1, p)}
    out = [set() for _ in range(p)]
    for i in range(p):
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                out[i].add(j)
    return out


def verify_target_1():
    print("=== TARGET 1: Sharp Refutation of R1 on Strict Tournaments (Zero Digons) ===")

    # 1A: Smallest witness T^{R1}_{26} (n = 26, P_7 + k*=7 + 18 killers in N^-(7))
    C_out = build_paley(7)
    C_out.append(set())  # vertex 7 = k*
    for j in [0, 1, 2, 4]:
        C_out[7].add(j)
    for j in [3, 5, 6]:
        C_out[j].add(7)

    Np7 = {7} | C_out[7]
    killers = []
    for v in sorted(Np7):
        Hc = set(range(8)) - ({v} | C_out[v])
        for u in sorted(Hc):
            # Drop redundant killer (v=0, u=7): in H_0, vertex 7 has 0 out-neighbors in P_7 cap H_0 = {3,5,6}
            if v == 0 and u == 7:
                continue
            S = {7, v, u} | (C_out[u] & Hc)
            killers.append((v, u, S))
    m = len(killers)
    assert m == 18
    n26 = 8 + m
    assert n26 == 26
    req = [set() for _ in range(m)]
    for i in range(m):
        vi, ui, Si = killers[i]
        for j in range(m):
            if i != j and (vi in killers[j][2]) and (ui not in killers[j][2]):
                req[i].add(j)
    for i in range(m):
        for j in req[i]:
            assert i not in req[j], "Mutual conflict!"
    out26 = [set() for _ in range(n26)]
    for i in range(8):
        out26[i] |= C_out[i]
    for idx, (v, u, S) in enumerate(killers):
        z = 8 + idx
        for c in range(8):
            if c in S:
                out26[z].add(c)
            else:
                out26[c].add(z)
    for i in range(m):
        for j in range(i + 1, m):
            if j in req[i]:
                out26[8 + i].add(8 + j)
            elif i in req[j]:
                out26[8 + j].add(8 + i)
            else:
                out26[8 + i].add(8 + j)

    # Case (i): uniform on P_7
    ks1, r1_1, ex1, rin1 = eval_tournament_exact(n26, out26, [1] * 7 + [0] + [0] * m)
    assert r1_1 == Fraction(3, 7) and ex1 == Fraction(4, 7) and rin1 == Fraction(4, 7)
    # Case (ii): unique k* = 7
    w_uniq = [11 if i in {0, 1, 2, 4} else 10 for i in range(7)] + [1] + [0] * m
    ks2, r1_2, ex2, rin2 = eval_tournament_exact(n26, out26, w_uniq)
    assert ks2 == [7] and r1_2 == Fraction(34, 75) and r1_2 < Fraction(1, 2) and ex2 == Fraction(44, 75)
    # Case (iii): strictly positive weights w > 0 AND unique k* = 7
    w_pos = [1100 if i in {0, 1, 2, 4} else 1000 for i in range(7)] + [100] + [1] * m
    ks3, r1_3, ex3, rin3 = eval_tournament_exact(n26, out26, w_pos)
    assert ks3 == [7] and r1_3 < Fraction(1, 2) and ex3 >= Fraction(1, 2)
    print(f"  [PASS] Thm 1.1a (T^R1_26, n=26, strict tournament, zero digons):")
    print(f"         uniform P_7: R1={r1_1} < 1/2, Exist-CL={ex1}, R_in={rin1}")
    print(f"         unique k*=7: R1={r1_2} < 1/2, Exist-CL={ex2}")
    print(f"         strictly positive w>0 & unique k*=7: R1={r1_3} ({float(r1_3):.5f}) < 1/2, Exist-CL={ex3}")

    # 1B: Direct Paley family T^{R1}(P_11) (n = 41, no extra k* vertex, asymptotic (p+9)/(4p) -> 1/4)
    p = 11
    P11 = build_paley(p)
    Np0 = {0} | P11[0]
    k11 = []
    for v in sorted(Np0):
        Hc = set(range(p)) - ({v} | P11[v])
        for u in sorted(Hc):
            S = {0, v, u} | (P11[u] & Hc)
            k11.append((v, u, S))
    m11 = len(k11)
    n41 = p + m11
    assert n41 == 41
    req11 = [set() for _ in range(m11)]
    for i in range(m11):
        vi, ui, Si = k11[i]
        for j in range(m11):
            if i != j and (vi in k11[j][2]) and (ui not in k11[j][2]):
                req11[i].add(j)
    for i in range(m11):
        for j in req11[i]:
            assert i not in req11[j]
    out41 = [set() for _ in range(n41)]
    for i in range(p):
        out41[i] |= P11[i]
    for idx, (v, u, S) in enumerate(k11):
        z = p + idx
        for c in range(p):
            if c in S:
                out41[z].add(c)
            else:
                out41[c].add(z)
    for i in range(m11):
        for j in range(i + 1, m11):
            if j in req11[i]:
                out41[p + i].add(p + j)
            elif i in req11[j]:
                out41[p + j].add(p + i)
            else:
                out41[p + i].add(p + j)

    ks_u, r1_u, ex_u, _ = eval_tournament_exact(n41, out41, [1] * p + [0] * m11)
    assert r1_u == Fraction(5, 11) and ex_u == Fraction(6, 11)
    w41_pos = [1100 if i in P11[0] else 1000 for i in range(p)] + [1] * m11
    ks_p, r1_p, ex_p, _ = eval_tournament_exact(n41, out41, w41_pos)
    assert ks_p == [0] and r1_p == Fraction(2658, 5765) and r1_p < Fraction(1, 2) and ex_p == Fraction(6319, 11530)
    print(f"  [PASS] Thm 1.1b (T^R1(P_11), n=41, strict tournament, zero digons):")
    print(f"         uniform P_11: R1={r1_u} = (11+9)/44 < 1/2, Exist-CL={ex_u}")
    print(f"         strictly positive w>0 & unique k*=0: R1={r1_p} < 1/2, Exist-CL={ex_p}")


def analyze_d3(n, out):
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
    assert max(len(M[u]) for u in range(n)) <= 3
    assert all(len(M[u] & M[x]) == 0 for u in range(n) for x in M[u])
    assert all(len(M[u] & inn[b]) >= 1 for u in range(n) for b in B[u])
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


def verify_target_2():
    print("\n=== TARGET 2: Sharp Refutation of Full-H Copositivity on Delta(D_bar)<=3, alpha<=2 ===")

    # 2A: W30_noncop (n = 30, oriented / zero digons, B(u) subseteq S_ok, M(b) cap T = empty, k_u = 2)
    n = 30
    out = [set() for _ in range(n)]
    non_edges = set()

    def add_ne(u, v):
        non_edges.add((min(u, v), max(u, v)))

    for u, ms, h in [(0, [3, 4, 5], 24), (1, [6, 7, 8], 25), (2, [9, 10, 11], 26)]:
        for m in ms:
            add_ne(u, m)
            add_ne(h, m)
    for x in [12, 13, 14]:
        for y in [18, 19, 20]:
            add_ne(x, y)
    for x in [15, 16, 17]:
        for y in [21, 22, 23]:
            add_ne(x, y)

    def add_arc(u, v):
        assert u != v and (min(u, v), max(u, v)) not in non_edges and u not in out[v]
        out[u].add(v)

    def try_add(u, v):
        if u == v or (min(u, v), max(u, v)) in non_edges or u in out[v] or v in out[u]:
            return
        out[u].add(v)

    for a, b, c in [(3, 4, 5), (6, 7, 8), (9, 10, 11), (18, 19, 20), (21, 22, 23)]:
        add_arc(a, b); add_arc(b, c); add_arc(c, a)
    for ut, (m0, m1, m2), x1, x2 in [
        (0, [3, 4, 5], 12, 13),
        (1, [6, 7, 8], 14, 15),
        (2, [9, 10, 11], 16, 17),
    ]:
        add_arc(x1, ut); add_arc(x2, ut)
        add_arc(m0, x1); add_arc(x1, m1); add_arc(x1, m2)
        add_arc(m1, x2); add_arc(x2, m2); add_arc(x2, m0)
    add_arc(0, 1); add_arc(0, 2); add_arc(1, 2)
    for x in [14, 15, 16, 17]: add_arc(0, x)
    for x in [16, 17]: add_arc(1, x)
    for x in [12, 13]: add_arc(x, 1); add_arc(x, 2)
    for x in [14, 15]: add_arc(x, 2)
    for u in [0, 1, 2]:
        for y in range(18, 24): add_arc(u, y)
    for x in [12, 13]:
        for v in [14, 15, 16, 17, 21, 22, 23]: add_arc(x, v)
    for x in [14, 15]:
        for v in [16, 17]: add_arc(x, v)
    for y in [21, 22, 23]: add_arc(14, y)
    for y in [18, 19, 20]: add_arc(15, y)
    for x in [16, 17]:
        for y in [18, 19, 20]: add_arc(x, y)
    add_arc(1, 28)
    for v in [0, 12, 13]: add_arc(28, v)
    for v in [14, 15, 16, 17]: add_arc(v, 28)
    for v in range(3, 12): try_add(28, v)
    add_arc(2, 29)
    for v in [0, 1, 12, 13, 14, 15]: add_arc(29, v)
    for v in [16, 17]: add_arc(v, 29)
    for v in range(3, 12): try_add(29, v)
    add_arc(28, 29); add_arc(28, 2)
    for v in list(range(24)) + [28, 29]: try_add(v, 27)
    for h in [24, 25, 26]: add_arc(27, h)
    add_arc(24, 25); add_arc(25, 26); add_arc(26, 24)
    for h in [24, 25, 26]:
        for v in list(range(24)) + [28, 29]: try_add(h, v)
    for y in range(18, 24):
        for v in list(range(3, 12)) + [28, 29]: try_add(y, v)
    for x in range(12, 18):
        for m in range(3, 12): try_add(x, m)
    for m in range(6, 12): add_arc(0, m)
    for m in range(9, 12): add_arc(1, m)
    for m in [3, 4, 5]: add_arc(m, 1); add_arc(m, 2)
    for m in [6, 7, 8]: add_arc(m, 2)
    for i in range(n):
        for j in range(i + 1, n): try_add(i, j)

    dig, inn, M, B, S_ok, T = analyze_d3(n, out)
    assert dig == 0
    assert T == [0, 1, 2]
    assert B[0] == {12, 13} and B[1] == {14, 15} and B[2] == {16, 17}
    Sset = set(S_ok)
    assert all(B[u].issubset(Sset) for u in T)
    assert all((M[b] & set(T)) == set() for u in T for b in B[u])

    def Fh(v, x):
        if v == x or v in out[x]:
            return Fraction(1, 2)
        if v in M[x]:
            return Fraction(0)
        return Fraction(-1, 2)

    Q = [[Fh(v, u) if u in Sset else sum(Fh(v, b) for b in B[u]) / len(B[u])
          for u in range(n)] for v in range(n)]
    H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]

    w = [Fraction(4) if i in {0, 1, 2} else (Fraction(3) if 18 <= i <= 23 else Fraction(0))
         for i in range(n)]
    assert all(x >= 0 for x in w)
    quad = sum(w[i] * H[i][j] * w[j] for i in range(n) for j in range(n))
    assert quad == Fraction(-6)

    # Exact V x S_ok LP
    A_mat = [[Fraction(1) if (v == y or v in out[y]) else (Fraction(1, 2) if v in M[y] else Fraction(0))
              for y in S_ok] for v in range(n)]
    lp_val = solve_game_exact(A_mat)
    assert lp_val == Fraction(139, 241) and lp_val > Fraction(1, 2)

    print(f"  [PASS] Thm 2.1 (W30_noncop, n=30, oriented / zero digons): alpha<=2, Delta<=3, bcov=0,")
    print(f"         T={T}, B(u) subseteq S_ok (one-step, k_u=2), M(b) cap T = empty,")
    print(f"         EXACT w^T H w = {quad} < 0 at w_T=(4^3), w_Y=(3^6) >= 0 (REFUTES FULL-H COPOSITIVITY!),")
    print(f"         yet exact V x S_ok LP = {lp_val} ({float(lp_val):.6f}) > 1/2.")


if __name__ == "__main__":
    verify_target_1()
    verify_target_2()
    print("\nALL EXACT FRACTION VERIFICATION SUITES PASSED!")
