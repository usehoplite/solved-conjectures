#!/usr/bin/env python3
"""
Exact integer / Fraction verification suite for:
  scratch/sqk-lane-spectral-d3-and-p0/
Zero floating-point approximations in any theorem certificate.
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


def is_psd_exact(M):
    """Exact Fraction LDL^T check for symmetric matrix M: returns (is_psd, first_neg_or_min_pivot)."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    pivots = []
    for i in range(n):
        piv = A[i][i]
        pivots.append(piv)
        if piv < 0:
            return False, piv
        if piv == 0:
            for j in range(i + 1, n):
                if A[j][i] != 0:
                    return False, Fraction(-1)
            continue
        for j in range(i + 1, n):
            f = A[j][i] / piv
            for k in range(i, n):
                A[j][k] -= f * A[i][k]
    return True, min(pivots)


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


def verify_target_1():
    print("=== TARGET 1: Delta(D_bar)<=3, alpha(D)<=2 Structural & Spectral Refutations ===")

    # 1A: Theorem 1.1 — W20_allT (n=20, oriented / zero digons) refutes |B(u) cap S_ok| >= 1!
    n2 = 20
    out2 = [set() for _ in range(n2)]
    non_edges = set()
    for u0, ms in [(0, [1, 2, 3]), (18, [1, 2, 3]), (4, [6, 7, 8]),
                   (11, [6, 7, 8]), (5, [12, 13, 14]), (17, [12, 13, 14])]:
        for m in ms:
            non_edges.add((min(u0, m), max(u0, m)))

    def add_arc(u, v):
        assert (min(u, v), max(u, v)) not in non_edges
        out2[u].add(v)

    for a, b, c in [(1, 2, 3), (6, 7, 8), (12, 13, 14)]:
        add_arc(a, b); add_arc(b, c); add_arc(c, a)
    add_arc(4, 0); add_arc(5, 0)
    add_arc(1, 4); add_arc(4, 2); add_arc(4, 3)
    add_arc(2, 5); add_arc(5, 3); add_arc(5, 1)
    for v in [6, 7, 12, 13, 19]:
        add_arc(0, v)
    for v in [8, 9, 10, 11, 14, 15, 16, 17, 18]:
        add_arc(v, 0)
    add_arc(9, 4); add_arc(10, 4)
    add_arc(6, 9); add_arc(9, 7); add_arc(9, 8)
    add_arc(7, 10); add_arc(10, 8); add_arc(10, 6)
    add_arc(15, 5); add_arc(16, 5)
    add_arc(12, 15); add_arc(15, 13); add_arc(15, 14)
    add_arc(13, 16); add_arc(16, 14); add_arc(16, 12)
    for v in [11, 17, 18]:
        add_arc(19, v)
    add_arc(4, 19); add_arc(5, 19)
    add_arc(11, 17); add_arc(17, 18); add_arc(18, 11)
    for helper, excl in [(11, {6, 7, 8}), (17, {12, 13, 14}), (18, {1, 2, 3})]:
        for v in range(n2):
            if v != helper and v not in excl and helper not in out2[v] and v not in out2[helper]:
                add_arc(helper, v)
    for b in [9, 10, 15, 16, 4, 5]:
        for v in range(n2):
            if v != b and (min(b, v), max(b, v)) not in non_edges and v not in out2[b] and b not in out2[v]:
                add_arc(b, v)
    for u_i in range(n2):
        for v_i in range(u_i + 1, n2):
            if (u_i, v_i) not in non_edges and v_i not in out2[u_i] and u_i not in out2[v_i]:
                add_arc(u_i, v_i)

    dig, inn, M, B, S_ok, T = analyze_d3(n2, out2)
    assert dig == 0
    assert T == [0, 4, 5]
    assert B[0] == {4, 5}
    assert (B[0] & set(S_ok)) == set()
    A_mat = [[Fraction(1) if (v == y or v in out2[y]) else (Fraction(1, 2) if v in M[y] else Fraction(0))
              for y in S_ok] for v in range(n2)]
    lp20 = solve_game_exact(A_mat)
    assert lp20 == Fraction(15, 26)
    print(f"  [PASS] Thm 1.1 (W20_allT, n=20, oriented): alpha<=2, Delta<=3, bcov=0, T={T}, "
          f"B(0)={sorted(B[0])} subseteq T (|B(0) cap S_ok|=0!), exact V x S_ok LP = {lp20}.")

    # 1B: Theorem 1.2 — Oriented SharedBlockerStar(5) (n=29, oriented) refutes lambda_max(N) <= 1!
    d = 5
    n = 4 + 5 * d
    out = [set() for _ in range(n)]
    out[1].add(2); out[2].add(3); out[3].add(1)
    def idx(j, off): return 4 + 5 * j + off
    for j in range(d):
        u, a, c, e, x = [idx(j, t) for t in range(5)]
        out[a].add(c); out[c].add(e); out[e].add(a)
        out[u].add(0)
        for r in [1, 2, 3]: out[r].add(u)
        out[a].add(1); out[1].update([c, e])
        out[c].add(2); out[2].update([e, a])
        out[e].add(3); out[3].update([a, c])
        out[a].add(0); out[c].add(0); out[e].add(0)
        out[x].update([u, 1, 2, 3])
        out[0].add(x)
    for j in range(d):
        uj, aj, cj, ej, xj = [idx(j, t) for t in range(5)]
        for k in range(d):
            if j == k: continue
            uk, ak, ck, ek, xk = [idx(k, t) for t in range(5)]
            out[xj].update([uk, ak, ck, ek])
            out[aj].update([uk, ck])
            out[cj].update([uk, ek])
            out[ej].update([uk, ak])
            if ((k - j) % d) <= (d - 1) // 2:
                out[uj].add(uk); out[aj].add(ak); out[cj].add(ck); out[ej].add(ek); out[xj].add(xk)

    dig, inn, M, B, S_ok, T = analyze_d3(n, out)
    assert dig == 0
    assert T == [4, 9, 14, 19, 24]
    Sset = set(S_ok)
    def Fh(v, x):
        if v == x or v in out[x]: return Fraction(1, 2)
        if v in M[x]: return Fraction(0)
        return Fraction(-1, 2)
    beta = {u: {1: Fraction(1, 3), 2: Fraction(1, 3), 3: Fraction(1, 3)} for u in T}
    Q = [[Fh(v, u) if u in Sset else sum(beta[u][b] * Fh(v, b) for b in beta[u])
          for u in range(n)] for v in range(n)]
    H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]
    for i in range(n):
        assert H[i][i] == Fraction(1)
    I_minus_N = [[Fraction(1) if i == j else min(Fraction(0), H[i][j]) for j in range(n)] for i in range(n)]
    # Exact certificate that lambda_max(N) > 1: test vector v on {0} U T with v_0 = 5, v_{u_j} = 2
    # Wait: N_{0, u_j} = 1/2 for all 5 u_j in T!
    for u in T:
        assert H[0][u] == Fraction(-1, 2)
    # Check v^T (I - N) v < 0 for v_0 = 2, v_{u_j} = 1 (5 entries):
    # v^T I v = 4 + 5 = 9; v^T N v = 2 * 5 * (2 * 1 * 1/2) = 10 => v^T (I - N) v = -1 < 0!
    vec = [Fraction(2) if i == 0 else (Fraction(1) if i in T else Fraction(0)) for i in range(n)]
    quad_IN = sum(vec[i] * I_minus_N[i][j] * vec[j] for i in range(n) for j in range(n))
    assert quad_IN == Fraction(-1)
    psd_IN, piv_IN = is_psd_exact(I_minus_N)
    assert not psd_IN and piv_IN == Fraction(-1)
    psd_H, piv_H = is_psd_exact(H)
    assert not psd_H and piv_H == Fraction(-7, 12)
    A_mat = [[Fraction(1) if (v == y or v in out[y]) else (Fraction(1, 2) if v in M[y] else Fraction(0))
              for y in S_ok] for v in range(n)]
    lp29 = solve_game_exact(A_mat)
    assert lp29 == Fraction(113, 203)
    print(f"  [PASS] Thm 1.2 (Oriented SharedBlockerStar(5), n=29, oriented): alpha<=2, Delta<=3, bcov=0, "
          f"v^T(I-N)v = {quad_IN} < 0 (exact LDL^T pivot {piv_IN}), H non-PSD (pivot {piv_H}), "
          f"exact V x S_ok LP = {lp29}.")


def verify_target_2():
    print("\n=== TARGET 2: Sharp Refutations of P0, R0, P0_maxcovH on Tournaments & Semicomplete Digraphs ===")

    # 2A: Theorem 2.1 — T28 = T(P_7) (28-vertex TOURNAMENT, zero digons!)
    QR = {1, 2, 4}
    S_sets = []
    for v in range(7):
        ms = [(v + 3) % 7, (v + 5) % 7, (v + 6) % 7]
        for r in range(3):
            S_sets.append({v, ms[r], ms[(r + 1) % 3]})
    req = [set() for _ in range(21)]
    for i in range(21):
        v, r = i // 3, i % 3
        a = [(v + 3) % 7, (v + 5) % 7, (v + 6) % 7][r]
        for j in range(21):
            if i != j and (v in S_sets[j]) and (a not in S_sets[j]):
                req[i].add(j)
    # Zero mutual conflicts
    for i in range(21):
        for j in req[i]:
            assert i not in req[j]
    n = 28
    out = [set() for _ in range(n)]
    for i in range(7):
        for j in range(7):
            if i != j and ((j - i) % 7) in QR:
                out[i].add(j)
    for idx in range(21):
        for c in range(7):
            if c in S_sets[idx]: out[7 + idx].add(c)
            else: out[c].add(7 + idx)
    for i in range(21):
        for j in range(i + 1, 21):
            if j in req[i]: out[7 + i].add(7 + j)
            elif i in req[j]: out[7 + j].add(7 + i)
            else: out[7 + i].add(7 + j)
    # Verify strict tournament
    for i in range(n):
        for j in range(i + 1, n):
            assert (j in out[i]) ^ (i in out[j])

    def eval_tourn_exact(w):
        W = sum(w)
        best_lifts = []
        for v in range(n):
            H = [u for u in range(n) if u != v and u not in out[v]]
            Hset = set(H)
            WH = sum(w[u] for u in H)
            bl = Fraction(0)
            for q in H:
                oq = out[q] & Hset
                r2 = {q} | oq
                for z in oq: r2 |= (out[z] & Hset)
                if r2 == Hset:
                    cH = w[q] + sum(w[u] for u in oq)
                    if 2 * cH >= WH:
                        cD = Fraction(w[q] + sum(w[u] for u in out[q]), W)
                        if cD > bl: bl = cD
            best_lifts.append(bl)
        p0 = sum(Fraction(w[v], W) * best_lifts[v] for v in range(n))
        r0 = max(best_lifts[v] for v in range(n) if w[v] > 0)
        covs = [w[u] + sum(w[x] for x in out[u]) for u in range(n)]
        kstars = [u for u in range(n) if covs[u] == max(covs)]
        r1 = min(max(best_lifts[v] for v in ({k} | out[k])) for k in kstars)
        return p0, r0, r1

    p0_a, r0_a, r1_a = eval_tourn_exact([1] * 7 + [0] * 21)
    assert p0_a == Fraction(3, 7) and r0_a == Fraction(3, 7) and r1_a == Fraction(4, 7)
    p0_b, r0_b, r1_b = eval_tourn_exact([100] * 7 + [1] * 21)
    assert p0_b == Fraction(226952, 519841) and p0_b < Fraction(1, 2)
    print(f"  [PASS] Thm 2.1 (T28 = T(P_7), n=28, tournament / zero digons): "
          f"at w=(1^7,0^21) exact P0={p0_a}, R0={r0_a} < 1/2, R1={r1_a}; "
          f"at strictly positive w=(100^7,1^21) exact P0={p0_b} < 1/2.")

    # 2B: Theorem 2.2 — SC_6 (6-vertex semicomplete digraph with digons)
    k = 3
    n6 = 2 * k
    out6 = [set() for _ in range(n6)]
    w6 = [1] * k + [0] * k
    for i in range(k):
        for j in range(k):
            if i != j:
                out6[i].add(j)
                out6[k + i].add(k + j)
    for i in range(k):
        out6[k + i].add(i)
        for j in range(k):
            if j != i:
                out6[j].add(k + i)
    for i in range(n6):
        for j in range(i + 1, n6):
            assert (j in out6[i]) or (i in out6[j])
    bl6 = []
    for v in range(n6):
        H = [u for u in range(n6) if u != v and u not in out6[v]]
        Hset = set(H)
        WH = sum(w6[u] for u in H)
        bl = Fraction(0)
        for q in H:
            oq = out6[q] & Hset
            r2 = {q} | oq
            for z in oq: r2 |= (out6[z] & Hset)
            if r2 == Hset:
                cH = w6[q] + sum(w6[u] for u in oq)
                if 2 * cH >= WH:
                    cD = Fraction(w6[q] + sum(w6[u] for u in out6[q]), 3)
                    if cD > bl: bl = cD
        bl6.append(bl)
    p0_6 = sum(Fraction(w6[v], 3) * bl6[v] for v in range(n6))
    r0_6 = max(bl6[v] for v in range(k))
    assert p0_6 == Fraction(1, 3) and r0_6 == Fraction(1, 3) and max(bl6) == Fraction(1)
    print(f"  [PASS] Thm 2.2 (SC_6, n=6, semicomplete w/ digons): exact P0={p0_6}, R0={r0_6} < 1/2, Exist-CL=1.")


if __name__ == "__main__":
    verify_target_1()
    verify_target_2()
    print("\nALL EXACT FRACTION VERIFICATION SUITES PASSED!")
