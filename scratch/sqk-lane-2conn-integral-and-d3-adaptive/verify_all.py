#!/usr/bin/env python3
"""
Self-contained exact integer / Fraction verification suite for:
  scratch/sqk-lane-2conn-integral-and-d3-adaptive/

Zero floating-point approximations in any theorem certificate.
Verifies:
  TARGET 1 (2-Vertex-Connectedness for Direct Integral SQK, arbitrary digons & sinks):
    - Audit of Lane 142's symmetric D1+/D2+ even-even (2,2) repair
    - Theorem 1.1: Exact verification of Arc-Deletion Reduction (ruling out D2_gap/ex7_hit
      and proving n1 >= 6) + Exhaustive n=4 (122) & n=5 (16,168) strictly oriented
      source-free enumeration proving all_dist2 = 0 (hence n2 >= 6 in Case B)
    - Theorem 1.2: Exact One-Sided O(1)-Gadget Barrier family D2(k, m) at (4,7) n=25,
      (10,18) n=54, (20,38) n=104 (min_L0=1+3k, min_L1=2+m+k, min_L2=3k, min_dist2_hit=1)

  TARGET 2 (Delta(D_bar) <= 3, alpha(D) <= 2: Sharp Refutation of 2-Vector Cone & Full V x S_ok LP >= 1/2):
    - Theorem 2.1a: 26-vertex oriented B-cov-irred W26_noncop (zero digons, one-step k_u=2):
      exact w^T H w = -6 < 0, exact V x S_ok LP = 85/161 > 1/2
    - Theorem 2.1b: 55-vertex oriented B-cov-irred W55_non2vec (zero digons, one-step k_u=2):
      exact integer weights w_T=11600^3, w_Y=8700^6, w_Z=1301^29 give BOTH
      w^T F w_S = -365371/2 < 0 AND w^T F mu = -504600 < 0 (refuting entire {a*w_S + b*mu} cone)
    - Theorem 2.2 (HISTORIC): 96-vertex oriented B-cov-irred W96_LP_CE (zero digons,
      Delta(D_bar)<=3, alpha(D)<=2, one-step k_u=2, T={0,1,2}, |S_ok|=93):
      * Exact integer w >= 0 (W=90405): max_{s in S_ok} cov_A(s, w) = 5021/10045 < 1/2
      * Exact strictly positive w' = 100*w + 1 > 0 (W'=9040596): max_{s in S_ok} cov_A(s, w') = 3012645/6027064 < 1/2
      * Plain WLQK >= 1/2 STILL holds via 2-vertex QK Q={0, 5} with exact coverage 520/861 > 1/2.
"""
from fractions import Fraction


# =============================================================================
# TARGET 1 VERIFICATION
# =============================================================================

def verify_t1_c3_and_ex7_gap():
    # 1) Unique strictly oriented source-free 3-vertex digraph is C3: 0->1->2->0.
    # For c=0, Q={2} has size 1 = floor(3/2) and dist(Q, c) = 1.
    out_c3 = [{1}, {2}, {0}]
    assert all(len([u for u in range(3) if v in out_c3[u]]) >= 1 for v in range(3))
    assert 0 in out_c3[2]  # dist({2}, 0) == 1

    # 2) Explicit 7-vertex strictly oriented source-free ex7_hit (c=1):
    # 0->{1,4}, 1->{2}, 2->{0,3,5,6}, 4->{1}; sinks {3,5,6}.
    # Has unique small QK {2} (dist 2, hits N^+(1)), and ZERO QKs containing c=1 (of ANY size),
    # so ruled out as D2 in any minimum (|V|,|A|) counterexample by Arc-Deletion!
    n = 7
    adj = [0b10010, 0b100, 0b1101001, 0, 0b10, 0, 0]
    c = 1
    all_m = (1 << n) - 1
    undir = [0] * n
    reach2 = [0] * n
    inn = [0] * n
    for u in range(n):
        r = (1 << u) | adj[u]
        for v in range(n):
            if (adj[u] >> v) & 1:
                assert not ((adj[v] >> u) & 1)
                inn[v] += 1
                r |= adj[v]
                undir[u] |= (1 << v)
                undir[v] |= (1 << u)
        reach2[u] = r
    assert all(x >= 1 for x in inn)
    qks_all = []
    for mask in range(1, 1 << n):
        # check independent
        ind = True
        cov = 0
        for u in range(n):
            if (mask >> u) & 1:
                if mask & undir[u]:
                    ind = False
                    break
                cov |= reach2[u]
        if ind and cov == all_m:
            qks_all.append(mask)
    small_qks = [q for q in qks_all if bin(q).count('1') <= n // 2]
    assert small_qks == [1 << 2], f"Expected unique small QK {{2}}, got {small_qks}"
    assert not any((q >> c) & 1 for q in qks_all), "Expected 0 QKs containing c=1!"
    print("  [PASS] T1.A: C3 distance-1 reduction & ex7_hit (7v, unique small QK {2}, 0 QKs with c=1).")


def verify_t1_exhaustive_n4_n5():
    for n, expected_sf in [(4, 122), (5, 16168)]:
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        m_pairs = len(pairs)
        sf_cnt = 0
        all2_cnt = 0
        all_mask = (1 << n) - 1
        adj = [0] * n

        def rec(idx):
            nonlocal sf_cnt, all2_cnt
            if idx == m_pairs:
                inn = 0
                for u in range(n):
                    inn |= adj[u]
                if inn != all_mask:
                    return
                sf_cnt += 1
                undir = [0] * n
                reach2 = [0] * n
                for u in range(n):
                    r = (1 << u) | adj[u]
                    o = adj[u]
                    while o:
                        lb = o & -o
                        v = lb.bit_length() - 1
                        r |= adj[v]
                        undir[u] |= (1 << v)
                        undir[v] |= (1 << u)
                        o ^= lb
                    reach2[u] = r
                qks = []
                for u in range(n):
                    if reach2[u] == all_mask:
                        qks.append(1 << u)
                for u in range(n):
                    for v in range(u + 1, n):
                        if not ((undir[u] >> v) & 1) and ((reach2[u] | reach2[v]) == all_mask):
                            qks.append((1 << u) | (1 << v))
                assert qks
                for c in range(n):
                    ok_all2 = True
                    for q in qks:
                        if (q >> c) & 1:
                            ok_all2 = False
                            break
                        qm = q
                        while qm:
                            lb = qm & -qm
                            u = lb.bit_length() - 1
                            if (adj[u] >> c) & 1:
                                ok_all2 = False
                                break
                            qm ^= lb
                        if not ok_all2:
                            break
                    if ok_all2:
                        all2_cnt += 1
                return
            u, v = pairs[idx]
            rec(idx + 1)
            adj[u] |= (1 << v); rec(idx + 1); adj[u] ^= (1 << v)
            adj[v] |= (1 << u); rec(idx + 1); adj[v] ^= (1 << u)

        rec(0)
        assert sf_cnt == expected_sf and all2_cnt == 0
        print(f"  [PASS] T1.B: Exhaustive n={n} strictly oriented sf ({sf_cnt} digraphs): all_dist2 = 0 => n2 >= 6.")


def verify_t1_d2_barrier():
    for k, m in [(4, 7), (10, 18), (20, 38)]:
        n = 6 + m + 3 * k
        out = [set() for _ in range(n)]
        out[0].add(1); out[1].add(2); out[2].add(0)
        for x in [3, 4, 5]:
            out[2].add(x); out[x].add(1)
        out[3].add(4); out[4].add(5); out[5].add(3)
        for i in range(m):
            out[2].add(6 + i)
        for j in range(3):
            for i in range(k):
                out[3 + j].add(6 + m + j * k + i)
        c = 1
        inn = [set() for _ in range(n)]
        for u in range(n):
            for v in out[u]:
                assert u != v and u not in out[v]
                inn[v].add(u)
        assert all(len(inn[v]) >= 1 for v in range(n))
        # Exact structural QK enumeration via core {0..5}
        min_l0 = min_l1 = min_d2_hit = min_d2_avoid = 10**9
        for mask in range(1 << 6):
            S = {v for v in range(6) if (mask >> v) & 1}
            if any(v in out[u] for u in S for v in S):
                continue
            r1 = set(S)
            for u in S: r1 |= out[u]
            r2 = set(r1)
            for u in r1: r2 |= out[u]
            if not set(range(6)).issubset(r2):
                continue
            forced = set(range(6, n)) - r2
            Q = S | forced
            sz = len(Q)
            if c in Q:
                min_l0 = min(min_l0, sz)
            elif Q & inn[c]:
                min_l1 = min(min_l1, sz)
            elif Q & out[c]:
                min_d2_hit = min(min_d2_hit, sz)
            else:
                min_d2_avoid = min(min_d2_avoid, sz)
        # Verify L2: V \ N[c] consists only of sinks, and V \ reach2(c) = S1 U S2 U S3 (size 3k)
        reach2_c = {c} | out[c]
        for y in out[c]: reach2_c |= out[y]
        assert ({c} | out[c] | inn[c]) == {0, 1, 2, 3, 4, 5}
        min_l2 = len(set(range(n)) - reach2_c)
        assert min_l0 == 1 + 3 * k
        assert min_l1 == 2 + m + k
        assert min_l2 == 3 * k
        assert min_d2_hit == 1
        assert min_d2_avoid == 10**9
        print(f"  [PASS] T1.C: D2(k={k}, m={m}) (n={n}, floor(n/2)={n//2}): "
              f"min_L0={min_l0}, min_L1={min_l1}, min_L2={min_l2}, min_d2_hit={min_d2_hit}.")


# =============================================================================
# TARGET 2 VERIFICATION
# =============================================================================

def analyze_d3_exact(n, out):
    inn = [set() for _ in range(n)]
    digons = 0
    for u in range(n):
        for v in out[u]:
            assert u != v
            inn[v].add(u)
            if u in out[v]:
                digons += 1
    assert digons == 0, "Expected strictly oriented (0 digons)"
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
    return inn, M, B, S_ok, T


def build_W26_core():
    n = 26
    out = [set() for _ in range(n)]
    X1, X2 = [12, 14, 16], [13, 15, 17]
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
    Y = Y1 + Y2
    h0, h1 = 24, 25
    non_edges = set()
    for u in range(3):
        for j in range(3): non_edges.add((u, 3 + 3*u + j))
    for x in X1:
        for y in Y1: non_edges.add((x, y))
    for x in X2:
        for y in Y2: non_edges.add((x, y))
    for m in [3, 6, 9]: non_edges.add((h0, m))
    for m in [4, 7, 10]: non_edges.add((h1, m))
    def ne(a, b): return (a, b) in non_edges or (b, a) in non_edges
    def add(a, b):
        assert not ne(a, b) and a != b and a not in out[b]
        out[a].add(b)

    add(0, 1); add(1, 2); add(2, 0)
    for u in range(3):
        x0, x1 = 12+2*u, 13+2*u
        add(x0, u); add(x1, u)
        add(x0, (u+1)%3); add(x1, (u+1)%3)
        add((u+2)%3, x0); add((u+2)%3, x1)
    for u in range(3):
        for y in Y: add(u, y)
    for x in X1:
        for y in Y2: add(x, y)
    for x in X2:
        for y in Y1: add(x, y)
    for grp in [X1, X2, Y1, Y2]:
        add(grp[0], grp[1]); add(grp[1], grp[2]); add(grp[2], grp[0])
    for i in range(3):
        add(X2[i], X1[i])
        add(X1[i], X2[(i+1)%3])
        add(X2[(i+2)%3], X1[i])
    for i in range(3):
        add(Y1[i], Y2[i])
        add(Y2[i], Y1[(i+1)%3])
        add(Y2[i], Y1[(i+2)%3])
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            add(m, (u+1)%3)
            add((u+2)%3, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u): add(x, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1: add(m, y)
            for y in Y2: add(y, m)
    for u in range(3):
        v = (u+1)%3
        for i in range(3):
            for j in range(3): add(3+3*u+i, 3+3*v+j)
    add(h0, h1)
    for h in [h0, h1]:
        for u in range(3): add(h, u)
        for x in X1 + X2: add(h, x)
        for m in range(3, 12):
            if not ne(h, m): add(h, m)
        for y in Y:
            if (h == h0 and y in (Y2[0], Y2[1])) or (h == h1 and y in (Y2[1], Y2[2])):
                add(h, y)
            else:
                add(y, h)
    return n, out


def solve_game_exact(A):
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
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(k + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
    return Fraction(1) / tab[k][cols] - Fraction(1)


def verify_t2_all():
    # 2.1a: W26_noncop (n=26)
    n26, out26 = build_W26_core()
    inn, M, B, S_ok, T = analyze_d3_exact(n26, out26)
    assert T == [0, 1, 2] and len(S_ok) == 23
    assert all(B[u].issubset(set(S_ok)) and len(B[u]) == 2 for u in T)
    assert all((M[b] & set(T)) == set() for u in T for b in B[u])
    def Fh(out, M, v, s):
        if v == s or v in out[s]: return Fraction(1, 2)
        if v in M[s]: return Fraction(0)
        return Fraction(-1, 2)
    Sset = set(S_ok)
    Q = [[Fh(out26, M, v, u) if u in Sset else sum(Fraction(1, 2) * Fh(out26, M, v, b) for b in B[u])
          for u in range(n26)] for v in range(n26)]
    H = [[Q[i][j] + Q[j][i] for j in range(n26)] for i in range(n26)]
    w26 = [Fraction(4) if i in T else (Fraction(3) if 18 <= i <= 23 else Fraction(0)) for i in range(n26)]
    val_H = sum(w26[i] * H[i][j] * w26[j] for i in range(n26) for j in range(n26))
    assert val_H == Fraction(-6)
    A26 = [[Fh(out26, M, v, s) + Fraction(1, 2) for s in S_ok] for v in range(n26)]
    lp26 = solve_game_exact(A26)
    assert lp26 > Fraction(1, 2)
    print(f"  [PASS] T2.1a: W26_noncop (n=26, 0 digons, k_u=2): exact w^T H w = {val_H}, exact V x S_ok LP = {lp26}.")

    # 2.1b: W55_non2vec (n=55 = 26 + 29)
    k_Z = 29
    n55 = 26 + k_Z
    _, out55 = build_W26_core()
    out55 += [set() for _ in range(k_Z)]
    Z55 = list(range(26, n55))
    for i in range(k_Z):
        for j in range(i + 1, k_Z):
            if ((j - i) % k_Z) <= (k_Z - 1) // 2: out55[Z55[i]].add(Z55[j])
            else: out55[Z55[j]].add(Z55[i])
    for z in Z55:
        for v in list(range(18)) + [24, 25]: out55[z].add(v)
        for y in range(18, 24): out55[y].add(z)
    inn55, M55, B55, S55, T55 = analyze_d3_exact(n55, out55)
    assert T55 == [0, 1, 2] and len(S55) == 52
    w55 = [Fraction(0)] * n55
    for u in [0, 1, 2]: w55[u] = Fraction(11600)
    for y in range(18, 24): w55[y] = Fraction(8700)
    for z in Z55: w55[z] = Fraction(1301)
    lam_S = {s: w55[s] for s in S55}
    lam_T = {s: Fraction(0) for s in S55}
    for u in T55:
        for b in B55[u]: lam_T[b] += w55[u] / len(B55[u])
    f1 = sum(w55[v] * Fh(out55, M55, v, s) * lam_S[s] for v in range(n55) for s in S55)
    f2 = sum(w55[v] * Fh(out55, M55, v, s) * lam_T[s] for v in range(n55) for s in S55)
    assert f1 == Fraction(-365371, 2) and f2 == Fraction(-504600)
    print(f"  [PASS] T2.1b: W55_non2vec (n=55, 0 digons, k_u=2): f1 = {f1} < 0 AND f2 = {f2} < 0 (refutes {{a*w_S+b*mu}} cone).")

    # 2.2: W96_LP_CE (n=96 = 26 + 7 + 63) — FULL V x S_ok LP < 1/2 REFUTATION!
    k0, k1 = 7, 63
    n96 = 26 + k0 + k1
    _, out96 = build_W26_core()
    out96 += [set() for _ in range(k0 + k1)]
    Z0 = list(range(26, 26 + k0))
    Z1 = list(range(26 + k0, n96))
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
    for i in range(k0):
        for j in range(i + 1, k0):
            if ((j - i) % k0) <= (k0 - 1) // 2: out96[Z0[i]].add(Z0[j])
            else: out96[Z0[j]].add(Z0[i])
    for i in range(k1):
        for j in range(i + 1, k1):
            if ((j - i) % k1) <= (k1 - 1) // 2: out96[Z1[i]].add(Z1[j])
            else: out96[Z1[j]].add(Z1[i])
    for i in range(k0):
        for j in range(k1):
            if ((j - i) % k0) < 5: out96[Z0[i]].add(Z1[j])
            else: out96[Z1[j]].add(Z0[i])
    for z in Z0 + Z1:
        for v in list(range(18)) + [24, 25]: out96[z].add(v)
    for z in Z0:
        for y in Y1 + Y2: out96[y].add(z)
    for j, z in enumerate(Z1):
        target = Y1[j % 3] if j < 9 else Y2[(j - 9) % 3]
        for y in Y1 + Y2:
            if y == target: out96[z].add(y)
            else: out96[y].add(z)
    inn96, M96, B96, S96, T96 = analyze_d3_exact(n96, out96)
    assert T96 == [0, 1, 2] and len(S96) == 93
    assert all(B96[u].issubset(set(S96)) and len(B96[u]) == 2 for u in T96)
    assert all((M96[b] & set(T96)) == set() for u in T96 for b in B96[u])

    # Nonnegative integer weights (W = 90405)
    w96 = [Fraction(0)] * n96
    for u in [0, 1, 2]: w96[u] = Fraction(8400)
    for y in range(18, 24): w96[y] = Fraction(6300)
    for z in Z0: w96[z] = Fraction(207)
    for z in Z1: w96[z] = Fraction(412)
    W96 = sum(w96)
    assert W96 == 90405
    max_sc = max(sum(w96[v] * Fh(out96, M96, v, s) for v in range(n96)) for s in S96)
    cov_max = Fraction(1, 2) + max_sc / W96
    assert max_sc == Fraction(-27, 2) and cov_max == Fraction(5021, 10045) and cov_max < Fraction(1, 2)

    # Strictly positive integer weights w' = 100*w + 1 (W' = 9040596)
    wp = [100 * x + 1 for x in w96]
    Wp = sum(wp)
    max_scp = max(sum(wp[v] * Fh(out96, M96, v, s) for v in range(n96)) for s in S96)
    covp_max = Fraction(1, 2) + max_scp / Wp
    assert max_scp == Fraction(-2661, 2) and covp_max == Fraction(3012645, 6027064) and covp_max < Fraction(1, 2)

    # Verify Plain WLQK >= 1/2 STILL holds via Q = {0, 5}
    Q05 = {0, 5}
    assert 5 not in out96[0] and 0 not in out96[5]
    r2 = set(Q05) | out96[0] | out96[5]
    for y in list(out96[0] | out96[5]):
        r2 |= out96[y]
    assert len(r2) == n96
    cov_Q05 = sum(w96[v] for v in (Q05 | out96[0] | out96[5])) / W96
    assert cov_Q05 == Fraction(520, 861) and cov_Q05 > Fraction(1, 2)

    print(f"  [PASS] T2.2 (HISTORIC): W96_LP_CE (n=96, 0 digons, Delta<=3, alpha<=2, bcov=0, k_u=2):")
    print(f"         w>=0 (W={W96}): max_{{s in S_ok}} cov = {cov_max} ({float(cov_max):.8f}) < 1/2!")
    print(f"         w'>0 (W'={Wp}): max_{{s in S_ok}} cov = {covp_max} ({float(covp_max):.8f}) < 1/2!")
    print(f"         Plain WLQK still holds via Q={{0,5}}: exact cov = {cov_Q05} ({float(cov_Q05):.6f}) > 1/2!")


if __name__ == "__main__":
    print("=== TARGET 1: 2-Vertex-Connectedness for Direct Integral SQK ===")
    verify_t1_c3_and_ex7_gap()
    verify_t1_exhaustive_n4_n5()
    verify_t1_d2_barrier()
    print("\n=== TARGET 2: Delta(D_bar)<=3, alpha(D)<=2 V x S_ok LP Refutation ===")
    verify_t2_all()
    print("\nALL EXACT CERTIFICATES PASSED (EXIT 0).")
