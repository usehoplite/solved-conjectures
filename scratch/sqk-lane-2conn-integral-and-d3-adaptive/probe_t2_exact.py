#!/usr/bin/env python3
"""
Build exact W30_noncop (and W30 + Y_II) with verified Delta<=3, alpha<=2, bcov=0, zero digons.
Check f1(w) = w^T F w_S, f2(w) = w^T F mu, and solve the exact Fraction LP for lambda*!
"""
from fractions import Fraction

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
    assert max(len(M[u]) for u in range(n)) <= 3, f"Delta={max(len(M[u]) for u in range(n))}"
    assert all(len(M[u] & M[x]) == 0 for u in range(n) for x in M[u]), "alpha > 2"
    bcov_viol = sum(1 for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0)
    assert bcov_viol == 0, f"bcov_viol={bcov_viol}"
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
    """
    Build W_noncop with T={0,1,2}, M(u)={3+3u..5+3u} (9v), X={12..17} (6v), Y1={18,19,20}, Y2={21,22,23},
    plus k_Y2 extra vertices Z = {24..24+k_Y2-1} forming a tournament beating T and X, losing to Y1 U Y2!
    Wait: in probe_t2_w30.py, why did u in T end up in S_ok?
    Because m0 -> X \ B(u) allowed m0 to 2-reach x1!
    Fix: make X -> M(u) for all X not in B(u) (or check carefully why m0 2-reached x1:
      m0 -> x0 -> m2 -> x1? No, x0 -> m2 is dist 2! Wait: m0 -> m1 -> m2? No, m0 -> m1 (1), m0 -> x0 (1),
      m0 -> y (if m0 -> y -> x1)! We had y -> m0, so not via y.
      We had m0 -> X \ B(u), and X1/X2 had edges to x1! THAT'S how m0 2-reached x1!
    So make X \ B(u) -> M(u) instead!
    And how does m in M(u) reach X \ B(u) in 2 steps?
      m -> (u+1)%3? Wait: (u+1)%3 -> B((u+2)%3)!!
      Even simpler: make M(u) -> M(v) -> B(v) for v != u, OR just check B(m)!
    Let's make sure m0 does NOT 2-reach x1, m1 does NOT 2-reach x0, and EVERY v outside T has B(v)=empty!
    """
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
    # T vs X:
    # B(u) = {12+2u, 13+2u}.
    # We want B(u) -> u, B(u) -> (u+1)%3, and (u+2)%3 -> B(u)!!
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
    # X1 vs X2: make x0_u <->? No digons.
    # For u in 0..2: x0 = 12+2u in X1, x1 = 13+2u in X2.
    # Make X1 -> X2? Wait: if x0 -> x1, then m0 -> x0 -> x1 (m0 2-reaches x1!).
    # So we MUST have x1 -> x0 for the SAME u!! (And x0_u -> x1_v is fine if m0 doesn't beat x0_v).
    # Even simpler: X2 -> X1 for all pairs, except... wait: if X2 -> X1, how does x in X1 reach X2?
    # x in X1 -> u -> (u+2)? No, x0_u -> (u+1)%3 -> B((u+2)%3)!
    # Let's set X2 -> X1 for same u (x1_u -> x0_u), and for u != v: X1[u] -> X2[v] if v==(u+1)%3 else X2[v] -> X1[u].
    for i in range(3):
        add(X2[i], X1[i])
        add(X1[i], X2[(i+1)%3])
        add(X2[(i+2)%3], X1[i])
    # Y1 vs Y2:
    for i in range(3):
        for j in range(3):
            if (i + j) % 2 == 0:
                add(Y1[i], Y2[j])
            else:
                add(Y2[j], Y1[i])
    # M(u) internal 3-cycles and M(u) vs B(u):
    # m0 -> x0, m2 -> x1; x0 -> m1, m2; x1 -> m0, m1
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    # M(u) vs other T:
    # We must NOT have u -> M(v) -> x in B(u)!
    # If M(v) -> u for all v != u: then u has NO out-arcs to ANY M(v)!
    # Wait: if M(u) -> (u+1)%3 and M(u) -> (u+2)%3?
    # Check: (u+2)%3 -> B(u)!! So if m0 -> (u+2)%3, then m0 -> (u+2)%3 -> x1 (m0 2-reaches x1!!).
    # So we MUST have (u+2)%3 -> M(u)!! Wait: if (u+2)%3 -> M(u), does (u+2)%3 2-reach B((u+2)%3)?
    # Only if M(u) -> B((u+2)%3)! So put B((u+2)%3) -> M(u)!
    # Let's check ALL arcs between M(u) and T\{u}, X\B(u), Y, M(v):
    # Put:
    #   (u+2)%3 -> M(u)  (actually wait: u -> (u+1)%3, so if u -> M((u+1)%3) -> x in B(u), bad;
    #   instead: for ALL v != u, M(v) -> u EXCEPT... wait: if (u+2)%3 -> M(u), that means u -> M((u+1)%3)!!
    #   Check: u -> M((u+1)%3), and if X \ B(v) -> M(v), then M((u+1)%3) does NOT beat B(u)!
    #   So u does NOT 2-reach B(u) via M((u+1)%3)!!
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            add(m, (u+1)%3)       # M(u) -> (u+1)%3 (who loses to B(u), so m doesn't 2-reach B(u) via (u+1)%3!)
            add((u+2)%3, m)       # (u+2)%3 -> M(u) (so m doesn't 2-reach x1 via (u+2)%3!)
    # X \ B(u) -> M(u): so m0 doesn't 2-reach x1 via other X!
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u):
                    add(x, m)
    # Y -> M(u): so m0 doesn't 2-reach x1 via Y!
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1 + Y2:
                add(y, m)
    # M(u) vs M(v): M(u) -> M((u+1)%3) so M(u) reaches M((u+1)%3) in 1 step and M((u+2)%3) in 2 steps!
    # Does m0 in M(u) 2-reach x1 in B(u) via M((u+1)%3)? No, because X\B(v) -> M(v), so M((u+1)%3) does NOT beat B(u)!
    for u in range(3):
        v = (u+1)%3
        for i in range(3):
            for j in range(3):
                add(3+3*u+i, 3+3*v+j)
    # Z (Y_II): regular-ish tournament on Z; Z -> T, Z -> X, Z -> M, and Y1 U Y2 -> Z!
    # Check: does m0 2-reach x1 via Z? No, Z -> M!
    # Does u in T 2-reach B(u) via Z? No, Z -> T!
    # Does u in T 2-reach Z? Yes, u -> Y -> Z!
    # Does x in X 2-reach Z? Yes, x -> Y_other -> Z!
    # Does m in M(u) 2-reach Z? m -> (u+1)%3 -> Y -> Z is dist 3! Wait: if m doesn't 2-reach Z, Z would be in B(m)!
    # Make M -> Z? If M -> Z and Z -> X, then m0 -> Z -> x1 (m0 2-reaches x1!!).
    # Instead, make m -> (u+1)%3, and wait: if m doesn't 2-reach Z, is Z in B(m)?
    # Check M(m) = {u}! Does u beat Z? No, Z -> u! So bcov would FAIL for m if Z in B(m)!
    # HOW does m in M(u) 2-reach Z without m -> Z -> x1?!
    # Make (u+1)%3 -> Z? No, we want Z -> T!
    # Make m1, m2 -> Z? Still m0 has B(m0) = Z!
    # WAIT: make Z -> M, and m -> Y? No, Y -> M!
    # Wait: if m -> y for ONE y in Y? If m0 -> y and y -> x1? NO! X -> Y!! So y does NOT beat x1!!
    # BINGO!! Y NEVER BEATS X!! So M -> Y NEVER lets m0 2-reach x1!!
    # Change Y -> M to M -> Y!! Then m -> Y -> Z (2 steps!) AND Y -> M? Wait: how does Y reach M?
    # Y -> Z -> M (if Z non-empty), or Y -> ... wait, if k_Y2 == 0, how does Y reach M?
    # Even better: M -> Y1 and Y2 -> M? Wait: if m0 -> Y1 -> Z, m0 reaches Z in 2 steps AND Y2 -> M so Y2 reaches M in 1 step and Y1 reaches M via Y1 -> Y2 -> M (2 steps!)!!
    if k_Y2 > 0:
        # Rebuild Y vs M: M -> Y1, Y2 -> M!
        for u in range(3):
            for j in range(3):
                m = 3 + 3*u + j
                for y in Y1:
                    out[y].remove(m)
                    add(m, y)
        # Tournament on Z (circulant / regular)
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
    """
    Solve max t s.t. sum_j A[i][j] p_j >= t, sum p_j = 1, p_j >= 0.
    Returns (val, p_opt, w_opt) in exact Fraction!
    """
    m, k = len(A), len(A[0])
    # Shift by +1 so all entries >= 1, solve min sum y_j s.t. (A+1) y >= 1, y >= 0.
    # Dual: max sum x_i s.t. (A+1)^T x <= 1, x >= 0.
    # Use simplex on dual: variables x_0..x_{m-1}, slacks s_0..s_{k-1}.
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
    # Primal y_j = reduced cost of slack s_j = tab[k][m + j]
    p_opt = [tab[k][m + j] / opt_sum for j in range(k)]
    # Dual x_i
    w_opt = [Fraction(0)] * m
    for r in range(k):
        if basis[r] < m:
            w_opt[basis[r]] = tab[r][cols] / opt_sum
    return val, p_opt, w_opt

for k_Y2 in [0, 5, 11]:
    n, out = build_W_noncop(k_Y2)
    dig, inn, M, B, S_ok, T = analyze_d3(n, out)
    print(f"\n=== W_{n} (k_Y2={k_Y2}): dig={dig}, |S_ok|={len(S_ok)}, T={T}, B(T)={[sorted(B[u]) for u in T]} ===")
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
        for z in range(24, 24 + k_Y2): w[z] = Fraction(53, 4 * k_Y2) # total W_Z = 53/4 = 13.25!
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
    # Also check best single vertex s in S_ok for this weight w!
    best_s = max(S_ok, key=lambda s: sum(w[v] * Fh(v, s) for v in range(n)))
    best_val = sum(w[v] * Fh(v, best_s) for v in range(n))
    print(f"  Best single s in S_ok for this w: s={best_s}, w^T F e_s = {best_val} ({float(best_val):.4f}), cov = {Fraction(1,2) + best_val/sum(w)}")
    if n <= 35:
        A_mat = [[Fh(v, s) + Fraction(1, 2) for s in S_ok] for v in range(n)]
        lp_val, p_opt, w_opt = solve_lp_exact_with_strategy(A_mat)
        print(f"  Exact V x S_ok LP = {lp_val} ({float(lp_val):.6f})")
        supp_p = [(S_ok[j], p_opt[j]) for j in range(len(S_ok)) if p_opt[j] > 0]
        supp_w = [(i, w_opt[i]) for i in range(n) if w_opt[i] > 0]
        print(f"  LP p* support ({len(supp_p)}): {[(s, str(p)) for s, p in supp_p[:12]]}")
        print(f"  LP w* support ({len(supp_w)}): {[(v, str(wv)) for v, wv in supp_w[:12]]}")
