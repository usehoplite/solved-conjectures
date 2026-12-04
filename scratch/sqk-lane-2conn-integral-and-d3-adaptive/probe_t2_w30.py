#!/usr/bin/env python3
"""
Target 2: Reconstruct W30_noncop, W20_allT, SBS(5), and compute exact Fraction LP optimal
strategies lambda* on S_ok (especially for the bad weight vector w on W30_noncop!).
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

def build_W30_noncop():
    """
    Reconstruct Lane 135's W30_noncop (n=30, oriented, alpha<=2, Delta<=3, bcov=0):
    T = {0,1,2} (a 3-cycle or tournament).
    Each u in T has M(u) of size 3 (disjoint 3-cycles? 3*3 = 9 vertices: 3..11).
    Each u in T has B(u) = {x_{u,0}, x_{u,1}} of size k_u = 2 (6 vertices X = 12..17), disjoint!
    Y = 18..23 (6 vertices), with TWO K_{3,3} non-edge blocks between X and Y!
      X1 = {12, 14, 16} (one blocker from each u in T) non-adjacent to Y1 = {18, 19, 20}
      X2 = {13, 15, 17} (second blocker from each u in T) non-adjacent to Y2 = {21, 22, 23}
    Wait: that's 3 + 9 + 6 + 6 = 24 vertices! Plus 6 helper vertices (24..29) to make every x in X and y in Y in S_ok?
    Wait: x in X already has M(x) = Y1 or Y2 (size 3!), so x is in S_ok if Y1 (and Y2) is a 3-cycle where each y in Y1 has M(y) = X1 and reaches everything!
    Why did W30 have 30 vertices (6 more vertices)?
    Because each u in T has M(u) of size 3 (say m_{u,0}, m_{u,1}, m_{u,2} in a 3-cycle):
    For u in T to NOT be in S_ok, at most 1 of M(u) can be in M_QK(u), or B(u) = {x_{u,0}, x_{u,1}} where:
      m_{u,0} -> x_{u,0}, x_{u,0} -> m_{u,1}, m_{u,2}
      m_{u,1} -> x_{u,1}, x_{u,1} -> m_{u,2}, m_{u,0}
      and x_{u,0}, x_{u,1} -> u!
    Then m_{u,0} reaches x_{u,0} (not x_{u,1}? Wait: m_{u,0} -> m_{u,1} -> x_{u,1} so m_{u,0} DOES 2-reach x_{u,1}!!).
    To prevent m_{u,0} from 2-reaching x_{u,1}, we have m_{u,0} -> m_{u,1} -> m_{u,2} -> m_{u,0}, and:
      m_{u,0} -> x_{u,0} (so m_{u,0} 1-reaches x_{u,0} and 2-reaches x_{u,1} ONLY if m_{u,0} -> m_{u,1} -> x_{u,1}).
      Instead: put m_{u,0} -> x_{u,1} and m_{u,1} -> x_{u,0}!
      Check: m_{u,0} -> m_{u,1} -> x_{u,0} (2-reaches x_{u,0}) AND m_{u,0} -> x_{u,1} (1-reaches x_{u,1}) -> still in M_QK!
      Instead: put m_{u,0} -> x_{u,0} and m_{u,2} -> x_{u,1}?
      Check: m_{u,0} -> m_{u,1} -> m_{u,2} -> x_{u,1}: m_{u,0} does NOT 2-reach x_{u,1}!!
      m_{u,1} -> m_{u,2} -> x_{u,1}: m_{u,1} 2-reaches x_{u,1}, does NOT 2-reach x_{u,0} (m_{u,1}->m_{u,2}->m_{u,0}->x_{u,0} is dist 3)!!
      m_{u,2} -> m_{u,0} -> x_{u,0}: m_{u,2} 2-reaches x_{u,0} AND 1-reaches x_{u,1} -> so ONLY m_{u,2} is in M_QK(u), and {m_{u,2}} does NOT dominate m_{u,1}!
    And to make m_{u,j} in S_ok (since M(m_{u,j}) = {u} -> wait, if M(m)={u} and u -> m_{u,j} doesn't exist, m_{u,j} has M={u}, and u is NOT in M_QK(m) if B(m) != empty; to make B(m) = empty, just have m beat everything else!).
    Wait: why 30 vertices? Because in W30, each m_{u,j} needs 2 extra non-neighbors? No, M(m_{u,j})={u} has size 1, and B(m_{u,j})=empty => m_{u,j} in S_ok automatically!
    Let's test this 24-vertex version FIRST! If w^T H w < 0 on 24 vertices, even better!
    """
    n = 24
    out = [set() for _ in range(n)]
    # T = 0, 1, 2 (3-cycle 0->1->2->0)
    # M(u) = {3+3u, 4+3u, 5+3u} for u=0,1,2
    # X = {12, 13, 14, 15, 16, 17}: B(0)={12,13}, B(1)={14,15}, B(2)={16,17}
    # X1 = {12, 14, 16}, X2 = {13, 15, 17}
    # Y1 = {18, 19, 20}, Y2 = {21, 22, 23}
    non_edges = set()
    for u in range(3):
        for j in range(3):
            non_edges.add((u, 3 + 3*u + j))
    X1, X2 = [12, 14, 16], [13, 15, 17]
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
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
        assert a not in out[b]
        out[a].add(b)

    # T 3-cycle
    add(0, 1); add(1, 2); add(2, 0)
    # M(u) 3-cycles + blockers B(u) = {12+2u, 13+2u}
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(x0, u); add(x1, u)
        # m0 -> x0, m2 -> x1; x0 -> m1, m2; x1 -> m0, m1
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    # X1, X2, Y1, Y2 internal 3-cycles
    for grp in [X1, X2, Y1, Y2]:
        add(grp[0], grp[1]); add(grp[1], grp[2]); add(grp[2], grp[0])
    # Crucially, for w^T H w < 0, we want Y -> T (so F(y, u) = -1/2 for u in T? Wait:
    # Q_{y, u} = avg_{b in B(u)} F(y, b). Since y in Y1 is non-adj to X1 (1 of 2 blockers of u)
    # and we want y -> X2 (the OTHER blocker of u) so F(y, b) = 0 for b in X1 and -1/2 for b in X2 => Q_{y,u} = -1/4!
    # AND Q_{u, y} = F(u, y): if u -> y, then F(u, y) = -1/2!
    # Wait: F(v, s) = +1/2 if v in N^+[s], 0 if v in M(s), -1/2 if v in N^-(s).
    # So to minimize H_{u, y} = Q_{u, y} + Q_{y, u}:
    #   Q_{u, y} = F(u, y) = -1/2 when u -> y (u in N^-(y))!
    #   Q_{y, u} = (1/2) F(y, x0) + (1/2) F(y, x1):
    #     for y in Y1: y in M(x0) => F(y, x0) = 0; and y -> x1 (y in N^-(x1)) => F(y, x1) = -1/2!
    #     So Q_{y, u} = -1/4!
    #     Thus H_{u, y} = -1/2 + (-1/4) = -3/4!!
    # Wait: if u -> y and y -> x1, then u 2-reaches x1!! That would remove x1 from B(u)!!
    # AHA!! That's why y -> u (so u does NOT 2-reach x1 via y)!!
    # Wait: if y -> u, then F(u, y) = +1/2, so H_{u, y} = +1/2 - 1/4 = +1/4 (positive!).
    # Wait: how did W30_noncop get H_{u, y} < 0 without u 2-reaching x1 via y?!
    # If u -> y AND x1 -> y: then F(u, y) = -1/2, F(y, x1) = +1/2 => Q_{y, u} = +1/4, H_{u,y} = -1/4!!
    # CHECK: u -> y and x1 -> y: u does NOT 2-reach x1 via y!!
    # AND sum_{y in Y1} H_{u, y} = 3 * (-1/4) = -3/4!
    # Wait: for BOTH Y1 and Y2 (6 vertices y), H_{u, y} = -1/4!!
    # Let's check: u -> y for ALL u in T, y in Y1 U Y2!
    # And x -> y for ALL x in X1, y in Y2, AND x in X2, y in Y1!
    for u in range(3):
        for y in Y1 + Y2:
            add(u, y)
    for x in X1:
        for y in Y2:
            add(x, y)
    for x in X2:
        for y in Y1:
            add(x, y)
    # Make sure u in T does NOT 2-reach x0, x1 in B(u) through ANY vertex!
    # Who are u's out-neighbors?
    # For u in T: u -> (u+1)%3 in T; u -> Y1 U Y2; and we must have all other X -> u, all other M -> u!
    for u in range(3):
        for x in X1 + X2:
            if x not in (12+2*u, 13+2*u):
                add(x, u)
        for v in range(3):
            if v != u:
                for j in range(3):
                    add(3+3*v+j, u)
    # Wait: u -> (u+1)%3, and (u+1)%3 -> Y, so u's out-neighbors are {(u+1)%3} U Y1 U Y2.
    # None of those beat x0 or x1 (since X -> T and X -> Y)! So B(u) = {x0, x1} is preserved!!
    # Now orient remaining pairs so everything in X, Y, M is in S_ok (no blockers)!
    # Between X1 and X2: make x0, x1 reach each other? X1 -> X2 or alternating.
    for i in range(3):
        for j in range(3):
            if (i + j) % 2 == 0:
                add(X1[i], X2[j])
            else:
                add(X2[j], X1[i])
    # Between Y1 and Y2:
    for i in range(3):
        for j in range(3):
            if (i + j) % 2 == 0:
                add(Y1[i], Y2[j])
            else:
                add(Y2[j], Y1[i])
    # Between M and Y: M -> Y (Wait: y needs to reach M; y -> T -> M? No, T doesn't beat own M, T beats other M? No, other M -> T.
    # Let's have Y -> M so y reaches M in 1 step, and M -> T -> Y so M reaches Y in 2 steps? Wait: M(u) has no arc to u, M(u) -> (u+1)%3 -> Y!)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1 + Y2:
                add(y, m)
    # Between M(u) and X (other than B(u)): X -> M(u) or M(u) -> X?
    # If x in X1 beats M, x reaches M in 1 step; M reaches X via M -> T? No, X -> T.
    # Better: M(u) -> X \ B(u)? Wait: if M(u) -> X \ B(u), does M(u) reach B(u)? Yes, M(u) already reaches B(u)!
    # And does X reach M(u)? X -> Y -> M(u) (2 steps!)!
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u):
                    add(m, x)
    # Between M(u) and M(v) (u != v):
    for u in range(3):
        for v in range(u+1, 3):
            for i in range(3):
                for j in range(3):
                    if (i + j) % 2 == 0:
                        add(3+3*u+i, 3+3*v+j)
                    else:
                        add(3+3*v+j, 3+3*u+i)
    return n, out

n, out = build_W30_noncop()
dig, inn, M, B, S_ok, T = analyze_d3(n, out)
print(f"Built W24_noncop: n={n}, dig={dig}, |S_ok|={len(S_ok)}, T={T}")
print(f"B(u) for u in T: {[(u, sorted(B[u])) for u in T]}")

# Compute H and w^T H w!
Sset = set(S_ok)
def Fh(v, s):
    if v == s or v in out[s]: return Fraction(1, 2)
    if v in M[s]: return Fraction(0)
    return Fraction(-1, 2)

beta = {u: {b: Fraction(1, len(B[u])) for b in B[u]} for u in T}
Q = [[Fh(v, u) if u in Sset else sum(beta[u][b] * Fh(v, b) for b in beta[u])
      for u in range(n)] for v in range(n)]
H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]

# Test w_T = 4, w_Y = 3!
w = [Fraction(0)] * n
for u in [0, 1, 2]: w[u] = Fraction(4)
for y in range(18, 24): w[y] = Fraction(3)
val = sum(w[i] * H[i][j] * w[j] for i in range(n) for j in range(n))
print(f"Exact w^T H w at w_T=4^3, w_Y=3^6: {val} (float {float(val):.4f})")
# Also check exact value of blocker-average lambda_blk(w) vs pure S_ok self-vector lambda_self(w)!
# Wait: A[v][s] = Fh(v, s) + 1/2 = 1 if v in N^+[s], 1/2 if v in M(s), 0 if v in N^-(s).
# So w^T A lam >= W/2  <=>  sum_{v, s} w_v Fh(v, s) lam_s >= 0!
W = sum(w)
# 1) lam_blk: for u in T, split w_u equally among B(u); for s in S_ok, lam_s = w_s.
lam_blk = {s: w[s] for s in S_ok}
for u in T:
    for b in B[u]:
        lam_blk[b] += w[u] / len(B[u])
val_blk = sum(w[v] * Fh(v, s) * lam_blk[s] for v in range(n) for s in S_ok)
# 2) lam_self: w restricted to S_ok!
lam_self = {s: w[s] for s in S_ok}
val_self = sum(w[v] * Fh(v, s) * lam_self[s] for v in range(n) for s in S_ok)
# 3) lam_Tblk: ONLY the blocker weights from T (zero on Y)!
lam_Tblk = {s: Fraction(0) for s in S_ok}
for u in T:
    for b in B[u]:
        lam_Tblk[b] += w[u] / len(B[u])
val_Tblk = sum(w[v] * Fh(v, s) * lam_Tblk[s] for v in range(n) for s in S_ok)
print(f"W={W}: val_blk={val_blk}, val_self={val_self}, val_Tblk={val_Tblk}")
print(f"  ratio_blk  = {Fraction(1,2) + val_blk / (W * sum(lam_blk.values()))} ({float(Fraction(1,2) + val_blk / (W * sum(lam_blk.values()))):.5f})")
print(f"  ratio_self = {Fraction(1,2) + val_self / (W * sum(lam_self.values()))} ({float(Fraction(1,2) + val_self / (W * sum(lam_self.values()))):.5f})")
print(f"  ratio_Tblk = {Fraction(1,2) + val_Tblk / (W * sum(lam_Tblk.values()))} ({float(Fraction(1,2) + val_Tblk / (W * sum(lam_Tblk.values()))):.5f})")
