from fractions import Fraction
import itertools

def enum_qks(n, adj):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in adj:
        out[u].add(v)
        inn[v].add(u)
    npp = [set([u]) | out[u] | set().union(*(out[w] for w in out[u])) for u in range(n)]
    qks = []
    full = set(range(n))
    # Backtracking for larger n
    def dfs(idx, cur, forbid, cov):
        if cov == full:
            qks.append(frozenset(cur))
        if idx == n:
            return
        rem = set(cov)
        for i in range(idx, n):
            if i not in forbid:
                rem |= npp[i]
        if rem != full:
            return
        for i in range(idx, n):
            if i not in forbid:
                dfs(i + 1, cur | {i}, forbid | {i} | out[i] | inn[i], cov | npp[i])
    dfs(0, set(), set(), set())
    return qks, out, inn

def exact_hdl_minus_v(n, adj, v):
    qks, out, inn = enum_qks(n, adj)
    # Check if there is a simple Farkas witness or solve via exact simplex in Fraction
    m = len(qks)
    R = 2 * n - 1
    # Tableau for max sum(y) s.t. A^T y <= 1, y >= 0
    # Rows 0..m-1: constraints, Row m: objective
    T = [[Fraction(0)] * (R + m + 1) for _ in range(m + 1)]
    for j, Q in enumerate(qks):
        nplus = set().union(*(out[w] for w in Q)) if Q else set()
        nclosed = Q | nplus
        r = 0
        for u in range(n):
            if u == v: continue
            T[j][r] = Fraction(0 if u in Q else 1)
            r += 1
        for u in range(n):
            if u == v: continue
            T[j][r] = Fraction(1 if u in nclosed else 0)
            r += 1
        T[j][r] = (Fraction(1, 2) if v in Q else Fraction(0)) + (Fraction(1) if v in nplus else Fraction(0))
        T[j][R + j] = Fraction(1)
        T[j][R + m] = Fraction(1)
    for i in range(R):
        T[m][i] = Fraction(-1)
    cols = R + m
    basis = [R + j for j in range(m)]
    while True:
        # Bland's rule
        piv_c = -1
        for c in range(cols):
            if T[m][c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for r in range(m):
            if T[r][piv_c] > 0:
                ratio = T[r][cols] / T[r][piv_c]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    piv_r = r
        if piv_r == -1:
            return Fraction(0), qks
        piv = T[piv_r][piv_c]
        T[piv_r] = [x / piv for x in T[piv_r]]
        for r in range(m + 1):
            if r == piv_r: continue
            f = T[r][piv_c]
            if f != 0:
                T[r] = [T[r][c] - f * T[piv_r][c] for c in range(cols + 1)]
        basis[piv_r] = piv_c
    dual_opt = T[m][cols]
    t_opt = Fraction(1) / dual_opt if dual_opt > 0 else Fraction(1)
    return t_opt, qks

# Construction:
# Vertex 0: v (the target vertex!)
# Vertex 1: hub h with v -> h (so h is adjacent to v, and h -> all gadgets)
# 3 gadgets i in {0, 1, 2}:
#   u_i = 2 + 2*i (in Z0, with u_i -> v!)
#   a_i = 3 + 2*i (with a_i -> u_i, and a_0 -> a_1 -> a_2 -> a_0 is a C3!)
#   Wait: how do we force u_i into Z0?
#   In D4: h -> u_i, u_i -> v, v -> h, h -> a_i, a_i -> u_i!
#   Let's check N++[u_i] in this 8-vertex digraph!
#   V = {v=0, h=1, u0=2, a0=3, u1=4, a1=5, u2=6, a2=7}
#   Arcs:
#     v -> h
#     For each i in {0,1,2}:
#       h -> u_i, u_i -> v, h -> a_i, a_i -> u_i
#     Triangle on a: a0 -> a1 -> a2 -> a0
#   WAIT A SECOND! Check u0:
#     N+(u0) = {v}, N++[u0] = {u0, v, h}. It misses {a0, u1, a1, u2, a2}!
#     Can u0 pair with a1? Yes, a1 is not adjacent to u0!
#     To stop u0 from pairing with a1, a2: add a1 -> u0? No, then a1 covers u0!
#     Wait: if we add u_i -> u_{i+1}? No, then u0 -> u1 -> v.
#     What if we add h -> a_i AND u_0 is ONLY non-adjacent to {u1, u2, a1, a2}:
#     Wait: in ANY independent set containing v:
#     v -> h, u_i -> v, so ONLY {a0, a1, a2} are non-adjacent to v!
#     AND {a0, a1, a2} is a C3, so AT MOST ONE of {a0, a1, a2} can be in Q with v!!
#     So if u0, u1, u2 are ALL in Z0, then:
#       N-(v) = {u0, u1, u2} subset Z0  =>  Pr[v in Q] = 1!!
#       When v in Q, u_i is covered ONLY by a_i!
#       So Pr[a_i in Q] >= 1/2 for i = 0, 1, 2!
#       Sum = 3/2 > 1!! CONTRADICTION!!
#   Let's check if u0, u1, u2 are in Z0, and if not, why not!

def build_8v(extra=[]):
    adj = [(0, 1)] # v -> h
    for i in range(3):
        u = 2 + 2*i
        a = 3 + 2*i
        adj += [(1, u), (u, 0), (1, a), (a, u)]
    # C3 on a: 3 -> 5 -> 7 -> 3
    adj += [(3, 5), (5, 7), (7, 3)]
    adj += extra
    return adj

adj8 = build_8v()
qks, out, inn = enum_qks(8, adj8)
in_any = set().union(*qks)
print("8v base: |qks| =", len(qks), "z0 =", set(range(8)) - in_any)
t_opt, _ = exact_hdl_minus_v(8, adj8, 0)
print("8v base HDLottery_{-0} opt =", t_opt)

# What if we add u0->u1, u1->u2, u2->u0? Still a1 can pair with u0!
# To stop u0 from pairing with a1, a2 WITHOUT letting a1, a2 cover u0:
# Add u0 -> a1? No, then u0 -> a1 -> u1 -> ...
# WAIT A SECOND! What if we DON'T put u0 in Z0 via a1, we make u0, u1, u2 a single gadget?
# No: if a1 -> u0 is added, then a1 covers BOTH u0 and u1 (still a0,a1,a2 each cover 2 of 3 -> 3*x >= 3/2 -> x >= 1/2, sum >= 3/2? Wait: if each covers 2 of 3, sum = 3/4 <= 1!).
# WAIT! What if we add a0->u0, AND to kill {u0, a1} we add u0 -> a1? Wait: if u0 -> a1, then N+(u0) = {v, a1}, N++[u0] = {u0, v, h, a1, u1, a2}, still misses a0!
# Let's test adding u_i -> a_{i+1} AND u_i -> a_{i+2}?!
# If u0 -> a1 and u0 -> a2: N+(u0) = {v, a1, a2}, N++[u0] = {u0, v, h, a1, a2, u1, u2, a0} (since a2 -> a0)! Oops!
# What if we ONLY add u_i -> a_{i+1} and u_{i+1} -> u_i? Let's test!
for name, extra in [
    ("u_i -> a_{i+1}", [(2,5),(4,7),(6,3)]),
    ("u_i -> a_{i+2}", [(2,7),(4,3),(6,5)]),
    ("C3 on u + u_i -> a_{i+1}", [(2,4),(4,6),(6,2),(2,5),(4,7),(6,3)]),
    ("u_i <-> u_j + u_i -> a_{i+1}", [(2,4),(4,2),(4,6),(6,4),(6,2),(2,6),(2,5),(4,7),(6,3)]),
]:
    adj = build_8v(extra)
    qks, _, _ = enum_qks(8, adj)
    z0 = set(range(8)) - set().union(*qks)
    t_opt, _ = exact_hdl_minus_v(8, adj, 0)
    print(f"{name}: |qks|={len(qks)}, z0={z0}, opt={t_opt}")
