#!/usr/bin/env python3
from fractions import Fraction
import math

def solve_game_exact(A):
    m = len(A)
    k = len(A[0])
    cols = m + k
    tab = []
    for j in range(k):
        row = [A[i][j] + Fraction(1) for i in range(m)] + [Fraction(1 if c == j else 0) for c in range(k)] + [Fraction(1)]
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
        leave = -1
        best_ratio = None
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
    return Fraction(1) / tab[k][cols] - Fraction(1)

def analyze_full(name, n, out):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            assert u != v
            inn[v].add(u)
    M = [set(range(n)) - out[u] - inn[u] - {u} for u in range(n)]
    n2, B = [], []
    for u in range(n):
        r = {u} | out[u]
        for y in out[u]: r |= out[y]
        n2.append(r)
        B.append(set(range(n)) - r - M[u])
    max_M = max(len(M[u]) for u in range(n))
    alpha_ok = all(len(M[u] & M[x]) == 0 for u in range(n) for x in M[u])
    bcov_viol = [(u, b) for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0]
    S_ok, T = [], []
    for u in range(n):
        if not M[u]:
            ok = (len(B[u]) == 0)
        else:
            mq = {m for m in M[u] if len(n2[u] | n2[m]) == n}
            ok = any(M[u].issubset({m} | out[m]) for m in mq) or \
                 any(M[u].issubset({m1, m2} | out[m1] | out[m2]) for m1 in mq for m2 in mq if m1 < m2)
        if ok: S_ok.append(u)
        else: T.append(u)
    Sset, Tset = set(S_ok), set(T)
    print(f"=== {name} (n={n}) ===")
    print(f"  max|M|={max_M}, alpha<=2: {alpha_ok}, bcov_viol={len(bcov_viol)} {bcov_viol[:5]}")
    print(f"  |T|={len(T)} (T={T}), |S_ok|={len(S_ok)}")
    for u in T:
        bsok = sorted(B[u] & Sset)
        bt = sorted(B[u] & Tset)
        print(f"    u={u}: M={sorted(M[u])}, B cap S_ok={bsok}, B cap T={bt}")
    return max_M <= 3 and alpha_ok and len(bcov_viol) == 0, S_ok, T, M, B, inn

# === TEST 1: K_{3,3} between I={0,1,2} and B={3,4,5} with single u=6 in T! ===
# Vertices (n=11):
#   I = {0, 1, 2} (transitive: 0->1, 0->2, 1->2)
#   B = {3, 4, 5} (C_3: 3->4->5->3)
#   u = 6, M(u) = {7, 8, 9} (C_3: 7->8->9->7)
#   x = 10, M(x) = {7, 8, 9}
# Non-edges: K_{3,3} on I x B, plus K_{2,3} on {6,10} x {7,8,9}.
# Max deg in D_bar = 3, bipartite => alpha <= 2!
n = 11
out = [set() for _ in range(n)]
I = [0, 1, 2]
Bb = [3, 4, 5]
u = 6
a, c, e = 7, 8, 9
x = 10

# Transitive on I
out[0].update([1, 2]); out[1].add(2)
# C_3 on B
out[3].add(4); out[4].add(5); out[5].add(3)
# C_3 on {a, c, e}
out[a].add(c); out[c].add(e); out[e].add(a)
# u -> I, B -> u
for i in I: out[u].add(i)
for b in Bb: out[b].add(u)
# a->b0, b0->c,e; c->b1, b1->e,a; e->b2, b2->a,c
out[a].add(3); out[3].update([c, e])
out[c].add(4); out[4].update([e, a])
out[e].add(5); out[5].update([a, c])
# a,c,e -> I (doesn't reach B since I non-adj to B!)
for m in [a, c, e]:
    for i in I: out[m].add(i)
# x -> everything except {a,c,e}; I -> x? Wait: if a->i->x->b2, dist 3, safe!
# And u->i->x, dist 2 to x, dist 3 to B, safe!
for v in I + Bb + [u]:
    out[x].add(v)
for i in I:
    out[i].add(x)

ok, S_ok, T, M, B, inn = analyze_full("K33_SingleT", n, out)
if ok:
    Sset = set(S_ok)
    def Fh(v, y):
        if v == y or v in out[y]: return Fraction(1, 2)
        if v in M[y]: return Fraction(0)
        return Fraction(-1, 2)
    beta = {6: {3: Fraction(1,3), 4: Fraction(1,3), 5: Fraction(1,3)}}
    Q = [[Fraction(0)]*n for _ in range(n)]
    for v in range(n):
        for y in range(n):
            if y in Sset: Q[v][y] = Fh(v, y)
            else: Q[v][y] = sum(beta[y][b] * Fh(v, b) for b in beta[y])
    H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]
    # Test w = (1, 1, 1, 0, 0, 0, 3, 0, 0, 0, 0)
    w = [Fraction(1), Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(3), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    qval = sum(w[i] * H[i][j] * w[j] for i in range(n) for j in range(n))
    print(f"  >>> w^T H w at w=(1,1,1,0,0,0,3,0,0,0,0) = {qval} (< 0 REFUTES H COPOSITIVITY!!) <<<")
    # Compute exact V x S_ok LP!
    A_mat = []
    for v in range(n):
        row = []
        for y in S_ok:
            if v == y or v in out[y]: row.append(Fraction(1))
            elif v in M[y]: row.append(Fraction(1, 2))
            else: row.append(Fraction(0))
        A_mat.append(row)
    lp = solve_game_exact(A_mat)
    print(f"  >>> Exact V x S_ok LP value = {lp} ({float(lp):.6f}) <<<")

# === TEST 2: Can B(u) cap S_ok = empty (all blockers of u=0 lie in T)? ===
# u = 0 has M(0) = {1, 2, 3} (1->2->3->1) and B(0) = {4, 5} (so |M_QK(0)| = 1: vertex 1 in M_QK(0), 2 and 3 not in M_QK(0))
# Wait: for 1 in M_QK(0), 2 not in M_QK(0), 3 not in M_QK(0):
#   1 -> 4, 2 -> 5, 4 -> {0, 2, 3}, 5 -> {0, 3, 1}
#   Wait: 1 -> 2 -> 5 reaches 5 in 2 steps, and 1 -> 4 reaches 4 in 1 step! So 1 in M_QK(0)!
#   2 does NOT reach 4 in 2 steps (2 -> 3, 2 -> 5; neither 3 nor 5 -> 4!).
#   3 does NOT reach 5 in 2 steps (3 -> 1, 3 -> 4? wait 4 -> 3, so 3 only -> 1, and 1 -> 2,4, not 5!).
# Now make BOTH 4 in T AND 5 in T!
# Give 4: M(4) = {6, 7, 8} (6->7->8->6), B(4) = {9, 10} (6->9, 7->10, 9->{4,7,8}, 10->{4,8,6}), plus helper x4=11 with M(11)={6,7,8}.
# Give 5: M(5) = {12, 13, 14} (12->13->14->12), B(5) = {15, 16} (12->15, 13->16, 15->{5,13,14}, 16->{5,14,12}), plus helper x5=17 with M(17)={12,13,14}.
# Also helper x0=18 with M(18)={1,2,3} so 1,2,3 have their blockers covered!
# Wait: we need N^+(0) to NOT reach 4 or 5 in 1 step!
# Let N^+(0) = empty? No, 0 needs out-neighbors? Actually 0 can have N^+(0) = empty! (sink!)
# Wait: if 0 is a sink, then EVERY vertex v not in M(0) is in B(0)!!
# Then B(0) would include 6,7,8,9,10,... which are in S_ok!
# AH!! THAT'S THE KEY!!
# To keep B(0) = {4, 5} ONLY, EVERY vertex v not in {0, 1, 2, 3, 4, 5} MUST BE IN N^{++}[0]!!
# So 0 MUST have an out-neighbor p (say p=19) such that p -> {6..18} (everything outside {0..5}),
# AND p does NOT point to 4 or 5 (so 4 -> p, 5 -> p, or p in M(4), M(5))!
# WAIT A SECOND! If 4 -> p and 5 -> p, then p -> {9, 10, 15, 16} means:
#   4 -> p -> {9, 10}!! SO 4 REACHES ITS OWN BLOCKERS 9, 10 IN 2 STEPS!!
# WHOA!! STOP EVERYTHING!!
# READ THAT AGAIN!!
# If 4 in B(0), then for EVERY y in N^+(0), y NOT-> 4, so EITHER 4 -> y OR y in M(4)!
# If 4 -> y, then N^+(y) subseteq N^{++}[4], so y CANNOT point to ANY blocker of 4!
# Therefore, ANY blocker c in B(4) that lies in N^{++}[0] MUST be reached from 0 via a vertex y in N^+(0) cap M(4)!!
# Let's test if that works by putting y in N^+(0) cap M(4) (and similarly for 5)!
# Wait: y can be in M(4) (say y = 6 in M(4)) AND y -> {9, 10}?!
# Wait: 6 is ALREADY in M(4) and 6 -> 9! What about 10? 7 in M(4) and 7 -> 10!
# So let 0 -> {6, 7} (in M(4)) and 0 -> {12, 13} (in M(5))!
# Then:
#   - 0 -> 6 -> 9 (reaches 9 in 2 steps!)
#   - 0 -> 7 -> 10 (reaches 10 in 2 steps!)
#   - 0 -> 6 -> 7 -> ... (0 already reaches 6,7 in 1 step, 8 via 0->7->8 in 2 steps!)
#   - 0 -> 12 -> 15 and 0 -> 13 -> 16 (reaches 12,13,14,15,16 in <=2 steps!)
#   - Does 0 reach 4 in 2 steps? 6,7 are in M(4) (not->4); 12,13 must NOT->4 (so 4->12,13)!
#   - Wait: if 4 -> 12 -> 15, that's fine (15 is blocker of 5, not 4).
#   - What about 4 -> 12 -> 4? No, 12 not-> 4.
#   - What about 0 reaching x4=11, x5=17, x0=18? Just add 0 -> x0=18? No, x0 -> 4,5! Wait: if 0 -> x0 -> 4, BAD!
#   - So 0 -> 6 -> 11? No, 11 in M(6)! So add a vertex p=19 with 0 -> p -> {11, 17, 18}, and 4 -> p, 5 -> p (does 4->p->11 reach 9,10? Dist 3! Safe!).

n2 = 20
out2 = [set() for _ in range(n2)]
# Non-edges:
# M(0)={1,2,3}, M(18)={1,2,3}
# M(4)={6,7,8}, M(11)={6,7,8}
# M(5)={12,13,14}, M(17)={12,13,14}
# All other pairs MUST have at least one arc!
non_edges = set()
for u0, ms in [(0,[1,2,3]), (18,[1,2,3]), (4,[6,7,8]), (11,[6,7,8]), (5,[12,13,14]), (17,[12,13,14])]:
    for m in ms:
        non_edges.add((min(u0,m), max(u0,m)))

def add_arc(u, v):
    assert (min(u,v), max(u,v)) not in non_edges, f"Tried to add arc on non-edge ({u},{v})"
    out2[u].add(v)

# C_3's
for a,b,c in [(1,2,3), (6,7,8), (12,13,14)]:
    add_arc(a,b); add_arc(b,c); add_arc(c,a)

# 0's blockers: 4, 5
add_arc(4,0); add_arc(5,0)
add_arc(1,4); add_arc(4,2); add_arc(4,3)
add_arc(2,5); add_arc(5,3); add_arc(5,1)
# 0 -> 6, 7, 12, 13, 19
for v in [6, 7, 12, 13, 19]: add_arc(0, v)
# 8, 9, 10, 11, 14, 15, 16, 17, 18 -> 0
for v in [8, 9, 10, 11, 14, 15, 16, 17, 18]: add_arc(v, 0)

# 4's blockers: 9, 10
add_arc(9,4); add_arc(10,4)
add_arc(6,9); add_arc(9,7); add_arc(9,8)
add_arc(7,10); add_arc(10,8); add_arc(10,6)
# 5's blockers: 15, 16
add_arc(15,5); add_arc(16,5)
add_arc(12,15); add_arc(15,13); add_arc(15,14)
add_arc(13,16); add_arc(16,14); add_arc(16,12)

# 19 -> 11, 17, 18 (and 4->19, 5->19)
for v in [11, 17, 18]: add_arc(19, v)
add_arc(4, 19); add_arc(5, 19)

# Prevent 4 from reaching 9, 10 in 2 steps:
# N^+(4) must NOT point to 9 or 10!
# Put 4 -> {0, 2, 3, 5, 12, 13, 14, 15, 16, 17, 19} (none of these should point to 9, 10!)
# Wait: 4 -> 0 -> 6 -> 9 is dist 3! Safe!
# Put 5 -> {0, 3, 1, 19} and 4 -> 5? Wait: if 4 -> 5, 5's out-neighbors must not point to 9, 10!
# Put 9, 10 -> {1, 2, 3, 5, 12, 13, 14, 15, 16, 17, 19} (so none of those point to 9, 10!)
# Symmetrically for 5 and 15, 16:
# Put 15, 16 -> {1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 19} (wait: 9,10 vs 15,16 can be digon or 9,10 -> 15,16? No, 5->4? Wait: 4->5, so 5 does NOT -> 4!)
# Let's just orient ALL remaining pairs carefully:
# Priority:
# - 11 -> everything except {6,7,8} (already non-edge) AND 4? Wait: 11 -> 4,5,9,10,... (11 is a king!)
#   Wait: 11 -> 4 means 4 does NOT -> 11, so 4 doesn't use 11 to reach 9,10!
# - 17 -> everything except {12,13,14} (17 is a king!)
# - 18 -> everything except {1,2,3} (18 is a king!)
for helper, excl in [(11, {6,7,8}), (17, {12,13,14}), (18, {1,2,3})]:
    for v in range(n2):
        if v != helper and v not in excl and helper not in out2[v]:
            add_arc(helper, v)

# Ensure 9, 10 are NOT pointed to by anything in N^+(4), N^+(6)? No, 6->9!
# Specifically, N^+(7) must not point to 9; N^+(8) must not point to 10.
# Make 9, 10 -> everything not yet oriented (except 6->9, 7->10, and 11,17,18->9,10 already set)
for b in [9, 10]:
    for v in range(n2):
        if v != b and (min(b,v), max(b,v)) not in non_edges and v not in out2[b] and b not in out2[v]:
            add_arc(b, v)
for b in [15, 16]:
    for v in range(n2):
        if v != b and (min(b,v), max(b,v)) not in non_edges and v not in out2[b] and b not in out2[v]:
            add_arc(b, v)

# Ensure 4, 5 are NOT pointed to by {1,2,3} (except 1->4, 2->5) or {6,7,8,12,13,14,19}
for b in [4, 5]:
    for v in range(n2):
        if v != b and (min(b,v), max(b,v)) not in non_edges and v not in out2[b] and b not in out2[v]:
            add_arc(b, v)

# Remaining pairs: orient arbitrarily (say larger -> smaller, or 19 -> rest)
for u_i in range(n2):
    for v_i in range(u_i + 1, n2):
        if (u_i, v_i) not in non_edges and v_i not in out2[u_i] and u_i not in out2[v_i]:
            add_arc(u_i, v_i)

analyze_full("AllBlockersInT_Attempt", n2, out2)
