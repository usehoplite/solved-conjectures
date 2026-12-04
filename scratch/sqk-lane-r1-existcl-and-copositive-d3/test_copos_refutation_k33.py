from fractions import Fraction

# Explicit oriented B-covered-irreducible alpha<=2, Delta<=3 digraph refuting FULL-H COPOSITIVITY
# even in the ONE-STEP regime B(u) subseteq S_ok, M(b) cap T = empty, zero digons!
#
# Vertices:
#   0, 1, 2 = u1, u2, u3 in T (each k_u = 2, transitive 0->1->2, 0->2)
#   3, 4, 5 = M(0) (3-cycle 3->4->5->3)
#   6, 7, 8 = M(1) (3-cycle 6->7->8->6)
#   9, 10, 11 = M(2) (3-cycle 9->10->11->9)
#   12, 13 = x1, x2 = B(0) subseteq S_ok
#   14, 15 = x3, x4 = B(1) subseteq S_ok
#   16, 17 = x5, x6 = B(2) subseteq S_ok
#   18, 19, 20 = y1, y2, y3 in S_ok (K_{3,3} of non-edges with {12, 13, 14})
#   21, 22, 23 = y4, y5, y6 in S_ok (K_{3,3} of non-edges with {15, 16, 17})
#   24 = hub, 25, 26, 27 = helper C3 (everyone in 0..23 -> 24 -> {25,26,27} -> everyone in 0..23!)
#   Wait: check if 24..27 makes B(v) = empty for ALL v in 3..23!
#   Let's build and check!

n = 28
out = [set() for _ in range(n)]
non_edges = set()

def add_ne(u, v):
    non_edges.add((min(u, v), max(u, v)))

for u, ms in [(0, [3, 4, 5]), (1, [6, 7, 8]), (2, [9, 10, 11])]:
    for m in ms: add_ne(u, m)
for x in [12, 13, 14]:
    for y in [18, 19, 20]: add_ne(x, y)
for x in [15, 16, 17]:
    for y in [21, 22, 23]: add_ne(x, y)

def add_arc(u, v):
    assert u != v
    assert (min(u, v), max(u, v)) not in non_edges, f"non-edge ({u},{v})"
    assert u not in out[v], f"conflict {v}->{u} vs {u}->{v}"
    out[u].add(v)

def try_add(u, v):
    if u == v or (min(u, v), max(u, v)) in non_edges or u in out[v] or v in out[u]:
        return
    out[u].add(v)

# 1. 3-cycles on M(0), M(1), M(2)
for a, b, c in [(3, 4, 5), (6, 7, 8), (9, 10, 11)]:
    add_arc(a, b); add_arc(b, c); add_arc(c, a)

# 2. Core blocker specs for 0, 1, 2
#    0: B={12, 13}; 12 blocks 4 (3->12, 12->4, 12->5); 13 blocks 5 (4->13, 13->5, 13->3)
#    1: B={14, 15}; 14 blocks 7 (6->14, 14->7, 14->8); 15 blocks 8 (7->15, 15->8, 15->6)
#    2: B={16, 17}; 16 blocks 10 (9->16, 16->10, 16->11); 17 blocks 11 (10->17, 17->11, 17->9)
for ut, (m0, m1, m2), x1, x2 in [
    (0, [3, 4, 5], 12, 13),
    (1, [6, 7, 8], 14, 15),
    (2, [9, 10, 11], 16, 17),
]:
    add_arc(x1, ut); add_arc(x2, ut)
    add_arc(m0, x1); add_arc(x1, m1); add_arc(x1, m2)
    add_arc(m1, x2); add_arc(x2, m2); add_arc(x2, m0)

# 3. Transitive on {0, 1, 2}: 0->1, 0->2, 1->2
add_arc(0, 1); add_arc(0, 2); add_arc(1, 2)
#    And 0 -> {14, 15, 16, 17}, 1 -> {16, 17}
#    And {12, 13} -> {1, 2}, {14, 15} -> {2}
for x in [14, 15, 16, 17]: add_arc(0, x)
for x in [16, 17]: add_arc(1, x)
for x in [12, 13]: add_arc(x, 1); add_arc(x, 2)
for x in [14, 15]: add_arc(x, 2)
#    And 0, 1, 2 -> Y = {18..23}!
for u in [0, 1, 2]:
    for y in range(18, 24):
        add_arc(u, y)

# 4. Crucial: blockers of u MUST beat every out-neighbor of u (unless non-edge)!
#    out[0] = {1, 2, 14, 15, 16, 17, 18..23, 24}:
#      12, 13 already beat 1, 2; non-adj to 18, 19, 20; MUST beat {14, 15, 16, 17, 21, 22, 23, 24}!
#    out[1] = {2, 16, 17, 18..23, 24}:
#      14, 15 already beat 2; 14 non-adj 18..20, 15 non-adj 21..23; MUST beat {16, 17, other Y, 24}!
#    out[2] = {18..23, 24}:
#      16, 17 non-adj 21..23; MUST beat {18, 19, 20, 24}!
for x in [12, 13]:
    for v in [14, 15, 16, 17, 21, 22, 23]: add_arc(x, v)
for x in [14, 15]:
    for v in [16, 17]: add_arc(x, v)
for y in [21, 22, 23]: add_arc(14, y)
for y in [18, 19, 20]: add_arc(15, y)
for x in [16, 17]:
    for y in [18, 19, 20]: add_arc(x, y)

# 5. Hub 24 + helper C3 {25, 26, 27}:
#    Everyone in 0..23 -> 24 -> {25, 26, 27} -> everyone in 0..23!
for v in range(24):
    add_arc(v, 24)
for h in [25, 26, 27]:
    add_arc(24, h)
    for v in range(24):
        add_arc(h, v)
add_arc(25, 26); add_arc(26, 27); add_arc(27, 25)

# 6. To ensure 0, 1, 2 have NO extra blockers and M(u) has |M_QK(u)| <= 1:
#    Make 0, 1, 2 lose to all other M-sets (so out[0], out[1], out[2] stay minimal!)
#    Wait: 0 reaches M(1) via 0->14->7,8 and 0->15->6; reaches M(2) via 0->16->10,11 and 0->17->9!
#    1 reaches M(2) via 1->16->10,11 and 1->17->9; how does 1 reach M(0)={3,4,5}?
#      Via 1 -> Y -> M(0)!! Let Y = {18..23} beat all M-sets {3..11}!!
#      Check: does Y -> M(0) let 0 reach 12, 13? 0 -> 18 -> 3 -> 12 is length 3 (NOT 2)!!
#      Does Y -> M(0) let 4 or 5 reach 12, 13? NO, 18 -> 4, 5 (not 4,5 -> 18)!!
#    SO LET Y = {18..23} BEAT ALL OF {3..11}!!
for y in range(18, 24):
    for m in range(3, 12):
        try_add(y, m)

# Also let blockers {12..17} beat ALL other M-sets {3..11} (except already-set m0->x1, m1->x2)
for x in range(12, 18):
    for m in range(3, 12):
        try_add(x, m)

# Let all M-sets {3..11} beat {0, 1, 2} (except their own non-edge u)
for m in range(3, 12):
    for u in [0, 1, 2]:
        try_add(m, u)

# Orient remaining pairs (inside Y, inside {12,13}, {14,15}, {16,17}, and between M-sets)
for i in range(n):
    for j in range(i + 1, n):
        try_add(i, j)

# Analyze!
inn = [set() for _ in range(n)]
for u in range(n):
    for v in out[u]:
        assert u not in out[v]
        inn[v].add(u)
M = [set(range(n)) - out[u] - inn[u] - {u} for u in range(n)]
n2, B = [], []
for u in range(n):
    r = {u} | out[u]
    for y in out[u]: r |= out[y]
    n2.append(r)
    B.append(set(range(n)) - r - M[u])

max_m = max(len(M[u]) for u in range(n))
tri_ne = any(len(M[u] & M[x]) > 0 for u in range(n) for x in M[u])
bcov_viols = [(u, b) for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0]
S_ok, T = [], []
for u in range(n):
    if not M[u]: ok = (len(B[u]) == 0)
    else:
        mq = {m for m in M[u] if len(n2[u] | n2[m]) == n}
        ok = (any(M[u].issubset({m} | out[m]) for m in mq) or
              any(M[u].issubset({m1, m2} | out[m1] | out[m2]) for m1 in mq for m2 in mq if m1 < m2))
    if ok: S_ok.append(u)
    else: T.append(u)

print(f"n={n}, digons=0, max|M|={max_m}, tri_ne={tri_ne}, bcov_viols={len(bcov_viols)}")
if bcov_viols:
    print("  bcov_viols:", bcov_viols[:15])
print(f"T = {T} (|S_ok| = {len(S_ok)})")
for u in T:
    print(f"  B({u}) = {sorted(B[u])} (all in S_ok: {B[u].issubset(set(S_ok))})")

if not bcov_viols and T == [0, 1, 2]:
    Sset = set(S_ok)
    def Fh(v, x):
        if v == x or v in out[x]: return Fraction(1, 2)
        if v in M[x]: return Fraction(0)
        return Fraction(-1, 2)
    Q = [[Fh(v, u) if u in Sset else sum(Fh(v, b) for b in B[u]) / len(B[u])
          for u in range(n)] for v in range(n)]
    H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]
    w = [Fraction(0)] * n
    for u in [0, 1, 2]: w[u] = Fraction(4)
    for y in range(18, 24): w[y] = Fraction(3)
    val = sum(w[i] * H[i][j] * w[j] for i in range(n) for j in range(n))
    print(f"\n!!! EXACT w^T H w = {val} (at w_T=(4,4,4), w_Y=(3^6), w >= 0) !!!")
    assert val < 0
