from fractions import Fraction

# Attempt to build an explicit oriented B-covered-irreducible alpha<=2, Delta<=3 digraph
# with depth-3 blocker chain u -> {b1, b2} -> {c1, c2, c3, c4} -> S_ok
# such that multi-level H has H[u, u] < 0 (refuting multi-level H copositivity at w = e_u!!).
#
# Vertices:
#   0 = u (depth 3 in T)
#   M(0) = {1, 2, 3} with 3-cycle 1 -> 2 -> 3 -> 1
#   4 = b1, 5 = b2 (depth 2 in T, B(0) = {4, 5})
#     4 blocks 2: 1 -> 4, 4 -> 2, 4 -> 3
#     5 blocks 3: 2 -> 5, 5 -> 3, 5 -> 1
#   M(4) = {6, 7, 8} with 3-cycle 6 -> 7 -> 8 -> 6
#   9 = c1, 10 = c2 (depth 1 in T, B(4) = {9, 10})
#     9 blocks 7: 6 -> 9, 9 -> 7, 9 -> 8
#     10 blocks 8: 7 -> 10, 10 -> 8, 10 -> 6
#   Now we want B(9) = {6, 1} (so 6 in M(4) with u->6, and 1 in M(0) with 1->4, 1->9)!!
#   WAIT: check if 9 in T can have B(9) = {6, 1}:
#     M(9) = {11, 12, 13} (3-cycle 11->12->13->11)
#     6 blocks 12: 11 -> 6, 6 -> 12, 6 -> 13; and 6 -> 9 (already have 6 -> 9!)
#     1 blocks 13: 12 -> 1, 1 -> 13, 1 -> 11; and 1 -> 9!
#     Check: 0 -> 6 (gives F(0, 6) = -1/2!), 1 in M(0) (gives F(0, 1) = 0!)!
#   Symmetrically, B(10) = {7, 1}:
#     M(10) = {14, 15, 16} (3-cycle 14->15->16->14)
#     7 blocks 15: 14 -> 7, 7 -> 15, 7 -> 16; and 7 -> 10 (already have 7 -> 10!)
#     1 blocks 16: 15 -> 1, 1 -> 16, 1 -> 14; and 1 -> 10!
#   Now for 5 = b2:
#   M(5) = {17, 18, 19} (3-cycle 17->18->19->17)
#   20 = c3, 21 = c4 (depth 1 in T, B(5) = {20, 21})
#     20 blocks 18: 17 -> 20, 20 -> 18, 20 -> 19
#     21 blocks 19: 18 -> 21, 21 -> 19, 21 -> 17
#   B(20) = {17, 2}: M(20) = {22, 23, 24} (22->23->24->22)
#     17 blocks 23: 22->17, 17->23, 17->24
#     2 blocks 24: 23->2, 2->24, 2->22
#   B(21) = {18, 2}: M(21) = {25, 26, 27} (25->26->27->25)
#     18 blocks 26: 25->18, 18->26, 18->27
#     2 blocks 27: 26->2, 2->27, 2->25
#   And ONE helper vertex 28.. (or helpers h for each M-triple to kill bcov violations on M-vertices, just like W20_allT!)
#
# Let's check EVERY non-edge degree!
#   0: M(0)={1,2,3} (deg 3)
#   4: M(4)={6,7,8} (deg 3)
#   5: M(5)={17,18,19} (deg 3)
#   9: M(9)={11,12,13} (deg 3)
#   10: M(10)={14,15,16} (deg 3)
#   20: M(20)={22,23,24} (deg 3)
#   21: M(21)={25,26,27} (deg 3)
#   All M-sets are DISJOINT! Every M-vertex has deg_ne = 1 (so we can pair each M-triple with a helper vertex h_r with M(h_r) = M_triple, giving deg_ne = 2 <= 3)!
#
# Let's build this with 7 helpers (28..34) + 1 hub (35) = 36 vertices and check!

n = 36
out = [set() for _ in range(n)]
non_edges = set()

triples = [
    (0, [1, 2, 3], 28),
    (4, [6, 7, 8], 29),
    (5, [17, 18, 19], 30),
    (9, [11, 12, 13], 31),
    (10, [14, 15, 16], 32),
    (20, [22, 23, 24], 33),
    (21, [25, 26, 27], 34),
]
for t_v, ms, h_v in triples:
    for m in ms:
        non_edges.add((min(t_v, m), max(t_v, m)))
        non_edges.add((min(h_v, m), max(h_v, m)))

def add_arc(u, v):
    assert u != v
    assert (min(u, v), max(u, v)) not in non_edges, f"Tried to add arc on non-edge ({u},{v})"
    if u in out[v]:
        raise ValueError(f"Conflict! {v}->{u} already exists when adding {u}->{v}")
    out[u].add(v)

def try_add(u, v):
    if u == v or (min(u, v), max(u, v)) in non_edges or u in out[v] or v in out[u]:
        return
    out[u].add(v)

# 1. All 7 3-cycles
for _, (a, b, c), _ in triples:
    add_arc(a, b); add_arc(b, c); add_arc(c, a)

# 2. Core blocker arcs for each T-vertex u_t with B(u_t) = {x1, x2}
# (u_t, ms, x1, x2) where x1 blocks ms[1] (ms[0]->x1, x1->ms[1], x1->ms[2]) and x2 blocks ms[2] (ms[1]->x2, x2->ms[2], x2->ms[0])
block_specs = [
    (0, [1, 2, 3], 4, 5),
    (4, [6, 7, 8], 9, 10),
    (5, [17, 18, 19], 20, 21),
    (9, [11, 12, 13], 6, 1),
    (10, [14, 15, 16], 7, 1),
    (20, [22, 23, 24], 17, 2),
    (21, [25, 26, 27], 18, 2),
]
for ut, (m0, m1, m2), x1, x2 in block_specs:
    try_add(x1, ut); try_add(x2, ut)
    try_add(m0, x1); try_add(x1, m1); try_add(x1, m2)
    try_add(m1, x2); try_add(x2, m2); try_add(x2, m0)

# 3. Crucial arcs: 0 -> 6, 0 -> 7, 0 -> 17, 0 -> 18 (so F(0, s) = -1/2 for s in {6,7,17,18}!)
for s in [6, 7, 17, 18]:
    add_arc(0, s)

# 4. Out-arcs of T-vertices: to ensure NO 2-path from ut to its blockers {x1, x2},
#    if ut has any out-neighbor y, we MUST have x1 -> y and x2 -> y (or non-edge)!
#    So let's make EVERY other vertex beat ut, EXCEPT the specific out-neighbors we want!
#    Wait: for ut = 0, out-neighbors of 0 are {6, 7, 17, 18, 35} (35 = hub!).
#    Check 4, 5 vs {6, 7, 17, 18, 35}:
#      4 is non-adjacent to 6, 7! And we set 4 -> 17, 4 -> 18, 4 -> 35!
#      5 is non-adjacent to 17, 18! And we set 5 -> 6, 5 -> 7, 5 -> 35!
add_arc(0, 35)
add_arc(4, 17); add_arc(4, 18); add_arc(4, 35)
add_arc(5, 6); add_arc(5, 7); add_arc(5, 35)
# All other vertices beat 0!
for v in range(n):
    if v != 0 and (0, v) not in non_edges and v not in out[0]:
        try_add(v, 0)

# For ut in {4, 5}: out-neighbors of 4 so far are {0, 2, 3, 17, 18, 35}.
# We need 9 and 10 (blockers of 4) to BEAT all out-neighbors of 4 (unless non-edge):
for b in [9, 10]:
    for y in [0, 2, 3, 17, 18, 35]:
        try_add(b, y)
for b in [20, 21]:
    for y in [0, 1, 3, 6, 7, 35]:
        try_add(b, y)
# All other vertices beat 4 and 5!
for ut in [4, 5]:
    for v in range(n):
        if v != ut and (min(ut, v), max(ut, v)) not in non_edges and v not in out[ut]:
            try_add(v, ut)

# For ut in {9, 10, 20, 21}: their out-neighbors so far must be beaten by their blockers!
for ut, bs in [(9, [6, 1]), (10, [7, 1]), (20, [17, 2]), (21, [18, 2])]:
    for y in list(out[ut]):
        for b in bs:
            try_add(b, y)
    for v in range(n):
        if v != ut and (min(ut, v), max(ut, v)) not in non_edges and v not in out[ut]:
            try_add(v, ut)

# Helpers 28..34: hub 35 beats all helpers, helpers form a regular tournament among themselves and beat everyone else!
for h in range(28, 35):
    try_add(35, h)
for i in range(7):
    for s in [1, 2, 3]:
        try_add(28 + i, 28 + (i + s) % 7)
for h in range(28, 35):
    for v in range(n):
        try_add(h, v)

# Blockers {6, 7, 17, 18, 1, 2} beat remaining unassigned vertices so they are kings / S_ok!
for b in [6, 7, 17, 18, 1, 2]:
    for v in range(n):
        try_add(b, v)

# Orient all remaining pairs arbitrarily (i -> j for i < j)
for i in range(n):
    for j in range(i + 1, n):
        try_add(i, j)

# Now analyze!
inn = [set() for _ in range(n)]
for u in range(n):
    for v in out[u]:
        assert u not in out[v], f"Digon ({u},{v})"
        inn[v].add(u)
M = [set(range(n)) - out[u] - inn[u] - {u} for u in range(n)]
n2 = []
B = []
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

print(f"n={n}, max|M|={max_m}, tri_ne={tri_ne}, bcov_viols={len(bcov_viols)}")
if bcov_viols:
    print("  sample bcov_viols:", bcov_viols[:10])
print(f"T = {T}")
for u in T:
    print(f"  B({u}) = {sorted(B[u])}")

# Compute exact multi-level beta and H[0][0]!
if not bcov_viols and 0 in T:
    Sset = set(S_ok)
    # Solve exact beta (since T is a DAG here!)
    beta = {}
    def get_beta(u):
        if u in beta: return beta[u]
        if u in Sset:
            beta[u] = {u: Fraction(1)}
            return beta[u]
        res = {}
        k = len(B[u])
        for b in B[u]:
            bb = get_beta(b)
            for s, p in bb.items():
                res[s] = res.get(s, Fraction(0)) + p / k
        beta[u] = res
        return res
    for u in range(n): get_beta(u)
    def Fh(v, x):
        if v == x or v in out[x]: return Fraction(1, 2)
        if v in M[x]: return Fraction(0)
        return Fraction(-1, 2)
    Q00 = sum(p * Fh(0, s) for s, p in beta[0].items())
    H00 = 2 * Q00
    print(f"  beta(0 -> S_ok) = {beta[0]}")
    print(f"  EXACT Q[0,0] = {Q00}, H[0,0] = {H00} !!")
