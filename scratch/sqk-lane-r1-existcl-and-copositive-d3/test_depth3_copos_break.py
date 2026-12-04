from fractions import Fraction

# Put m2 in M(c) so c -> m2 -> m0 is BROKEN!
#   For 4: M(4) = {6, 7, 8} (6->7->8->6), B(4) = {9, 10}.
#     9 blocks 7: 6->9, 9->7, and 8 in M(9)! (So M(9) = {8, 11, 12} with 8->11->12->8!)
#       Now B(9) = {6, 1}: 11->6? Wait: 6->7->8, we need 6 to block 11 or 12:
#       Since 8->6 is ALREADY an arc, 8 is the unique in-neighbor of 6 in M(9) = {8, 11, 12}!!
#       So 6 blocks 11 (8->6, 6->11, 6->12)!! PERFECT!!
#       And 1 blocks 12 (11->1, 1->12, 1->8)!!
#     10 blocks 8: 7->10, 10->8, and 6 in M(10)! (So M(10) = {6, 13, 14} with 6->13->14->6!)
#       Since 6->7 is ALREADY an arc, 6 is the unique in-neighbor of 7 in M(10) = {6, 13, 14}!!
#       So 7 blocks 13 (6->7, 7->13, 7->14)!! PERFECT!!
#       And 1 blocks 14 (13->1, 1->14, 1->6)!!
#   Symmetrically for 5: M(5) = {15, 16, 17} (15->16->17->15), B(5) = {18, 19}.
#     18 blocks 16: 15->18, 18->16, and 17 in M(18)! M(18) = {17, 20, 21} (17->20->21->17).
#       B(18) = {15, 2}: 15 blocks 20 (17->15, 15->20, 15->21), 2 blocks 21 (20->2, 2->21, 2->17).
#     19 blocks 17: 16->19, 19->17, and 15 in M(19)! M(19) = {15, 22, 23} (15->22->23->15).
#       B(19) = {16, 2}: 16 blocks 22 (15->16, 16->22, 16->23), 2 blocks 23 (22->2, 2->23, 2->15).
#
# Check non-edge degrees so far:
#   0: {1,2,3} (3)
#   4: {6,7,8} (3); 6: {4,10} (2); 7: {4} (1); 8: {4,9} (2)
#   5: {15,16,17} (3); 15: {5,19} (2); 16: {5} (1); 17: {5,18} (2)
#   9: {8,11,12} (3); 10: {6,13,14} (3); 18: {17,20,21} (3); 19: {15,22,23} (3)
#   Every single vertex has deg_ne <= 3 and ZERO non-edge triangles!!
#   And add 1 hub (24) + helpers? Wait: check if we even need helpers if we just orient remaining arcs cleanly!
#   Let's use 24 = hub, plus helpers 25..29 (for triples whose M-verts still have deg_ne <= 2) — wait:
#   6, 8, 15, 17 already have deg_ne = 2, so each can take ONE more non-edge (to a helper!), giving deg_ne = 3!
#   Let's check first with NO extra helpers (just hub 24 + 3 extra vertices 25, 26, 27 to make hub a king),
#   or add helpers only where needed!

n = 28  # 0..23 core, 24 = hub, 25, 26, 27 = helper C3
out = [set() for _ in range(n)]
non_edges = set()

m_specs = [
    (0, [1, 2, 3]),
    (4, [6, 7, 8]),
    (5, [15, 16, 17]),
    (9, [8, 11, 12]),
    (10, [6, 13, 14]),
    (18, [17, 20, 21]),
    (19, [15, 22, 23]),
]
for ut, ms in m_specs:
    for m in ms:
        non_edges.add((min(ut, m), max(ut, m)))

def add_arc(u, v):
    assert u != v
    assert (min(u, v), max(u, v)) not in non_edges, f"non-edge ({u},{v})"
    assert u not in out[v], f"conflict {v}->{u} vs {u}->{v}"
    out[u].add(v)

def try_add(u, v):
    if u == v or (min(u, v), max(u, v)) in non_edges or u in out[v] or v in out[u]:
        return
    out[u].add(v)

# 1. All 7 3-cycles
for _, (a, b, c) in m_specs:
    try_add(a, b); try_add(b, c); try_add(c, a)

# 2. Core blocker arcs
block_specs = [
    (0, [1, 2, 3], 4, 5),
    (4, [6, 7, 8], 9, 10),
    (5, [15, 16, 17], 18, 19),
    (9, [8, 11, 12], 6, 1),
    (10, [6, 13, 14], 7, 1),
    (18, [17, 20, 21], 15, 2),
    (19, [15, 22, 23], 16, 2),
]
for ut, (m0, m1, m2), x1, x2 in block_specs:
    try_add(x1, ut); try_add(x2, ut)
    try_add(m0, x1); try_add(x1, m1); try_add(x1, m2)
    try_add(m1, x2); try_add(x2, m2); try_add(x2, m0)

# 3. Crucial arcs: 0 -> {6, 7, 15, 16} (gives F(0, s) = -1/2!)
for s in [6, 7, 15, 16]:
    add_arc(0, s)

# 4. Also 4 -> {15, 16}, 5 -> {6, 7}
for y in [15, 16]: try_add(4, y)
for y in [6, 7]: try_add(5, y)

# 5. Hub 24 + helpers {25, 26, 27}:
#    All T_want and S_blockers beat 24; 24 beats {25, 26, 27} and all other M-verts;
#    {25, 26, 27} is a C3 and beats everyone except 24!
T_want = [0, 4, 5, 9, 10, 18, 19]
S_blockers = [6, 7, 15, 16, 1, 2]
for v in T_want + S_blockers:
    try_add(v, 24)
for h in [25, 26, 27]:
    try_add(24, h)
add_arc(25, 26); add_arc(26, 27); add_arc(27, 25)
for h in [25, 26, 27]:
    for v in range(24):
        try_add(h, v)
for v in range(24):
    if v not in T_want and v not in S_blockers:
        try_add(24, v)

# 6. Crucial: make sure NO ut reaches its blockers in 2 steps, AND NO m1/m2 reaches its blocker in 2 steps!
#    For each (ut, [m0, m1, m2], x1, x2):
#      x1, x2 beat every out-neighbor of ut, m1, m2 (except m0->x1, m1->x2, 0->6, etc.)
#    Specifically, give ut NO other out-neighbors (everyone else beats ut), EXCEPT what's needed so ut reaches non-blockers!
#    Wait: let's check what happens if we just let blockers beat non-blockers first:
#    Wait: for 9 (B(9)={6,1}): 9 already beats {4, 7, 24}.
#      Does 9 reach 6 via 4, 7, 24? 4 is non-adj to 6; 6->7; 6->24! SAFE!
#      Does 9 reach 1 via 4, 7, 24? 1->4; 1->7 (set 1->7!); 1->24! SAFE!
#    For 10 (B(10)={7,1}): 10 beats {4, 8, 24}. 4 non-adj 7; 7->8; 7->24; 1->4; 1->8; 1->24! SAFE!
#    For 18 (B(18)={15,2}): 18 beats {5, 16, 24}. 5 non-adj 15; 15->16; 15->24; 2->5; 2->16; 2->24! SAFE!
#    For 19 (B(19)={16,2}): 19 beats {5, 17, 24}. 5 non-adj 16; 16->17; 16->24; 2->5; 2->17; 2->24! SAFE!
for b in [1, 2, 6, 7, 15, 16]:
    for v in [3, 6, 7, 8, 15, 16, 17, 11, 12, 13, 14, 20, 21, 22, 23]:
        if b != v:
            try_add(b, v)

# Let T_want lose to all other T_want in reverse depth order (so 9,10,18,19 -> 4,5 -> 0) and lose to other verts
for c in [9, 10, 18, 19]:
    try_add(c, 0); try_add(c, 4); try_add(c, 5)
# Make 9,10,18,19 beat each other in a 4-tournament? Wait: 9->10, 10->18, 18->19, 19->9, 9->18, 10->19
for u, v in [(9,10),(10,18),(18,19),(19,9),(9,18),(10,19)]:
    try_add(u, v)
try_add(4, 5)

# Let blockers {4,5,9,10,18,19,6,7,15,16,1,2} beat all remaining unassigned vertices
for b in [1, 2, 6, 7, 15, 16, 9, 10, 18, 19, 4, 5]:
    for v in range(n):
        try_add(b, v)

# Orient remaining pairs
for i in range(n):
    for j in range(i + 1, n):
        try_add(i, j)

# Analyze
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

print(f"n={n}, max|M|={max_m}, tri_ne={tri_ne}, bcov_viols={len(bcov_viols)}")
if bcov_viols:
    print("  bcov_viols:", bcov_viols[:15])
print(f"T = {T}")
for u in T_want:
    print(f"  u={u} (inT={u in T}): B({u}) = {sorted(B[u])}")

if not bcov_viols and 0 in T:
    Sset = set(S_ok)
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
