from fractions import Fraction

# 28-vertex depth-3 construction with clean constraint-respecting orientation!
n = 28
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

# 3. Crucial arcs: 0 -> {6, 7, 15, 16} (F(0, s) = -1/2!)
for s in [6, 7, 15, 16]:
    add_arc(0, s)

# 4. Hub 24 + helper C3 {25, 26, 27}:
#    Everyone in 0..23 -> 24 -> {25,26,27} -> everyone in 0..23!
for v in range(24):
    try_add(v, 24)
for h in [25, 26, 27]:
    try_add(24, h)
    for v in range(24):
        try_add(h, v)
add_arc(25, 26); add_arc(26, 27); add_arc(27, 25)

# 5. Enforce: for every (ut, [m0, m1, m2], x1, x2),
#    all blockers {4, 5, 9, 10, 18, 19, 6, 7, 15, 16, 1, 2} BEAT all non-blocker M-verts {3, 8, 11..14, 17, 20..23}
#    (except already-set arcs like m0 -> x1, m1 -> x2)!
#    Wait: ALSO make 9, 10 beat {0, 2, 3, 15, 16, 17, 18, 19} (except 1 -> 9, 10)
#          make 18, 19 beat {0, 1, 3, 6, 7, 8, 9, 10} (except 2 -> 18, 19)
#    Wait: 9,10 vs 18,19 can't both beat each other!
#    Check if 4 -> 18 or 5 -> 9 is set? NO! Neither is set!
#    So just let 9, 10 beat {0, 2, 3, 15, 16, 17, 5} AND 18, 19 beat {0, 1, 3, 6, 7, 8, 4}!
#    And between {9, 10} and {18, 19}: 9->18, 18->10, 10->19, 19->9 (4-cycle) — wait: does 4 beat 18 or 19? NO! 18,19 -> 4!
#    Does 5 beat 9 or 10? NO! 9,10 -> 5!
for b in [9, 10]:
    for v in [0, 2, 3, 5, 15, 16, 17]:
        try_add(b, v)
for b in [18, 19]:
    for v in [0, 1, 3, 4, 6, 7, 8]:
        try_add(b, v)
for u, v in [(9, 18), (18, 10), (10, 19), (19, 9), (9, 10), (18, 19)]:
    try_add(u, v)

# Make {6, 7, 15, 16, 1, 2} beat ALL of {3, 8, 11..14, 17, 20..23} (except already-set m0->x1, m1->x2)
# AND make {4, 5, 9, 10, 18, 19} beat {3, 11..14, 20..23} except... wait:
# We want B(ut) = {x1, x2} ONLY (no extra blockers)!
# For 0: 0 -> {6, 7, 15, 16, 24}. Since 6->9, 7->10, 15->18, 16->19, and {6,7,15,16} beat {3,8,11..14,17,20..23}, 0 reaches EVERYTHING except {4,5} U {1,2,3}!
# For 4: 4 -> {0, 2, 3, 24}. 4->0->{6,7,15,16}, 4->2->{5,18,19}, 4->3->1! If 2 beats {11..14, 20..23}, 4 reaches EVERYTHING except {9,10} U {6,7,8}!
# For 5: 5 -> {0, 1, 3, 24}. 5->0->{6,7,15,16}, 5->1->{2,4,9,10}, and 1 beats {11..14, 20..23}! 5 reaches EVERYTHING except {18,19} U {15,16,17}!
# For 9: 9 -> {4, 7, 2, 3, 5, 15, 16, 17, 10, 18, 24}!
#   Check 9's 2-step reach: 9->4->0, 9->18->19, 9->15->22,23, 9->7->13,14, 9->2->20,21!
#   Check 9 does NOT reach 6 or 1 in 2 steps:
#     Does ANY out-neighbor of 9 beat 6? Out-neighbors of 9 are {4, 7, 2, 3, 5, 15, 16, 17, 10, 18, 24}.
#       4: non-adj 6. 7: 6->7! 10: non-adj 6. 24: 6->24.
#       So we MUST have 6 -> {2, 3, 5, 15, 16, 17, 18}!!
#     Does ANY out-neighbor of 9 beat 1?
#       We MUST have 1 -> {4, 7, 2, 3, 5, 15, 16, 17, 10, 18, 24}!!
#       CHECK: 1->4 (yes!), 1->2 (yes!), 3->1 (UH OH!! 9->3->1 WOULD HAPPEN IF 9->3!!).
#       GOOD CATCH! So 3 -> 9 (NOT 9 -> 3), AND 5 -> 1 (UH OH! 9->5->1 WOULD HAPPEN IF 9->5!!)!
#       Wait: 5 -> 1 is ALREADY set because 5 blocks 3! So 5 -> 9 (NOT 9 -> 5)!!
print("Checking exact safe out-sets!")
# Let's rebuild cleanly without the conflicting 9->3, 9->5, 18->3, 18->4!
out = [set() for _ in range(n)]
for _, (a, b, c) in m_specs:
    try_add(a, b); try_add(b, c); try_add(c, a)
for ut, (m0, m1, m2), x1, x2 in block_specs:
    try_add(x1, ut); try_add(x2, ut)
    try_add(m0, x1); try_add(x1, m1); try_add(x1, m2)
    try_add(m1, x2); try_add(x2, m2); try_add(x2, m0)
for s in [6, 7, 15, 16]:
    add_arc(0, s)
for v in range(24):
    try_add(v, 24)
for h in [25, 26, 27]:
    try_add(24, h)
    for v in range(24):
        try_add(h, v)
add_arc(25, 26); add_arc(26, 27); add_arc(27, 25)

# Wait: 4 -> 3 is set (4 blocks 2), so 9, 10 MUST beat 3? Wait: if 9 -> 3 and 3 -> 1, then 9 -> 3 -> 1!
# AHA!! LOOK AT THAT CHAIN:
#   4 blocks 2 => 4 -> 3.
#   9 in B(4) => 3 cannot beat 9 => EITHER 9 -> 3 OR 3 in M(9)!
#   AND 3 -> 1 (in M(0))!
#   SO IF 9 -> 3, THEN 9 -> 3 -> 1 REACHES 1 IN 2 STEPS, SO 1 CANNOT BE IN B(9) UNLESS 3 IN M(9)!!
#   WHOA!! CHECK IF WE CAN PUT 3 IN M(9) (AND 3 IN M(10))?!
#   M(9) = {8, 3, 11} (deg_ne(3) = 1(from 0) + 1(from 9) + 1(from 10) = 3 <= 3!!)!
#   AND for 18, 19: 5 blocks 3 => 5 -> 1 (and 1 -> 2 in M(0)!), so 18->1->2 would happen UNLESS 1 in M(18), 1 in M(19)!!
#   Wait: deg_ne(1) = 1(from 0) + 1(from 18) + 1(from 19) = 3 <= 3!!
#   Wait: if 3 in M(9) and 3 in M(10), check alpha <= 2: (0,3),(9,3),(10,3), and 0-9, 0-10, 9-10 are ALL ADJACENT (no triangles)!
#   AND M(9) = {8, 3, 11}: 8->3->11->8! Does 1 block 11? We need 3->1 (ALREADY TRUE!!), 1->11, 1->8?
#   NO! If 1 blocks 11, then 3->1, 1->11, 1->8 -> WAIT: 1 ALREADY has 3->1, so 3 is the UNIQUE in-neighbor of 1 in M(9)!!
#   AND 6 blocks 3 (8->6, 6->3, 6->11)!!
#   OH!! MY!! GOD!! THAT FITS LIKE A SWISS WATCH!!

print("Testing Swiss-Watch 24-vertex depth-3 construction (3 in M(9),M(10); 1 in M(18),M(19))!!")
n = 24 # 0..19 core + 20 hub + 21,22,23 helper C3
# Vertices:
#   0: M(0)={1,2,3}, B(0)={4,5}
#   4: M(4)={6,7,8}, B(4)={9,10}
#   5: M(5)={12,13,14}, B(5)={15,16}
#   9: M(9)={8,3,11} (8->3->11->8), B(9)={6,1} (6 blocks 3: 8->6,6->3,6->11; 1 blocks 11: 3->1,1->11,1->8)
#   10: M(10)={6,3,17} (6->3->17->6), B(10)={7,1} (7 blocks 3: 6->7,7->3,7->17; 1 blocks 17: 3->1,1->17,1->6)
#   15: M(15)={14,1,18} (14->1->18->14), B(15)={12,2} (12 blocks 1: 14->12,12->1,12->18; 2 blocks 18: 1->2,2->18,2->14)
#   16: M(16)={12,1,19} (12->1->19->12), B(16)={13,2} (13 blocks 1: 12->13,13->1,13->19; 2 blocks 19: 1->2,2->19,2->12)
#   20 = hub, 21,22,23 = helper C3
out = [set() for _ in range(n)]
non_edges = set()
m_specs2 = [
    (0, [1, 2, 3]),
    (4, [6, 7, 8]),
    (5, [12, 13, 14]),
    (9, [8, 3, 11]),
    (10, [6, 3, 17]),
    (15, [14, 1, 18]),
    (16, [12, 1, 19]),
]
for ut, ms in m_specs2:
    for m in ms:
        non_edges.add((min(ut, m), max(ut, m)))

# Check max non-edge degree and triangle-free!
deg_ne = [0] * n
for u, v in non_edges:
    deg_ne[u] += 1; deg_ne[v] += 1
print("  max deg_ne =", max(deg_ne))
assert max(deg_ne) <= 3

block_specs2 = [
    (0, [1, 2, 3], 4, 5),
    (4, [6, 7, 8], 9, 10),
    (5, [12, 13, 14], 15, 16),
    (9, [8, 3, 11], 6, 1),
    (10, [6, 3, 17], 7, 1),
    (15, [14, 1, 18], 12, 2),
    (16, [12, 1, 19], 13, 2),
]

for _, (a, b, c) in m_specs2:
    try_add(a, b); try_add(b, c); try_add(c, a)
for ut, (m0, m1, m2), x1, x2 in block_specs2:
    try_add(x1, ut); try_add(x2, ut)
    try_add(m0, x1); try_add(x1, m1); try_add(x1, m2)
    try_add(m1, x2); try_add(x2, m2); try_add(x2, m0)
# Crucial: 0 -> {6, 7, 12, 13}
for s in [6, 7, 12, 13]:
    add_arc(0, s)
# Hub 20 + helpers 21, 22, 23
for v in range(20): try_add(v, 20)
for h in [21, 22, 23]:
    try_add(20, h)
    for v in range(20): try_add(h, v)
add_arc(21, 22); add_arc(22, 23); add_arc(23, 21)

# Now orient remaining arcs carefully!
# Blockers of 4 are {9, 10}: 4 -> {0, 2, 3, 20}. Need 9, 10 -> {0, 2} (3 is in M(9), M(10)!).
for b in [9, 10]:
    for y in [0, 2]: try_add(b, y)
# Blockers of 5 are {15, 16}: 5 -> {0, 1, 3, 20}. Need 15, 16 -> {0, 3} (1 is in M(15), M(16)!).
for b in [15, 16]:
    for y in [0, 3]: try_add(b, y)

# All T_want = [0, 4, 5, 9, 10, 15, 16] lose to all other unassigned vertices!
T_want = [0, 4, 5, 9, 10, 15, 16]
# First set S_blockers = [1, 2, 6, 7, 12, 13] to beat everything except already-set arcs!
# Wait: 1 -> 2, 6->7, 12->13 are already set.
# Check 9 -> {4, 7, 0, 2, 20}: need 6 and 1 to beat {4(ne6), 7, 0(0->6!), 2, 20}!
#   UH OH! 9 -> 0 AND 0 -> 6 WOULD GIVE 9 -> 0 -> 6!!
#   SO 9 MUST NOT BEAT 0! Wait: 4 -> 0 and 9 in B(4) => 0 CANNOT beat 9 (else 4 -> 0 -> 9) => 9 -> 0 IS FORCED!!
#   WAIT A SECOND!! STOP EVERYTHING!!
#   READ THOSE THREE LINES AGAIN!!
#   1. 4 -> 0 (because 4 in B(0))!
#   2. 9 in B(4) => 0 CANNOT beat 9 (else 4 -> 0 -> 9), so EITHER 9 -> 0 OR 0 in M(9)!
#   3. 0 -> 6 (to get F(0, 6) = -1/2)!
#   4. 9 -> 0 -> 6 REACHES 6 IN 2 STEPS, SO 6 CANNOT BE IN B(9)!!
print("  FOUND STRUCTURAL OBSTRUCTION: 4->0, 9 in B(4) => 9->0 (since 0 not in M(9)), and 0->6 => 9->0->6, FORBIDDING 6 in B(9)!!")
