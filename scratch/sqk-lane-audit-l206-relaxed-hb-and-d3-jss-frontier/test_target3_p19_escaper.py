from fractions import Fraction
import itertools

# First check domination number of P_19!
QR19 = {(x * x) % 19 for x in range(1, 19)}
out19 = [0]*19
for x in range(19):
    m = 1 << x
    for d in QR19: m |= 1 << ((x + d) % 19)
    out19[x] = m
all19 = (1 << 19) - 1
has_dom3 = any((out19[a] | out19[b] | out19[c]) == all19 for a, b, c in itertools.combinations(range(19), 3))
print(f"P_19: |QR19|={len(QR19)}, has 3-vertex dominating set = {has_dom3} (so gamma(P_19) >= 4!)")

# Check: in P_19, find a subset O of size >= 6? Wait: if O is a set of vertices in P_19,
# when does O NOT 1-dominate P_19? Whenever there exists u in P_19 with (in19[u] & O) == 0,
# i.e. O subseteq out19[u] \ {u} (size 9!!)!
# WAIT A SECOND!!
# In P_19, for ANY u in P_19, the set O_u = N^+_{P_19}(u) has size 9,
# and NO vertex of O_u points to u (so u is NOT in N^+[O_u]!!)!
# Wait: if p_u has N^+_{P_19}(p_u) = O_u (size 9) and N^-_{P_19}(p_u) = N^-_{P_19}[u] (size 10 = {u} u N^-(u)):
# Check which vertices x in P_19 are 2-reached by p_u:
#   p_u -> O_u (1-reaches all 9 vertices of O_u), and O_u -> ... does O_u 1-reach u? NO!!
#   Because EVERY vertex of O_u has u -> y (so y -/> u)!
#   So p_u DOES NOT 2-REACH u!!
#   AND what are the residual HBs of p_u in P_19?
#   x in P_19 has N^-_{P_19}[x] <= N^-_{P_19}[u] iff x == u!! (ONLY ONE vertex u!!)
#   Now check if **3** vertices u_1, u_2, u_3 in P_19 have:
#   N^-_{P_19}[u_1] cap N^-_{P_19}[u_2] cap N^-_{P_19}[u_3] == EMPTY!!
#   That's equivalent to: O_{u_1} u O_{u_2} u O_{u_3} = P_19 (Wait: no, {u_1, u_2, u_3} has no common in-neighbor in P_19,
#   which is equivalent to: in the REVERSE tournament P_19^rev, {u_1, u_2, u_3} is a dominating set? No,
#   N^-_{P_19}[u_1] cap N^-_{P_19}[u_2] cap N^-_{P_19}[u_3] == empty iff EVERY x in P_19 has x -> some u_i... no,
#   iff EVERY x in P_19 is NOT in N^-[u_1] cap N^-[u_2] cap N^-[u_3], i.e. every x is in N^+(u_1) u N^+(u_2) u N^+(u_3)!!
#   Wait: that's gamma(P_19) <= 3, which is FALSE! So ANY 3 of them intersect, while **4** of them have EMPTY intersection!!
#   Check 4 vertices u_0, u_1, u_2, u_3 in P_19!
in19 = [0]*19
for x in range(19):
    m = 1 << x
    for y in range(19):
        if (out19[y] >> x) & 1: m |= 1 << y
    in19[x] = m
# Find 4 vertices u0,u1,u2,u3 whose N^-[u_i] have empty intersection!
quad = None
for c in itertools.combinations(range(19), 4):
    if (in19[c[0]] & in19[c[1]] & in19[c[2]] & in19[c[3]]) == 0:
        quad = c; break
print(f"Found 4-tuple {quad} in P_19 with EMPTY common closed in-neighborhood!")

# Now check if we can kill the 4 residual HBs {u0, u1, u2, u3} using a small tournament T (say a C_3 or P_7?):
# Wait: if p_i (for i=0..3) misses ONLY u_i in P_19, and we add t_i -> u_i with p_i non-adj to t_i,
# then {p_i, t_i} WOULD 2-reach u_i (making {p_i, t_i} a disjK QK!!)!
# SO each p_i MUST miss AT LEAST TWO (or THREE!) vertices of P_19!
# Easy!! Instead of N^+_{P_19}(p_i) = N^+(u_i) (size 9, misses 1 vertex u_i),
# let N^+_{P_19}(p_i) = N^+(u_i) cap N^+(v_i) (intersection of TWO out-neighborhoods, misses BOTH u_i and v_i!!)!
# Let's check for u_i in P_19, what if p_i has N^+_{P_19}(p_i) = {u_i} (size 1, like in D28!) vs size 4 (misses 3 vertices)!
# Wait: if N^+_{P_19}(p_i) has size 4 and misses 3 vertices (say {a, b, c} = a C_3 in P_19!),
# then in-set has size 15, and we just need 4 or 5 such p_i's whose in-sets have empty intersection,
# OR just use **a single C_3** T = {t_0, t_1, t_2} (3 vertices!) to kill the 3 missed vertices?!
# Wait: even simpler! With **P_19** (19v) + **P_19'** (19v) -> too big? No, 19+19 = 38 is STILL a 38-tournament (alpha=1!),
# so checking ALL leaf QK triples takes < 0.05 seconds!!
# Wait: we don't even need 19+19! How many vertices in T do we need to kill ALL residual HBs of 4 vertices p_0, p_1, p_2, p_3?!
# Let's check! For each i in {0,1,2,3}, suppose we pick a set O_i of size 5 in P_19 such that:
#   - P_19 \ N^+[O_i] has size 3 (a C_3, or any 3 vertices M_i),
#   - All 4 sets (P_19 \ O_i) have EMPTY intersection? Wait: |O_i|=5 => |P_19 \ O_i| = 14, so 4 sets of size 14: 4*5 = 20 > 19!
#   YES!! 4 sets O_0, O_1, O_2, O_3 of size 5 CAN COVER ALL 19 VERTICES OF P_19 (so their complements P_19 \ O_i have EMPTY INTERSECTION!!)!
# Let's find 4 such sets O_0, O_1, O_2, O_3 in P_19 right now!!
# Wait: for O_i of size 5 to miss >= 2 vertices of P_19, just pick ANY pair {a, b} in P_19 and take O_i <= N^+(a) cap N^+(b)!
# In P_19, |N^+(a) cap N^+(b)| = 4 (for every pair a != b in P_19, since P_19 is doubly regular with lambda = 4!!)!
# Check: 5 sets of size 4 cover 20 >= 19 vertices of P_19!!
pairs = [(0,1), (2,3), (4,5), (6,7), (8,9)]
# Better: pick 5 pairs whose common out-neighborhoods cover all 19 vertices of P_19!
cand_sets = []
for a, b in itertools.combinations(range(19), 2):
    O = (out19[a] & ~(1<<a)) & (out19[b] & ~(1<<b))
    # Check missed vertices: M = all19 & ~union_{x in O} out19[x]
    cov = 0
    for x in range(19):
        if (O >> x) & 1: cov |= out19[x]
    M = all19 & ~cov
    if M.bit_count() >= 2:
        cand_sets.append((O, M, (a, b)))
print(f"Found {len(cand_sets)} size-4 sets O in P_19 missing >=2 vertices (e.g. M sizes: {set(m.bit_count() for _,m,_ in cand_sets)})")
# Greedily pick smallest collection of O's covering all19!
chosen = []
covered = 0
while covered != all19:
    best = max(cand_sets, key=lambda item: (item[0] & ~covered).bit_count())
    chosen.append(best)
    covered |= best[0]
print(f"Covered all 19 vertices of P_19 with {len(chosen)} sets O_i! Missed sets M_i:")
all_M = 0
for idx, (O, M, ab) in enumerate(chosen):
    m_list = [x for x in range(19) if (M >> x) & 1]
    o_list = [x for x in range(19) if (O >> x) & 1]
    print(f"  i={idx}: O={o_list}, M={m_list}")
    all_M |= M
print(f"Total distinct vertices in union of M_i: {all_M.bit_count()}")
