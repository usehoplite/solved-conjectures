import random
from itertools import combinations
from fractions import Fraction
from test_t3_k2k1 import solve_jss_exact, reach2, get_kings_and_U, is_alpha_le_2, is_source_free, all_qks

# Test on 100 real remaining-subcase K2+K1 digraphs:
# Check if we can find ANY non-negative weight vector w (even w on V, p=w, q=0)
# where Q* + A1-SoS + SoS_2 all give < 1/2!
# Better yet: test the EXACT Farkas LP with ONLY the QKs used by our proof:
#   - singletons {k} for k in K
#   - allowed pairs {x, y} for x not~ y, {x, y} not in {{0,1}, {0,2}}
#   (Notice: Q* is ALREADY in this set! A1-SoS uses {k}, {k,0}, {k,1}, {k,k'} which are ALL in this set!)
# Wait: in K2+K1 with B={0,1,2} and U01!=empty, U02!=empty, EVERY QK of D IS in this set!!
# Because any QK has size <= 2 (since alpha<=2), and {0},{1},{2},{0,1},{0,2} are NOT QKs!
# Wait: so the FULL QK set Q(D) IS literally {{k}: k in K} U {{x,y}: x not~ y, {x,y} not in {{0,1},{0,2}}}!

# Now check: in our remaining-subcase K2+K1 digraphs, how often does:
#   (1) {z1} alone cover {0,1,2}?
#   (2) U(0) cap U(2) contain a king z2 vs ONLY {1}?
#   (3) What is the EXACT structure of C1, A1, N1?
rng = random.Random(20261205)
cnt = 0
only_1_in_u02 = 0
n1_nonempty = 0
c1_nonempty = 0
for trial in range(40000):
    n = rng.randint(5, 8)
    out = {u: set() for u in range(n)}
    out[1].add(2)
    if rng.random() < 0.2: out[2].add(1)
    for u in range(n):
        for v in range(n):
            if u == v or {u, v} in ({0, 1}, {0, 2}, {1, 2}): continue
            if rng.random() < 0.55: out[u].add(v)
    out[0].discard(3); out[1].discard(3); out[2].discard(3)
    for x in [x for x in range(n) if 3 in out[x]]:
        out[0].discard(x); out[1].discard(x)
    if not is_source_free(n, out) or not is_alpha_le_2(n, out): continue
    K, B, U = get_kings_and_U(n, out)
    if B != {0, 1, 2}: continue
    u01, u02 = U[0] & U[1], U[0] & U[2]
    if not u01 or not u02: continue
    if any((0 not in out[z] and z not in out[0]) for z in (u02 & K)): continue
    cnt += 1
    if u02 == {1}:
        only_1_in_u02 += 1
    z1 = min(u01)
    N1 = {k for k in K if k != z1 and k not in out[z1] and z1 not in out[k]}
    C1 = {k for k in K if k == z1 or k in out[z1]}
    if N1: n1_nonempty += 1
    if len(C1) > 1: c1_nonempty += 1
    if cnt >= 100: break

print(f"Remaining K2+K1 stats (n={cnt}): u02=={{1}}: {only_1_in_u02}, N1!=empty: {n1_nonempty}, |C1|>1: {c1_nonempty}")

# Now test an ABSTRACT worst-case check:
# Suppose B = {0,1,2} (1->2, 0 not~ 1, 0 not~ 2), z1 in K with z1->0,1,2,
# K = {z1} U C1 U A1 (where 0,1 not-> A1, so A1 -> 0,1), and 2 -> A1!
# Let's solve for min t* of THIS abstract graph with C1=C3, A1=C3, and check if t* < 1/2 is EVER possible!
def test_abstract_counterexample():
    # Try to build an abstract graph with:
    # B = {0,1,2} (1->2)
    # z1 = 3: 3->0,1,2, 3->C1, A1->3
    # A1 = {4,5,6} (C3: 4->5->6->4), A1->0, A1->1, 2->A1 (and A1 not-> 2)
    # C1 = {7,8,9} (C3: 7->8->9->7), 0,1,2 -> C1, C1 -> A1? Or A1 -> C1?
    # Wait: if 0,1 -> C1 and C1 -> 3, then 0->C1->3 contradicts z1 in U(0)! So C1 CANNOT -> 3 (already 3->C1!).
    # What about arcs between A1 and C1? Try both directions!
    for a1_to_c1 in [True, False]:
        n = 10
        out = {u: set() for u in range(n)}
        out[1].add(2)
        # z1 = 3 -> 0,1,2 and 3 -> 7,8,9
        out[3].update([0, 1, 2, 7, 8, 9])
        # A1 = {4,5,6} -> 3, 0, 1; 2 -> A1
        out[4].add(5); out[5].add(6); out[6].add(4)
        for a in [4, 5, 6]:
            out[a].update([3, 0, 1])
            out[2].add(a)
        # C1 = {7,8,9}: 0,1,2 -> C1
        out[7].add(8); out[8].add(9); out[9].add(7)
        for c in [7, 8, 9]:
            out[0].add(c); out[1].add(c); out[2].add(c)
        for a in [4, 5, 6]:
            for c in [7, 8, 9]:
                if a1_to_c1: out[a].add(c)
                else: out[c].add(a)
        K, B, U = get_kings_and_U(n, out)
        qks = all_qks(n, out)
        t_val, _ = solve_jss_exact(n, qks)
        print(f"Abstract10 (A1->C1={a1_to_c1}): alpha<=2={is_alpha_le_2(n, out)}, B={sorted(B)}, U01={sorted(U[0]&U[1])}, U02={sorted(U[0]&U[2])}, t*={t_val}")

test_abstract_counterexample()
