import random
from itertools import combinations
from fractions import Fraction
from test_t3_k2k1 import solve_jss_exact, reach2, get_kings_and_U, is_alpha_le_2, is_source_free, all_qks

# 1. Construct CatchB_8v_exactUb:
# n = 8, SC, alpha <= 2, B tournament (or semicomplete), S = {0,1,2} C3, v* = 7 non-adj to S,
# U(b) = {v*} exact for all b in S, T = {3, 4} <= B with 3 -> v* (N^-(v*) = {3}), 4 -> 3,
# king u = 4 of N^-_T(3) has U(4) = {5} with 5 in K\T, 5 -> 4,
# AND 0 v*-avoiding QKs 1-cover S!
# Let's construct it explicitly and verify!
def make_catchB_8v():
    # Vertices: S = {0, 1, 2} (C3: 0->1->2->0), T = {3, 4} (4->3, 3,4 -> S),
    # v* = 7 (N^-(7) = {3}, 7 non-adj to S, 7 -> 5, 6),
    # K \ {7} = {5, 6}:
    # Need 5 in U(4): so 4 not-> 5, and no 4->x->5. Since 4->0,1,2,3, none of 0,1,2,3 can -> 5!
    # Wait: if 0,1,2 not-> 5, how do 0,1,2 2-reach 5 (since U(b) = {7} exact)?!
    # Via 6!! 0,1,2 -> 6 -> 5!! (And 4 not-> 6, so 6->4 or 6 not~ 4! If 6->4 and 5->4, then 4 not->6 so 4 doesn't 2-reach 5!)
    # Let's check 5's adjacency to S={0,1,2}:
    # We want 0 v*-avoiding QKs to 1-cover S={0,1,2}!
    # Since 5 in K, {5} is a v*-avoiding QK, so 5 must NOT -> all of S!
    # Since 4->0,1,2 and 5 in U(4), 0,1,2 not-> 5! So make 5 non-adj to {0,1,2} (or 5->0, non-adj 1,2)!
    # Wait: if 5 non-adj to {0,1,2} AND 7 non-adj to {0,1,2}, then {5, 7, 0} would be IS of size 3 UNLESS 5 ~ 7!
    # We HAVE 7 -> 5! So 5 ~ 7!
    # Check 3: 3->7, 3->0,1,2. For U(3) to be non-empty (so 3 in B): make 4 in U(3)! (4->3, 3 not->4, and no 3->x->4: since 3->7,0,1,2, none of 7,0,1,2 -> 4! Wait: 6->4 is fine since 3 not->6!)
    # Check 6: 0,1,2 -> 6, 6 -> 5, 6 -> 4, 6 -> 3? No, if 6->3 then 0->6->3->7 puts 7 at dist 3 from 0 (fine!), wait 3->7 means 0->6->3 doesn't 2-reach 7!
    # Wait: to keep 6 in K (king): 6 needs to 2-reach 7,0,1,2,3,4,5!
    # 6 -> 4 -> 0,1,2,3! 6 -> 5! 6 -> 3 -> 7! (Then 6 2-reaches ALL of V!)
    # Wait: if 6->3 and 0->6, does 0 2-reach 7? 0->6->3->7 is dist 3! So 7 is STILL in U(0)!
    # Check 0,1,2 reaching 4: 0,1,2 -> 6 -> 4! (dist 2!)
    # Check 0,1,2 reaching 3: 0,1,2 -> 6 -> 3! (dist 2!)
    # Check 0,1,2 reaching 5: 0,1,2 -> 6 -> 5! (dist 2!)
    # Check 4 reaching 7: 4 -> 3 -> 7! (dist 2!)
    # Check 4 reaching 6: 4 -> 0 -> 6! (dist 2!)
    # Check 4 reaching 5: N^+(4) = {0,1,2,3}, N^+(0,1,2,3) = {0,1,2,6,7} -> 5 NOT in N^2_+[4]! So U(4) = {5} EXACT!
    # Check 5 being a king: 5 -> 4 -> 0,1,2,3; 5 -> 6 -> 3? Wait 5 needs to 2-reach 7 and 6!
    # Add 5 -> 6 (then 5->6->3,4,5 and 5->4->0,1,2,3), and 5 -> 3 -> 7! (Wait: if 5->3 and 4->3, does 5->3 hurt anything? No, 5 in K!)
    # Check 7 being a king: 7 -> 5 -> 3,4,6; 7 -> 6 -> 4,5,3; need 7 to 2-reach 0,1,2!
    # Since 7 -> 4 -> 0,1,2! (Wait: 4->3->7 and 7->4 gives 4<->7? No, 4 not->7, so 7->4 is oriented! And 3->7->4 would let 3 2-reach 4! Instead, let 7->5 and 5->0? No, then 5 covers 0; let 7->6 and 6->... wait 6 not->0,1,2. If 7->5 and 5->0,1? Wait if 5->0,1 (not 2) and 7->6 and 6->2? Let's check!)
    # Better: 7 -> 4? Then 3->7->4 puts 4 in N^2_+[3], so 3 would be a king unless U(3) has 5 or 6!
    # Check U(3) if 7->4: N^+(3)={0,1,2,7}, N^2_+[3]={0,1,2,3,4,5,6,7}! So don't put 7->4!
    # Instead, keep 3 not->5, 7 not->4, and make 5 -> 0, 1 (NOT 2) and 6 -> 2 (NOT 0, 1)? Wait 2->6 is already an arc!
    # What if 7 -> 4 is NOT used, and instead 5 -> 0, 1, and 5 non-adj 2, and 7 -> 2? No, 7 non-adj S!
    # Wait: if 7 non-adj S, how does 7 2-reach S={0,1,2}?! Via 5 and 6! So 5 and 6 TOGETHER must cover S={0,1,2}!
    # E.g. 5 -> 0, 1 (5 non-adj 2) and 6 -> 2 (digon 2<->6, OR 2->0->6 so 2 not->6? If 2 not->6 then 2->0->6 is dist 2 to 6, so 2 wouldn't 2-reach 5!).
    # So allow digon 2 <-> 6 (or just 5->0, 5->1, 6->2, 2->6)!
    n = 8
    out = {u: set() for u in range(n)}
    # S = {0,1,2} C3
    out[0].add(1); out[1].add(2); out[2].add(0)
    # 0,1,2 -> 6
    out[0].add(6); out[1].add(6); out[2].add(6)
    # T = {3,4}: 4->3, 3,4 -> 0,1,2; 3 -> 7
    out[4].update([3, 0, 1, 2])
    out[3].update([7, 0, 1, 2])
    # 6 -> 3, 4, 5, 2 (digon 2<->6 so 7->6->2 reaches 2!)
    out[6].update([3, 4, 5, 2])
    # 5 -> 3, 4, 6, 0, 1 (5 non-adj 2!)
    out[5].update([3, 4, 6, 0, 1])
    # 7 -> 5, 6 (7 non-adj 0,1,2,4!)
    out[7].update([5, 6])
    # Check B = {0,1,2,3,4}: is B tournament? 0,1,2 C3, 4->3, 3,4->0,1,2 => YES, tournament!
    return n, out

n, out = make_catchB_8v()
K, B, U = get_kings_and_U(n, out)
S = {0, 1, 2}
vstar = 7
qks = all_qks(n, out)
vstar_avoid_cov_S = [sorted(Q) for Q, n1 in qks if vstar not in Q and S <= n1]
w_out2 = [w for w in K - {vstar} if not any(w in out[b] for b in S)]
t_val, _ = solve_jss_exact(n, qks)
print(f"CatchB_8v: SF={is_source_free(n, out)}, alpha<=2={is_alpha_le_2(n, out)}, K={sorted(K)}, B={sorted(B)}")
for b in sorted(B): print(f"  U({b}) = {sorted(U[b])}")
print(f"  v*-avoiding QKs 1-covering S: {vstar_avoid_cov_S}")
print(f"  Outcome II kings (K\\{{v*}}, no S->w): {sorted(w_out2)}")
print(f"  Exact JSS t* = {t_val}")

# 2. Check K2+K1 remaining subcase: how often does our P'-SoS + Q* condition hold directly?
rng = random.Random(20261205)
tot = 0
clean_p_prime = 0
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
    tot += 1
    # Check if there EXISTS z1 in u01 such that N1 == empty AND every k in A1 has k -> 0
    ok = False
    for z1 in u01:
        N1 = {k for k in K if k != z1 and k not in out[z1] and z1 not in out[k]}
        A1 = {k for k in K if z1 in out[k]}
        if not N1 and all(0 in out[k] for k in A1):
            ok = True; break
    if ok: clean_p_prime += 1
    if tot >= 100: break
print(f"Remaining K2+K1: {clean_p_prime}/{tot} satisfy N1=empty & A1->0 directly for some z1 in U01")
