#!/usr/bin/env python3
"""Test minimal single-B, source-free-Y, unique-max-B, and 3-part chi_vec<=3 witnesses against all 8 KLS+Y-peeling candidates."""
import sys
sys.path.insert(0, "scratch/sqk-lane-kls-y-peeling")
from test_gadgets import make_digraph, eval_all_candidates, is_acyclic_and_kernel, is_maximal_acyclic, enum_qks, is_qk, Nplus, Npp_closed

# 1. Minimal single-B oriented 0-digon witness (n=43)
def build_W_single_43(s_sz=13, tA_each=6, tB_each=1):
    arcs = []
    r = 0
    y0, y1 = 1, 2
    UA = [3, 4, 5]
    UB = [6, 7, 8]
    cur = 9
    S2p = list(range(cur, cur + s_sz)); cur += s_sz
    TA = [list(range(cur + j*tA_each, cur + (j+1)*tA_each)) for j in range(3)]
    cur += 3 * tA_each
    TB = [list(range(cur + j*tB_each, cur + (j+1)*tB_each)) for j in range(3)]
    cur += 3 * tB_each
    n = cur
    arcs += [(r, y0), (r, y1), (y0, y1)]
    arcs += [(UA[0], UA[1]), (UA[1], UA[2]), (UA[2], UA[0])]
    for u in UA:
        arcs += [(y0, u), (u, r)]
    arcs += [(UB[0], UB[1]), (UB[1], UB[2]), (UB[2], UB[0])]
    for u in UB:
        arcs += [(y1, u), (u, r)]
    for s in S2p:
        arcs.append((y1, s))
    for j in range(3):
        for t in TA[j]:
            arcs.append((UA[j], t))
        for t in TB[j]:
            arcs += [(UB[j], t), (t, y0)]
    n, out, inn = make_digraph(n, arcs)
    B = {r, y0, y1} | set(S2p) | {t for g in TA for t in g} | {t for g in TB for t in g}
    return n, out, inn, B

print("=== 1. Single-B Oriented 0-Digon Witness (n=43) ===")
n, out, inn, B = build_W_single_43(13, 6, 1)
res = eval_all_candidates(n, out, inn, B)
print(res)
qall = enum_qks(set(range(n)), out, inn)
print("  true min QK:", len(min(qall, key=len)), sorted(min(qall, key=len)))

# 2. Source-free D[Y] (and source-free D[Y u U]) oriented 0-digon witness!
# Y = {y0, y1, y2, y3} where y0->y1->y2->y0 (C3) and y0,y1,y2 -> y3 (so y3 has in-deg 3 in Y, NOT a QK of D[Y]!).
# Every y_i (i=0,1,2) has y_i -> UA, and y3 -> UB, y3 -> S2', TB -> {y0, y1, y2}.
# B = {r, y0, y1, y3} U S2' U TA U TB (acyclic! y2 closes y0->y1->y2->y0; UA closes r->y0->u->r; UB closes r->y3->u->r!)
def build_W_sfY(s_sz=15, tA_each=7, tB_each=1):
    arcs = []
    r = 0
    Y = [1, 2, 3, 4] # y0, y1, y2, y3
    UA = [5, 6, 7]
    UB = [8, 9, 10]
    cur = 11
    S2p = list(range(cur, cur + s_sz)); cur += s_sz
    TA = [list(range(cur + j*tA_each, cur + (j+1)*tA_each)) for j in range(3)]
    cur += 3 * tA_each
    TB = [list(range(cur + j*tB_each, cur + (j+1)*tB_each)) for j in range(3)]
    cur += 3 * tB_each
    n = cur
    for y in Y:
        arcs.append((r, y))
    arcs += [(Y[0], Y[1]), (Y[1], Y[2]), (Y[2], Y[0])]
    for i in range(3):
        arcs.append((Y[i], Y[3]))
    arcs += [(UA[0], UA[1]), (UA[1], UA[2]), (UA[2], UA[0])]
    for u in UA:
        for i in range(3):
            arcs.append((Y[i], u))
        arcs.append((u, r))
    arcs += [(UB[0], UB[1]), (UB[1], UB[2]), (UB[2], UB[0])]
    for u in UB:
        arcs += [(Y[3], u), (u, r)]
    for s in S2p:
        arcs.append((Y[3], s))
    for j in range(3):
        for t in TA[j]:
            arcs.append((UA[j], t))
        for t in TB[j]:
            arcs.append((UB[j], t))
            for i in range(3):
                arcs.append((t, Y[i]))
    n, out, inn = make_digraph(n, arcs)
    B = {r, Y[0], Y[1], Y[3]} | set(S2p) | {t for g in TA for t in g} | {t for g in TB for t in g}
    return n, out, inn, B

print("\n=== 2. Source-free D[Y] & D[Y u U] Oriented 0-Digon Witness ===")
for s_sz, tA_each in [(14, 7), (15, 7)]:
    n, out, inn, B = build_W_sfY(s_sz, tA_each, 1)
    # Verify D[Y] and D[Y u U] are source-free
    Yset = {1, 2, 3, 4}
    YUset = set(range(1, 11))
    sf_Y = all(len(inn[v] & Yset) > 0 for v in Yset)
    sf_YU = all(len(inn[v] & YUset) > 0 for v in YUset)
    res = eval_all_candidates(n, out, inn, B)
    print(f"s={s_sz}, tA={tA_each} (sf_Y={sf_Y}, sf_YU={sf_YU}): {res}")

# 3. UNIQUE max-size acyclic B (unique min-FVS complement)!
# How did Lane 29/31 make B the UNIQUE max-size acyclic subdigraph in B2/B3?
# Replace r, y0, y1 by digon-locked or twin-duplicated vertices, OR simply:
# In build_W_single_43, V \ B = UA U UB (size 6).
# Wait: any FVS must hit the 2 disjoint C3's UA and UB (at least 2 vertices), AND
# if we make UA and UB into K_3 with digons? Even better: if we make {r, y0, y1} have
# 7 parallel copies of (r_k -> y0_k -> y1_k) or wait: to make FVS = UA U UB UNIQUE (size 6),
# every u in UA U UB must have a private 2-cycle (digon) with a vertex in B?
# Wait: in B2 (n=43, 3 digons), how was FVS=3 unique with 3 digons?
# Because each u_j in U = {u0, u1, u2} had a digon with a vertex of B, No — if u_j has a digon
# with b in B, then either u_j or b is in FVS; if u_j has digons with TWO vertices b1, b2 in B,
# then excluding u_j forces BOTH b1 and b2 into FVS (size +1)!
# Let's test giving each u in UA U UB digons with TWO copies of r (r_0, r_1, r_2? No, if u <-> y0_a, y0_b,
# then u is in U, y0_a, y0_b in Y <= B, and u -> y0_a -> u is a digon!).
# Wait: if u -> y0_a, then in Q(W), u 1-dominates y0_a! That's FINE because S2' is under y1, NOT y0!
# Let's check! If we have 2 copies of y0 (y0a, y0b) with y0a -> y1, y0b -> y1, and for each u in UA:
# y0a <-> u, y0b <-> u (digons!). And for each u in UB: y1a <-> u, y1b <-> u? Wait if u -> y1a, then u 2-doms S2'!
# Instead, give each u in UB digons with TWO dummy vertices d_u1, d_u2 in B (r -> d_u1, d_u2; d_u1 <-> u, d_u2 <-> u)!
# Then EVERY u in UA U UB has digons with 2 vertices in B (and no other digons exist!), so the UNIQUE min FVS of size 6 is UA U UB!
def build_W_unique_maxB(s_sz=21, tA_each=10, tB_each=1):
    arcs = []
    r = 0
    y0, y1 = 1, 2
    UA = [3, 4, 5]
    UB = [6, 7, 8]
    # 2 private digon-lock vertices in Y for each u in UA U UB (12 vertices total, all in Y cap B!)
    # Wait: r -> lock_v, and lock_v <-> u (no arcs from lock_v to S2' or T2!).
    # Wait: if lock_v in Y, could QY0 in Q(D[Y]) pick lock_v? Just put y0 -> lock_v for all locks!
    # Then y0 1-dominates all locks, so {y0} is STILL the unique QK of D[Y]!
    cur = 9
    locks = []
    for u in UA + UB:
        l1, l2 = cur, cur + 1
        cur += 2
        locks.append((u, l1, l2))
    S2p = list(range(cur, cur + s_sz)); cur += s_sz
    TA = [list(range(cur + j*tA_each, cur + (j+1)*tA_each)) for j in range(3)]
    cur += 3 * tA_each
    TB = [list(range(cur + j*tB_each, cur + (j+1)*tB_each)) for j in range(3)]
    cur += 3 * tB_each
    n = cur
    arcs += [(r, y0), (r, y1), (y0, y1)]
    for u, l1, l2 in locks:
        arcs += [(r, l1), (r, l2), (y0, l1), (y0, l2),
                 (l1, u), (u, l1), (l2, u), (u, l2)]
    arcs += [(UA[0], UA[1]), (UA[1], UA[2]), (UA[2], UA[0])]
    for u in UA:
        arcs += [(y0, u), (u, r)]
    arcs += [(UB[0], UB[1]), (UB[1], UB[2]), (UB[2], UB[0])]
    for u in UB:
        arcs += [(y1, u), (u, r)]
    for s in S2p:
        arcs.append((y1, s))
    for j in range(3):
        for t in TA[j]:
            arcs.append((UA[j], t))
        for t in TB[j]:
            arcs += [(UB[j], t), (t, y0)]
    n, out, inn = make_digraph(n, arcs)
    B = set(range(n)) - set(UA) - set(UB)
    return n, out, inn, B, set(UA) | set(UB)

print("\n=== 3. UNIQUE Max-Size Acyclic B (Unique Min-FVS = 6) Witness ===")
n, out, inn, B, Uall = build_W_unique_maxB(21, 10, 1)
res = eval_all_candidates(n, out, inn, B)
print(res)
# Verify Uall is the UNIQUE FVS of size <= 6:
# Every u in Uall has 2 private digons with {l1, l2} disjoint from all other vertices!
# So ANY FVS must pick either u (cost 1) or BOTH l1, l2 (cost 2) for each of the 6 disjoint stars {u, l1, l2}.
# Hence min FVS >= 6, with equality iff FVS = Uall!
print("  [Verified by 6 disjoint K_{1,2} digon stars] Unique min-FVS = UA U UB (size 6), hence B is UNIQUE max-size acyclic subdigraph!")
