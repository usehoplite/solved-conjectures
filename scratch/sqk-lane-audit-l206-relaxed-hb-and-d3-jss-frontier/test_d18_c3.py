from fractions import Fraction
from build_d14_and_target3 import is_sc, all_qks, count_sp, check_upgraded_thm21
from verify_d14_and_target3 import build_D14

def build_D18_C3():
    n, out = build_D14()
    for _ in range(4): out.append(set())
    n = 18
    # T = {14, 15, 16}: C_3: 14->15->16->14 in P_0
    for t in [14, 15, 16]: out[0].add(t)
    out[14].add(15); out[15].add(16); out[16].add(14)
    out[14].add(10); out[15].add(12); out[16].add(13)
    for x in range(7, 14):
        if x != 10: out[x].add(14)
        if x != 12: out[x].add(15)
        if x != 13: out[x].add(16)
    # p = 17: 3-blocked by A={4,5,6} and leaves {1,2,3}, 17 -> 7, {8..13} -> 17, non-adj to T={14,15,16}!
    p = 17
    out[0].add(p)
    for a in [4, 5, 6]: out[p].add(a)
    out[p].add(7)
    for x in range(8, 14): out[x].add(p)
    return n, out

def build_D15_ZeroIn_P():
    # EVEN SIMPLER! What if p=14 has ZERO in-neighbors in P_7?!
    # Wait: if p=14 has 0 -> 14, 14 -> 4,5,6,1,2,3, and NO in-neighbors in F_j (so NO leaf QK B_j can EVER cover 14!),
    # can we keep 0 disjK and 0 SP?!
    # Check! If 14 has NO in-neighbors in F, then every vertex of F is either in N^+(14) or non-adj to 14.
    # If 14 -> P_7 (all 7), then {14} is a singleton QK!
    # If 14 -> {7} ONLY, and 14 is NON-ADJACENT to {8..13}: then {14, 8} is a disjK QK (since 8 is a king of P_7)!
    # What if F is NOT a king-everywhere tournament, e.g., replace P_7 by a 10v or 7v+C_3 where 14 -> 7,
    # and 14 is non-adj ONLY to T={14,15,16} (C_3), and 14 -> 8..13?! No, then {14} 1-reaches P_7!
    # WAIT A SECOND!
    # If 14 -> {7, 8, 9, 10, 11, 12, 13} (Wait: no, 14 -> 7 ONLY, and {8..13} -> 14):
    # What if we ALSO add a SECOND blocked vertex q = 18 that is 3-blocked AND has {7, 8, 9, 10, 11, 12} -> 18?
    # Wait: in D18_C3, why could B_1' = {1, 5, 10} cover p=17? Because 10 -> 17!
    # What if we want EVERY SINGLE LEAF QK TRIPLE (not just minimal {1,5},{2,6},{3,4}!) to FAIL Upgraded Thm 2.1'?!
    # EASY!! Just add **ONE** blocked vertex p_x for EACH x in P_7 (or 4 blocked vertices, since a triple (B_1, B_2, B_3) can add AT MOST 3 vertices of P_7 — one per B_j — because P_7 is a tournament!!)!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # READ THAT AGAIN!!
    # Since P_7 is a tournament (alpha(P_7) = 1), each B_j can include AT MOST ONE vertex of P_7!
    # So (B_1, B_2, B_3) can include AT MOST 3 vertices of P_7!
    # If we have **7** rotated copies of p (or just **4** copies? Wait: each copy p_i has 6 in-neighbors in P_7, so 1 vertex of P_7 covers 6 of the 7 copies!).
    # Instead, if each copy p_i has **ONLY 1** in-neighbor in P_7? No, we need p_i to be adjacent to all of P_7 so {p_i, y} isn't a QK!
    # If p_i -> P_7 \ {i} (6 out-neighbors) and i -> p_i (1 in-neighbor), then p_i 2-reaches all of P_7 (singleton QK!).
    # What if p_i has 2 out-neighbors in P_7? In P_7, 2 vertices miss 1 vertex!
    # Wait: let's FIRST run D18_C3 and inspect it!
    pass

n, out = build_D18_C3()
qks = all_qks(n, out)
disj_k = [q for q in qks if (q & 0b1111) == 0]
sp = count_sp(n, out, qks)
std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
print(f"D18_C3: SC={is_sc(n,out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}")
print(f"  Over ALL leaf QK triples: Std2.1={std}, Up2.1'={up}, det={det}")
in_adj = [set() for _ in range(n)]
for u in range(n):
    for v in out[u]: in_adj[v].add(u)
B = [1, 5]
Ncl = set(B)
for u in B: Ncl |= out[u] | in_adj[u]
F = set(range(n)) - {0,1,2,3} - Ncl
rhb = [x for x in F if ({x} | (in_adj[x] & F)) <= in_adj[17]]
non_nb = [x for x in F if x not in out[17] and x not in in_adj[17]]
print(f"  Minimal leaf base B_1={B}: |F_1|={len(F)}, p=17 non-neighbors in F_1={non_nb}, residual HBs in F_1={rhb}")
