from probe_d4_mod import find_qks
from probe_relaxed_hd import is_sc
from probe_audit_and_target3 import has_kernel, check_sp_vs_weak2is

# Wait: even simpler! In DMK(H), a QK Q with Q cap V(H) = A != empty is valid for ANY nonempty independent set A of H!
# Can a kernel-less source-free digraph H fail Strong P(H), yet have two disjoint independent sets A1, A2 with N+[A1] u N+[A2] = V(H)?
# Try H on 9 vertices:
#   P7 on 0..6
#   7 -> {0,1,2,3}, and 8 -> {4,5,6,7}
#   To make 8 have an in-neighbor without 7 2-reaching 8, and without {8} being a QK:
#   Add 9 with 7 -> 9? No, then 7->9->8 2-reaches 8.
#   Add 9 with {4,5,6} -> 9 -> 8 -> 7 (wait: then 8->4->9 2-reaches 9, so {8} might be a QK if 8 2-reaches 0..3 via 4,5,6 -> 0..3!).
#   YES! In P7, 4,5,6 DO reach 0..3, so {8} WOULD be a QK!
#   To prevent {8} from being a QK, add vertex 9 with 7 -> 9 (and 4,5,6,8 NOT reaching 9 in <=2 steps? Wait: 8->7->9 DOES 2-reach 9!).
#   SO DON'T put 8 -> 7! Put 7 -> 8!
#   Wait: if 7 -> 8, then {7} 1-reaches 8, so 7 -> 8 -> {4,5,6} 2-reaches ALL of P7, making {7} a QK!
#   WHAT IF we put a 2-path between 7 and 8 (no direct arc)? Then {7, 8} IS independent, so {7, 8} IS an out-kernel!
#   WAIT A SECOND!! Look at that catch-22:
#   If A1, A2 are disjoint independent sets with N+[A1] u N+[A2] = V(H):
#   Can A1 FAIL to 2-reach some v in V(H)?
#   Suppose v is at distance >= 3 from A1.
#   Then v not in N+[A1], so v in N+[A2].
#   Also EVERY in-neighbor of v is NOT in N+[A1], so EVERY in-neighbor of v is ALSO in N+[A2]!
#   Let's check on H = P7 + C4? No, P7 is kernel-less, C4 has a kernel.
#   Take H = TWO copies of P7? No, let's just test:
#   What if H = T_4 (wait T4 has Strong P) ... what if H = (P7) -> (C3)?
#   CHECK H = P7 -> C3 (every vertex of P7 has an arc to every vertex of C3, NO arcs from C3 to P7)?
#   No, then any king of P7 1-reaches C3, still non-SP! Wait: in P7 -> C3, A1 = {0} u {7} is NOT independent (0->7)!
#   What about H = C3 -> P7 (every vertex of C3 has an arc to every vertex of P7)?
#   Then any vertex of C3 is a QK of H, and C3 has Strong P, so C3 -> P7 HAS Strong P!
#   WHAT ABOUT H = (P7 + 1 vertex 7) where 7 is a SINK (P7 -> 7)?
#   Then 7 is adjacent to all of P7, so still no Weak-2-IS-Cover.
#   WAIT A SECOND! What if we take H = P7 with 2 vertices 7, 8 where:
#   - 0..6 is P7, EXCEPT we delete NO arcs inside P7.
#   - 7 -> {0,1,2,3}, 8 -> {4,5,6}
#   - 7 -> 8 (so {7,8} not indep), AND add vertex 9 with 8 -> 9 and 9 -> 7? Still 7->8->9!
#   - Add 9, 10 with 8 -> 9 -> 10 -> 7!
#     Check distances from 7: 7 -> {0,1,2,3,8} -> {4,5,6,9}. 10 is at distance 3 from 7!! So {7} is NOT a QK!!
#     Check distances from 8: 8 -> {4,5,6,9} -> {0,1,2,3,10}. 7 is at distance 3 from 8 (unless 4,5,6 -> 7)!! So {8} is NOT a QK!!
#     And what about A1 = {7, 10} (wait 10->7 not indep) -> A1 = {7, 9} (7 not adj to 9!) and A2 = {8, 10} (8 not adj to 10!)?
#     WAIT: A1 = {7, 9} covers {7, 0, 1, 2, 3, 8, 9, 10}! A2 = {8, 10} covers {8, 4, 5, 6, 9, 10, 7}!
#     CHECK IF {7, 9} IS A QK OF H! 7->8->4,5,6; 9->10; YES {7, 9} IS a QK!
#   Instead, make A1 = {7} (distance 3 to 10), A2 = {8, 10} (not a QK? 8->4..6->0..3, 10->7, YES A2 is a QK!).
#   Let's test this exact 11-vertex construction and slight tweaks!

P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]

# Test: Take P7 (0..6) and 7, 8, 9, 10 where:
# 7 -> {0,1,2,3}, 8 -> {4,5,6}, 7 -> 8 -> 9 -> 10 -> 7, and 9 -> 8? No, oriented.
# Wait: if 7 -> 8 and 8 -> 9 -> 10 -> 7, then {7, 9} is a QK and {8, 10} is a QK, so H HAS Strong P!
# To kill Strong P on H while keeping Weak-2-IS-Cover:
# We need EVERY QK of H to intersect, OR no two disjoint QKs to cover V(H), YET two disjoint independent sets A1, A2 cover V(H)!
# Let's test a 5-cycle 7->8->9->10->11->7? No, 7,9 and 8,10 are disjoint QKs.
# WAIT: What if H has NO TWO DISJOINT QKs AT ALL (like P7), yet HAS two disjoint independent sets A1, A2 covering V(H)?!
# Let's check: suppose H is a tournament with alpha(H) = 1? In a tournament, A1 = {u}, A2 = {v}, and if N+[u] u N+[v] = V(H):
# Can u NOT be a king of H?
# YES!! Suppose H is a tournament of order 9 where u -> v, u -> A, v -> B (A u B u {u,v} = V), and NO arc from A to some w in B, and NO arc from u to w, AND v -> w!
# Wait: if u -> v and v -> w, then u -> v -> w MEANS u DOES 2-REACH w!!
# What if v -> u instead?!
# YES!! If v -> u, then u does NOT 1-reach v! If ALL of A has arcs FROM w (w -> A) AND w -> u, then u does NOT 2-reach w!!
# So u is NOT a king of the tournament H!!
# AND STILL N+[u] u N+[v] = V(H)!!
# CHECK IF SUCH A TOURNAMENT H CAN FAIL STRONG P(H)!!
# Take P7 on {0..6}, add u=7, v=8 with:
#   v -> u (8 -> 7)
#   u -> {0, 1, 2, 3} (Wait: to make u NOT a king, pick w = 6, so w -> u and w -> {0, 1, 2, 3}? In P7, N^+(6) = {0, 1, 3}!)
#   YES!! In P7, 6 -> {0, 1, 3}, and {2, 4, 5} -> 6!
#   So set N^+(u) = {0, 1, 3}, and {2, 4, 5, 6, v} -> u!
#   Then u does NOT 2-reach 6 (because N^+(u) = {0, 1, 3} and 6 beats all of {0, 1, 3}!!)! So u is NOT a king!!
#   Now set N^+(v) = {u, 2, 4, 5, 6} and {0, 1, 3} -> v!
#   Check: N^+[u] = {u, 0, 1, 3}, N^+[v] = {v, u, 2, 4, 5, 6} -> N^+[u] u N^+[v] = ALL 9 VERTICES!!
#   TEST THIS EXACT 9-VERTEX TOURNAMENT H_9 RIGHT NOW!!

n = 9
adj = [set(s) for s in P7_adj] + [set(), set()]
u, v = 7, 8
# u -> {0, 1, 3}; {2, 4, 5, 6, v} -> u
adj[u] |= {0, 1, 3}
for x in [2, 4, 5, 6, v]:
    adj[x].add(u)
# v -> {u, 2, 4, 5, 6}; {0, 1, 3} -> v
adj[v] |= {2, 4, 5, 6}
for x in [0, 1, 3]:
    adj[x].add(v)

print("H_9 tournament:")
print("  SC:", is_sc(n, adj))
print("  has_kernel:", has_kernel(n, adj))
qks = find_qks(n, adj)
print("  Kings (QKs):", [sorted(Q) for Q, _ in qks])
sp, res = check_sp_vs_weak2is(n, adj)
print("  Strong P(H_9):", sp, "Weak-2-IS-Cover:", res)

# Verify DMK(H_9) (N=18)!
N = 18
dmk = [set() for _ in range(N)]
for i in range(n):
    for j in adj[i]:
        dmk[i].add(j)
    dmk[i].add(n + i)
    dmk[n + i].add(i)
A1, A2 = {u}, {v}
N1 = A1 | adj[u]
N2 = A2 | adj[v]
Q1 = A1 | {n + x for x in range(n) if x not in N1} | {n + x for x in (N1 - A1) & (N2 - A2)}
Q2 = A2 | {n + x for x in range(n) if x not in N2}
def verify_qk(N, g, Q):
    for a in Q:
        for b in Q:
            if b in g[a]: return False, set()
    n1 = set()
    for a in Q: n1 |= g[a]
    n2 = set()
    for a in n1: n2 |= g[a]
    return (Q | n1 | n2) == set(range(N)), (Q | n1)
ok1, cov1 = verify_qk(N, dmk, Q1)
ok2, cov2 = verify_qk(N, dmk, Q2)
print(f"  DMK(H_9) (N=18, SC={is_sc(N, dmk)}): Q1={sorted(Q1)} valid={ok1}, Q2={sorted(Q2)} valid={ok2}, disjoint={Q1.isdisjoint(Q2)}, StrongP={(cov1|cov2)==set(range(N))}")
