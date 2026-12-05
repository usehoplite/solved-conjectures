from fractions import Fraction
from test_3copy_ce import enum_qks, exact_hdl_minus_v

# Blueprint for HDLottery_{-v}(S) < 1/2:
# Let v = 0.
# We want:
# 1) N-(0) = {x} where x in Z0  ==>  Pr[0 in Q] = 1 in HDLottery_{-0}(S) (or just small).
#    How to make x in Z0 with x -> 0?
#    Use D4 core: 0 -> 1 -> x -> 0? Wait: in D4, 0->1->2->0, 0->3->1, here 1 in Z0, 1->2.
#    So let v = 2, h = 0, x = 1, y = 3:
#    0 -> 1, 1 -> 2, 2 -> 0, 0 -> 3, 3 -> 1.
#    Wait: in D4, 1 is adjacent to 0, 2, 3, and N++[1] = {1, 2, 0} misses 3.
#    If we add more vertices, to keep 1 in Z0, we can just add edges from 3 or to 1?
#    NO: if we add edges w -> 1, then 1 stays adjacent to w and N++[1] doesn't change!
#    Wait: if w -> 1 is added, 1 stays in Z0 as long as w is not in N++[1] (or even if it is, 1 STILL misses 3 and 1 is adjacent to EVERY vertex!).
#    CHECK THAT!! If 1 has incoming arcs from EVERY vertex except 2 (and 1 -> 2), then 1 is adjacent to EVERY vertex in the graph!
#    So the ONLY independent set containing 1 is {1}!
#    And N++[1] = {1, 2} u N+(2)! As long as 3 is NOT in N+(2), {1} misses 3, so 1 is GUARANTEED to be in Z0!!
#
# WHOA!! THAT'S INSANELY CLEAN!!
# Let's apply the EXACT SAME trick to u_0, u_1, u_2!
# Wait: if u_i has incoming arcs from EVERY vertex except its out-neighbor, we must be careful that those incoming arcs are from N+(v) u {a_i}!
# Instead of incoming arcs from other vertices, we can add OUTGOING arcs from u_i to vertices that do NOT reach b_i (the blocker of u_i)!
# Let's check!
# For each i in {0, 1, 2}:
#   Let b_i be a blocker with v -> b_i and b_i -> u_i.
#   Let a_i be the ONLY vertex in R = V \ N[v] with a_i -> u_i.
#   Let a_0 -> a_1 -> a_2 -> a_0 be a C3 (so at most 1 of a_0, a_1, a_2 is in Q!).
#   For u_i to be in Z0:
#     We need u_i to NOT 2-reach b_i, AND every vertex non-adjacent to u_i cannot help u_i 2-reach b_i!
#     Even simpler: make u_i adjacent to EVERY vertex!
#     - From N+(v): add arcs FROM N+(v) TO u_i (safe! None of N+(v) can be in Q when v in Q!).
#     - From {a_i}: add a_i -> u_i.
#     - From {a_j (j != i), u_j (j != i), v}:
#       Wait: v -> u_i is FORBIDDEN (that would cover u_i when v in Q!).
#       u_i -> v is ALLOWED (puts u_i in N-(v), which is FINE since u_i in Z0!!)!
#       Wait: if u_i -> v AND v -> b_i, then u_i -> v -> b_i 2-reaches b_i!
#       SO DON'T DO u_i -> v! Instead, if v is non-adjacent to u_i, can {u_i, v} be a QK?
#       NO! Because v -> b_i ALREADY 1-reaches b_i! Oh! {u_i, v} WOULD 1-reach b_i!
#       AHA!! That's the subtlety!
#       To prevent {u_i, v} from being independent, we need u_i -> v (then u_i -> v -> b_i) OR v -> u_i (then v covers u_i)!
#       WAIT A SECOND! What if b_i is NOT in N+(v), instead b_i is ALSO in Z0?!
#       Let's check! If b_i is in Z0, then b_i -> u_i does NOT cover u_i (since b_i is NEVER in Q!), AND v does NOT have an arc to b_i!
#       HOLD ON!! If v does NOT have an arc to b_i, and u_i -> v, then u_i -> v does NOT 2-reach b_i!!
#       LET'S CHECK THAT!!
#       - u_i -> v (so {u_i, v} is NOT independent!)
#       - b_i -> u_i, and v does NOT point to b_i (in fact b_i -> v, or b_i not in N+(v)!)
#       - Wait: if b_i in Z0, how do we put b_i in Z0?
#       Let's just have b_0 -> b_1 -> b_2 -> b_0... wait, we already know how to put a vertex in Z0:
#       Give it an arc to a vertex that misses some vertex!

# Wait: let's test a 9-vertex graph right now!
# Vertices:
#   v = 0
#   h = 1 (with 0 -> 1, and 1 -> everything else except 0!)
#   Wait: if 0 -> 1 and 1 -> {2,3,4,5,6,7,8}, then 0 reaches EVERYTHING in <= 2 steps!
#   So {0} IS A QK!
#   Let's put u0=2, u1=3, u2=4 with u_i -> 0 (so N-(0) = {2, 3, 4}!).
#   Let a0=5, a1=6, a2=7 with a0->a1->a2->a0 (C3), and a_i -> u_i.
#   Let's check: when 0 in Q, Q = {0} or {0, a_i}!
#   To force u0, u1, u2 into Z0:
#   Notice u0 -> 0 -> 1, so N++[u0] = {u0, 0, 1}.
#   It misses {a0, a1, a2, u1, u2}!
#   If we add arcs:
#     a0 -> u0, a1 -> u1, a2 -> u2 (already there)
#     u0 -> u1, u1 -> u2, u2 -> u0 (no, then u0 -> u1 -> 0, still misses a0, a1, a2!)
#     What about between u_i and a_j (j != i)?
#     If we add u0 -> a1 (then u0 -> a1 -> a2 and u0 -> a1 -> u1, STILL misses a0!)
#     Wait: what about a2 and u0? If we DON'T have edge between u0 and a2, then {u0, a2} is independent!
#     Can {u0, a2} reach a0? YES, a2 -> a0!
#     SO WE NEED a_0, a_1, a_2 TO BE A C_4 OR C_5 (OR P_7), NOT C_3!!
#     OH!! IN A C_5 (a0 -> a1 -> a2 -> a3 -> a4 -> a0), {u0, a_j} CANNOT REACH ALL OF C_5 UNLESS... wait, a2 -> a3 -> a4 misses a0 and a1!

# LET'S TEST C_4 AND C_5 ON a_0..a_{k-1}!!
for k in [3, 4, 5]:
    # v = 0, h = 1
    # u_i = 2 + i (i=0..k-1)
    # a_i = 2 + k + i (i=0..k-1)
    n = 2 + 2 * k
    adj = [(0, 1)] # v -> h
    for i in range(k):
        u = 2 + i
        a = 2 + k + i
        adj.append((1, u)) # h -> u_i
        adj.append((1, a)) # h -> a_i
        adj.append((u, 0)) # u_i -> v
        adj.append((a, u)) # a_i -> u_i
        adj.append((a, 2 + k + (i + 1) % k)) # cycle on a
    # Add edges so u_i is adjacent to all u_j and some a_j?
    # Actually, let's test with a tournament on a (e.g. C5 or T5) and with u_i -> u_j!
    # First, what if {a_0..a_{k-1}} is a CLIQUE (digons a_i <-> a_j) so at most ONE a_i can be in Q?!
    adj_clique = list(adj)
    for i in range(k):
        for j in range(k):
            if i != j and (2 + k + i, 2 + k + j) not in adj_clique:
                adj_clique.append((2 + k + i, 2 + k + j))
    # Wait: if a is a clique, then a_j -> a_i for all j != i, so {u_0, a_1} reaches everything!
    # Instead, if a is a clique, add u_i -> a_j? No, then u_i -> a_j -> a_i!
    # Wait: what if u_0..u_{k-1} are ALL in Z0 because there is a SEPARATE blocker b with b -> u_i AND 0 -> b ABSENT?
    # Let's test k=3 with a = C3, and add extra vertex b = 8 with 1 -> 8, 8 -> u_i, 8 -> a_i? No, then 8 covers u_i!
    qks, _, _ = enum_qks(n, adj)
    z0 = set(range(n)) - set().union(*qks)
    t_opt, _ = exact_hdl_minus_v(n, adj, 0)
    print(f"k={k} cycle: n={n}, |qks|={len(qks)}, z0={z0}, opt={t_opt}")
