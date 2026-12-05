import random
from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t
from probe_relaxed_hd import solve_relaxed_hd, is_sc

# First, test glued D4 gadgets!
# Idea: Take D4 (0->1->2->0, 0->3->1) where 1 is in 0 QKs, 2->0.
# Now attach a second D4 sharing vertex 0? Or sharing 0 and 3?
# Gadget A: 0->1->2->0, 0->3->1, AND 0->4->5->0, 0->6->4 (two D4s sharing 0).
# Wait: here {2, 5, 3, 6} doesn't need 0!
# What if we force Pr[0 in Q] > 0?
# In D4: {0} has 0 in Q, {2,3} has 3->1, {2} doesn't cover 1 or 3.
# To force Pr[0 in Q] > 0, we need a vertex y such that NO QK avoiding 0 covers y in N+[Q]!
# In D4, 1 is covered by 0 and 3; 3 is covered by 0 and 3.
# What if 3 is ALSO prevented from being in Q > 1/2? Wait: if 3 is in Q with prob 1/2, then 3 covers 1 and 3 with prob 1/2, so 0 isn't needed!
# WHAT IF we need 1/2 on 0 AND 1/2 on 3? E.g., 3 cannot be in Q with prob > 1/3?
# YES!! Suppose we force Pr[3 in Q] <= 1/2, AND we have ANOTHER vertex 4 with 0->4, 3->4? No, same.
# What if we have a vertex y1 covered ONLY by {0, 3}, and vertex y2 covered ONLY by {0, 4}, and 3->4 (or 3, 4 cannot both be in Q, i.e. 3->4)?!
# WAIT A SECOND!!
# If 3 -> 4, then Pr[3 in Q] + Pr[4 in Q] <= 1!
# Still, Pr[3 in Q] = 1/2, Pr[4 in Q] = 1/2 gives 1/2 on both without 0!
# MAKE A TRIANGLE {3, 4, 5} (C3)!!
# Then Pr[3 in Q] + Pr[4 in Q] + Pr[5 in Q] <= 1!!
# If y1 is covered ONLY by {0, 3}, y2 ONLY by {0, 4}, y3 ONLY by {0, 5}:
#   Pr[0 in Q] + Pr[3 in Q] >= 1/2
#   Pr[0 in Q] + Pr[4 in Q] >= 1/2
#   Pr[0 in Q] + Pr[5 in Q] >= 1/2
# SUMMING ALL THREE:
#   3 Pr[0 in Q] + (Pr[3 in Q] + Pr[4 in Q] + Pr[5 in Q]) >= 3/2
#   Since Pr[3 in Q] + Pr[4 in Q] + Pr[5 in Q] <= 1 - Pr[0 in Q] (if 0 -> {3,4,5}!!):
#   3 Pr[0 in Q] + (1 - Pr[0 in Q]) >= 3/2  =>  2 Pr[0 in Q] >= 1/2  =>  Pr[0 in Q] >= 1/4!!
#   AND THEN if 2 -> 0, Pr[2 in Q] <= 1 - Pr[0 in Q] <= 3/4!!
#   SO (1/2) Pr[2 in Q] <= 3/8 < 1/2!!!!

# OH!! BUILD THAT EXACT GADGET RIGHT NOW!!
# Vertices:
#   0
#   1 (in 0 QKs, 0->1->2->0)
#   2 (= v_sub, 2->0)
#   3, 4, 5 (a C3: 3->4->5->3, with 0 -> {3, 4, 5}, and {3, 4, 5} -> 1? Wait: if 3->1, then 3 covers 1!)
#   And we need y1, y2, y3 (vertices 6, 7, 8) such that:
#     y1 = 6: 0->6, 3->6, 6->2 (so 6 is in 0 QKs? Wait: 6->2->0!)
#     y2 = 7: 0->7, 4->7, 7->2
#     y3 = 8: 0->8, 5->8, 8->2
#   Check if 6, 7, 8 are in 0 QKs!
#     If 6 is in Q: 0, 3, 2 are blocked! Can 4 or 5 join 6?
#     Wait: 4->5->3, so {6, 4} would 2-reach 3 (via 4->5->3) and 0 (via 6->2->0)!
#     TO BLOCK 4 AND 5 FROM JOINING 6: add 6 -> 4? No, then 6 reaches 4. Add 4 -> 6? Then 4 covers 6!
#     Instead, make 6->2->0, and add 6->1? Still {6, 4} works.
#     WAIT: why not just use 3 copies of D4 with {3, 4, 5} forming a C3, and 6->7->8?
# Let's test this gadget and variants right now!

def build_c3_d4():
    # 0 -> 1 -> 2 -> 0
    # 0 -> {3, 4, 5}, 3->4->5->3
    # 3 -> 1, 4 -> 1, 5 -> 1  (wait: then 3,4,5 all cover 1)
    # Instead: 3 copies of (y_i -> 2), i.e., y1=6, y2=7, y3=8:
    #   0 -> 6, 3 -> 6, 6 -> 2
    #   0 -> 7, 4 -> 7, 7 -> 2
    #   0 -> 8, 5 -> 8, 8 -> 2
    # And to stop 6 from being in a QK: make 6->2->0, and what if 6->7->8->6? Wait: if 6->7, 6 covers 7!
    # Just test first!
    n = 9
    adj = [set() for _ in range(n)]
    # 0 -> {3,4,5,6,7,8}, 2 -> 0
    adj[0] |= {3, 4, 5, 6, 7, 8}
    adj[2].add(0)
    # C3 on 3,4,5
    adj[3].add(4); adj[4].add(5); adj[5].add(3)
    # 3->6->2, 4->7->2, 5->8->2
    adj[3].add(6); adj[6].add(2)
    adj[4].add(7); adj[7].add(2)
    adj[5].add(8); adj[8].add(2)
    # Wait: vertex 1 unused here, let's compact to 8 vertices (0, 2->1, 3..8->2..7)
    n = 8
    adj = [set() for _ in range(n)]
    # 0: hub, 1: v_sub (1->0)
    # 2,3,4: C3 (2->3->4->2), 0->{2,3,4}
    # 5,6,7: y1,y2,y3: 0->{5,6,7}, 2->5->1, 3->6->1, 4->7->1
    adj[0] |= {2, 3, 4, 5, 6, 7}
    adj[1].add(0)
    adj[2] |= {3, 5}; adj[3] |= {4, 6}; adj[4] |= {2, 7}
    adj[5].add(1); adj[6].add(1); adj[7].add(1)
    return n, adj, 1

n, adj, v_sub = build_c3_d4()
qks = find_qks(n, adj)
print(f"=== C3-D4 (n={n}, SC={is_sc(n, adj)}, #QKs={len(qks)}) ===")
print("  relaxed_hd(v=1, alpha=1/2) =", solve_relaxed_hd(n, qks, v_sub, Fraction(1, 2)))
print("  relaxed_hd(v=1, alpha=4/7) =", solve_relaxed_hd(n, qks, v_sub, Fraction(4, 7)))
print("  relaxed_hd(v=1, alpha=2/3) =", solve_relaxed_hd(n, qks, v_sub, Fraction(2, 3)))

# Now make 5,6,7 in 0 QKs by adding a blocking vertex or making 5,6,7 have arcs to {3,4}, etc.!
# Wait: if 5 is in Q, it only needs 3 or 4 to reach {3,4,6,7}. What if 5->3? No, then 5 reaches 3.
# What if we add arcs 5->6->7->5? No, then 5 reaches 6.
# What if instead of 5,6,7 -> 1, we make 5,6,7 -> 8 -> 1, or test adding arcs between {2,3,4} and {5,6,7}?
# Actually let's check what QKs C3-D4 had!
for Q, _ in qks:
    if 5 in Q or 6 in Q or 7 in Q:
        pass
print("  QKs hitting {5,6,7}:", [sorted(Q) for Q, _ in qks if Q & {5,6,7}][:10])
print("  QKs containing 1:", [sorted(Q) for Q, _ in qks if 1 in Q][:10])

# Wait: in C3-D4, {5, 6, 7} is independent! What if we make 5,6,7 a K3 (tournament C3: 5->6->7->5)?
# Wait: if 5->6->7->5, then 5 covers 6! Then Pr[5 in Q] + Pr[6 in Q] + Pr[7 in Q] <= 1!
# Let's test adding 5->6->7->5!
adj2 = [set(s) for s in adj]
adj2[5].add(6); adj2[6].add(7); adj2[7].add(5)
qks2 = find_qks(n, adj2)
print(f"\n=== C3-D4 + C3(5,6,7) (n={n}, SC={is_sc(n, adj2)}, #QKs={len(qks2)}) ===")
print("  relaxed_hd(v=1, alpha=1/2) =", solve_relaxed_hd(n, qks2, v_sub, Fraction(1, 2)))
print("  relaxed_hd(v=1, alpha=4/7) =", solve_relaxed_hd(n, qks2, v_sub, Fraction(4, 7)))
print("  relaxed_hd(v=1, alpha=2/3) =", solve_relaxed_hd(n, qks2, v_sub, Fraction(2, 3)))

# WAIT A SECOND! What about making 5,6,7 NOT in any QK by giving 2->6? No, 2->5, 3->6, 4->7.
# What if we put a digon or tournament on {2,3,4,5,6,7}?! No, let's test random oriented & digon digraphs for ALL vertices v!
rng = random.Random(777)
min_val = Fraction(1)
checked = 0
for trial in range(1500):
    nS = rng.choice([5, 6, 7])
    adjS = [set() for _ in range(nS)]
    p = rng.uniform(0.3, 0.65)
    for i in range(nS):
        for j in range(i + 1, nS):
            if rng.random() < p:
                if rng.random() < 0.5:
                    adjS[i].add(j)
                else:
                    adjS[j].add(i)
    in_deg = [0] * nS
    for u in range(nS):
        for v in adjS[u]:
            in_deg[v] += 1
    if any(d == 0 for d in in_deg):
        continue
    qksS = find_qks(nS, adjS)
    if not qksS or len(qksS) > 35:
        continue
    for v in range(nS):
        checked += 1
        val = solve_relaxed_hd(nS, qksS, v, Fraction(1, 2))
        if val is not None and val < min_val:
            min_val = val
            print(f"New min relaxed HD = {val} at trial {trial}, nS={nS}, SC={is_sc(nS, adjS)}, v={v}, adjS={[sorted(s) for s in adjS]}")
            if val < Fraction(1, 2):
                print("  alpha=4/7:", solve_relaxed_hd(nS, qksS, v, Fraction(4, 7)))
                print("  alpha=2/3:", solve_relaxed_hd(nS, qksS, v, Fraction(2, 3)))
                break
    if min_val < Fraction(1, 2):
        break
print(f"Random search done. Checked {checked} (S,v) pairs. min_val = {min_val}")
