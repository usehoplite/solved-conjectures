from fractions import Fraction
from build_d14_and_target3 import is_sc, all_qks, count_sp, check_upgraded_thm21

# Exact D14 construction from Lane 202 (let's verify!):
# Recall: for ANY 4-vertex digraph H on {0,1,2,3} that has NO 1-OKP (like S_4^*: 0->1->2->0, 3->0,1,2),
# how do you turn a 4-vertex non-1-OKP into a 0-SP |K|=4 digraph D?
# Take K = {0, 1, 2, 3} (4 vertices).
# For each i in {0, 1, 2, 3}, we want:
#   - D^(2)[K] = S_4^* (or tournament on A!),
#   - Actually, in Lane 202, D14 has n=14, 56 QKs, 0 disjK, 0 SP!
# Let's test 8v base + 4 private vertices P (12v) + 2 vertices!
# Wait: in 8v base (K={0,1,2,3}, A={4,5,6,7} with 4->5->6->7->4, 4->6, 5->7):
# Let's see what happens if we add p_0, p_1, p_2, p_3 with k_i -> p_i and p_i -> A (or A -> p_i)!
# Wait: to kill Strong P pair ({0,1}, {2,3}), we just need ONE vertex v that is NOT 1-covered by {0,1} u {2,3}?
# NO! {0,1} u {2,3} = K, which 1-covers ALL of V(D)!!
# OH!! THAT'S WHY!!
# To kill Strong P pair (Q_1, Q_2) where Q_1 cap K = {0,1} and Q_2 cap K = {2,3}:
# We MUST kill Q_1 = {0,1} (or Q_2 = {2,3}) from BEING A QK AT ALL!!
# How do you stop {0, 1} from being a QK?
# Make 0 and 1 NOT 2-reach 2 (or 3)!!
# In 8v base, 0 -> a_2 -> 2 2-reached 2!
# So DON'T put 0 -> a_2!!
# Put ONLY ONE k_j -> a_i!! Specifically, k_{i+1} -> a_i (or k_j -> a_i iff (j, i) is an arc of S_4^*!!)!
# WHOA!! STOP EVERYTHING!!
# CHECK THAT!!
# Let H be S_4^*: 0->1, 1->2, 2->0, 0->3, 1->3, 2->3 (wait: 3 is sink, so 3->0,1,2 instead: 3->0, 3->1, 3->2, 0->1, 1->2, 2->0)!
# Now for each i in {0, 1, 2, 3}, put a_i -> i, AND put k_j -> a_i iff j -> i in S_4^*!!
# Check: in S_4^* = {0->1, 1->2, 2->0, 3->0, 3->1, 3->2}:
# - Who 1-reaches a_0? {2, 3} -> so 2, 3 2-reach 0! (1 does NOT 2-reach 0!)
# - Who 1-reaches a_1? {0, 3} -> so 0, 3 2-reach 1! (2 does NOT 2-reach 1!)
# - Who 1-reaches a_2? {1, 3} -> so 1, 3 2-reach 2! (0 does NOT 2-reach 2!)
# - Who 1-reaches a_3? NOBODY in K!! (If 3 is source in S_4^*, wait: we need K to 1-reach a_3! So make S_4^* have NO source: 0->1->2->0, 0->3, 3->1, 3->2, i.e., the 4-tournament!)
# WAIT A SECOND!!
# On the 4-tournament T_4: 0->1, 1->2, 2->0, 0->3, 1->3, 3->2 (wait: 0->3, 3->2, 2->0 is a C_3, 0->1->2->0 is a C_3, 1->3->2 is a path!):
# Let's test ALL 4-vertex digraphs H on K={0,1,2,3} where:
#   - K = {0,1,2,3}, A = {4,5,6,7} (a_i -> i, and j -> a_i iff j -> i in H),
#   - AND A is a tournament / digon-clique / etc.!
def test_subdiv_k4():
    # Actually, let's test the 4-tournament T_4 = {(0,1),(1,2),(2,0),(0,3),(1,3),(3,2)} (no source: in-deg >= 1 for all!)
    # Wait: in T_4, in-neighbors: 0<-{2}, 1<-{0}, 2<-{1,3}, 3<-{0,1}.
    # Let's test K={0,1,2,3}, A={4,5,6,7} with a_i -> i and j -> a_i iff (j,i) in T_4, and A = tournament!
    # Wait: if A = tournament, then for ANY Q subseteq K, Q is a QK iff Q 1-dominates K in T_4!
    # In T_4, the 1-dominating sets of K are: {0,2} (0->1,3; 2->0 -> covers 0,1,2,3!), {1,2} (1->2,3; 2->0 -> covers all!), {0,1,3} etc.
    # So ({0,2}, {1,3})? Wait: {1,3} misses 0!
    # Wait: in T_4, are there TWO disjoint 1-dominating sets of K?
    # Check: 0 is ONLY dominated by 2! So EVERY 1-dominating set of K must contain 0 or 2!
    # 1 is ONLY dominated by 0! So EVERY 1-dominating set of K must contain 1 or 0!
    # So {0, 2} and {1, 3}: {1,3} does NOT dominate 0!
    # {0, 1} and {2, 3}: {0,1} covers {0,1,2,3} (0->1,3; 1->2,3)! {2,3} covers {2,3,0} (misses 1!!)!
    # {0, 3} and {1, 2}: {0,3} covers {0,3,1,2} (0->1,3; 3->2)! {1,2} covers {1,2,3,0} (1->2,3; 2->0)!!
    # AHA!! ({0,3}, {1,2}) are TWO disjoint 1-dominating sets of T_4!
    # Which 4-vertex digraph H has NO two disjoint 1-dominating sets (and in-deg >= 1)?!
    # Let's check ALL 4-vertex digraphs in 0.01s!!
    # Wait: if a vertex v has in-deg 1 (say u -> v), then every dominating set hits {u, v}.
    # If H is a C_4 (0->1->2->3->0): {0,2} and {1,3} are disjoint dominating sets.
    # If H is a C_3 (0->1->2->0) + 3 with 0->3 and 3->0? No, {0} dominates 1,3 and {1,2} dominates 0,2!
    # If H is a C_3 (0->1->2->0) + 3 with ONLY 0->3 (3 is sink, no out-neighbors!):
    # Wait: 3 is ONLY dominated by {0, 3}; 0 by {2, 0}; 1 by {0, 1}; 2 by {1, 2}.
    # Disjoint pair: {0, 2} covers {0,1,3,2} and {1, 3} covers {1,2,3} (misses 0!).
    # {0, 1} covers {0,1,2,3} and {2, 3} covers {2,0,3} (misses 1!).
    # {0, 3} covers {0,1,3} (misses 2!) and {1, 2} covers {1,2,0} (misses 3!).
    # **BINGO!!** C_3 + leaf (0->1->2->0, 0->3) HAS **ZERO** DISJOINT 1-DOMINATING PAIRS!!
    # THAT'S **S_4^* = C_3 + leaf**!!
    # Let's test K={0,1,2,3}, A={4,5,6,7} with S_4^* (0->1, 1->2, 2->0, 0->3)!!
    H_arcs = [(0,1), (1,2), (2,0), (0,3)]
    # Wait: 3 has out-deg 0 in S_4^*, so to make D SC we just need 3 -> something in A or P,
    # OR wait: in D14, 3 is the root/leaf of S_4^*, and for each i, a_i -> i, and j -> a_i iff (j,i) in H_arcs!
    # Let's check 8v first!
    n = 8
    out = [set() for _ in range(n)]
    for i in range(4): out[4+i].add(i)
    for u, v in H_arcs: out[u].add(4+v)
    # Tournament on A = {4,5,6,7} with NO king 1-reaching all of A: 4->5->6->7->4, 4->6, 5->7
    # Wait: we need A to NOT let a_i 2-reach all of K!
    # In 4->5->6->7->4, 4->6, 5->7: N^+[4]={4,5,6} (misses 7->3), N^+[5]={5,6,7} (misses 4->0), N^+[6]={6,7} (misses 4,5), N^+[7]={7,4} (misses 5,6)!
    for u, v in [(4,5),(5,6),(6,7),(7,4),(4,6),(5,7)]: out[u].add(v)
    # Also 3 -> a_3? No, 3 is non-adj to a_3; to make D SC, add 3 -> ... wait, 3 has out-deg 0 right now!
    qks = all_qks(n, out)
    disj_k = [q for q in qks if (q & 0b1111) == 0]
    sp = count_sp(n, out, qks)
    print(f"8v S4*: SC={is_sc(n, out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}")
    if sp > 0:
        # print an SP pair
        all_m = (1<<n)-1
        np = [q | sum((1<<v) for u in range(n) if (q>>u)&1 for v in out[u]) for q in qks]
        for i in range(len(qks)):
            for j in range(i+1, len(qks)):
                if (qks[i]&qks[j])==0 and (np[i]|np[j])==all_m:
                    print("  SP pair:", [v for v in range(n) if (qks[i]>>v)&1], [v for v in range(n) if (qks[j]>>v)&1])
                    break
            else: continue
            break

    # Test 12v: S4* (0->1->2->0, 0->3) + A={4,5,6,7} (a_i -> i, j -> a_i if (j,i) in S4*)
    # + P={8,9,10,11} (i -> p_i).
    # Wait: in 8v S4*, 0->1->2->0, 0->3:
    #   N^-(a_0) cap K = {2}, N^-(a_1) cap K = {0}, N^-(a_2) cap K = {1}, N^-(a_3) cap K = {0}.
    # Wait: what if K -> A is: j -> a_i for ALL j != i EXCEPT... no, in S4* (0->1->2->0, 3->0,1,2):
    # Let's test BOTH S4* orientations (0->3 vs 3->0,1,2) with P={8,9,10,11} and various A-tournaments / cliques!
    for hname, H_arcs in [
        ("C3+outleaf", [(0,1),(1,2),(2,0),(0,3)]),
        ("C3+inleaf",  [(0,1),(1,2),(2,0),(3,0),(3,1),(3,2)]),
        ("C3+2out",    [(0,1),(1,2),(2,0),(0,3),(1,3)]),
        ("C3+2in",     [(0,1),(1,2),(2,0),(3,0),(3,1)]),
        ("T4_SC",      [(0,1),(1,2),(2,0),(0,3),(1,3),(3,2)]),
    ]:
        # Ensure every a_i has at least one in-neighbor in K!
        # In C3+inleaf, 3 has no in-neighbor in K, so add 3->a_3? No, K must 1-reach a_3!
        # Better: put K -> a_i via H_arcs, and if a_i has no in-neighbor in K, skip or add one.
        # Wait: in C3+outleaf, EVERY vertex 0,1,2,3 has in-deg >= 1 in H_arcs! (2->0, 0->1, 1->2, 0->3)
        for a_mode in ["tour", "clique", "empty"]:
            for p_to_a in ["none", "own", "other", "all"]:
                n = 12
                out = [set() for _ in range(n)]
                for i in range(4):
                    out[4+i].add(i)
                    out[i].add(8+i)
                for u, v in H_arcs:
                    out[u].add(4+v)
                # Check K 1-reaches all of A
                if any(all((4+i) not in out[k] for k in range(4)) for i in range(4)):
                    continue
                if a_mode == "tour":
                    for u, v in [(4,5),(5,6),(6,7),(7,4),(4,6),(5,7)]: out[u].add(v)
                elif a_mode == "clique":
                    for u in range(4, 8):
                        for v in range(4, 8):
                            if u != v: out[u].add(v)
                for i in range(4):
                    for j in range(4):
                        if p_to_a == "own" and i == j: out[8+i].add(4+j)
                        elif p_to_a == "other" and i != j: out[8+i].add(4+j)
                        elif p_to_a == "all": out[8+i].add(4+j)
                qks = all_qks(n, out)
                disj_k = [q for q in qks if (q & 0b1111) == 0]
                sp = count_sp(n, out, qks)
                if sp == 0:
                    std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
                    print(f"0-SP HIT! {hname} a={a_mode} p2a={p_to_a}: SC={is_sc(n, out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}, Std2.1={std}, Up2.1'={up}")

test_subdiv_k4()
