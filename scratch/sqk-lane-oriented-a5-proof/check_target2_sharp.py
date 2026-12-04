import random
from fractions import Fraction

def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))

def all_qks(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    qks = []
    def bt(idx, cur, forb):
        if idx == k:
            out1 = 0
            tmp = cur
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out1 |= (adj[v] & mask)
                tmp ^= lsb
            out2 = cur | out1
            tmp = out1
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out2 |= (adj[v] & mask)
                tmp ^= lsb
            if (out2 & mask) == mask:
                qks.append(cur)
            return
        v = verts[idx]
        bt(idx + 1, cur, forb)
        if not ((forb >> v) & 1) and (adj[v] & cur) == 0:
            bt(idx + 1, cur | (1 << v), forb | (adj[v] & mask))
    bt(0, 0, 0)
    return qks

# Test 1: Can a source-free H with |B|=2 and B subseteq N^+(H \ B) have 0 B-avoiding QKs?
# Try specifically: b0, b1 are sinks with UNIQUE in-neighbors t0, t1 (t0 -> t1),
# plus a small source-free gadget on W = {t0, t1, ...}!
# Try 4, 5, 6, 7, 8 vertices!
# Wait: if b0, b1 are sinks with unique in-neighbors t0, t1 (t0 -> t1):
# A QK Q' of H avoids {b0, b1} iff Q' is a QK of H[W] AND Q' hits N^-[t0] AND Q' hits N^-[t1]!
# Wait: for Q' to be a QK of H[W], Q' ALREADY hits N^--[t0] (distance <= 2 to t0).
# For Q' to hit N^-[t0] (distance <= 1 to t0), we just need t0 not to be at distance 2 from Q'!
# Can a source-free digraph W with an arc t0 -> t1 have EVERY QK of W miss N^-[t0] OR miss N^-[t1]?!
# YES!! Take W = C_4 (0->1->2->3->0) with t0=0, t1=1?
# QKs of C_4: {0,2} (hits N^-[0] and N^-[1]!), {1,3} (hits N^-[0] via 3->0 and N^-[1] via 1!). Both hit!
# What about W = C_3 + ... or W = C_5 (0->1->2->3->4->0)?
# QKs of C_5: {0,2}, {1,3}, {2,4}, {3,0}, {4,1} -> {0,2} hits both (0 in N^-[0], 0->1 in N^-[1])!
# What about W = C_6? Let's test random sparse source-free W of size 3..9!
rng = random.Random(2026)
found = None
for w_size in range(3, 10):
    for _ in range(4000):
        adj = [0] * w_size
        p = rng.uniform(0.15, 0.45)
        for i in range(w_size):
            for j in range(i+1, w_size):
                r = rng.random()
                if r < p: adj[i] |= (1<<j)
                elif r < 2*p: adj[j] |= (1<<i)
        if not is_source_free(w_size, adj): continue
        qks = all_qks(w_size, adj, (1<<w_size)-1)
        # Check if there exists ANY pair (t0, t1) with t0 -> t1 such that NO QK hits both N^-[t0] and N^-[t1]!
        in_closed = [(1<<v) | sum(1<<u for u in range(w_size) if (adj[u]>>v)&1) for v in range(w_size)]
        for t0 in range(w_size):
            for t1 in range(w_size):
                if not ((adj[t0] >> t1) & 1): continue
                if not any((q & in_closed[t0]) and (q & in_closed[t1]) for q in qks):
                    found = (w_size, adj, t0, t1)
                    break
            if found: break
        if found: break
    if found: break

print("Found source-free W with arc t0->t1 where NO QK hits both N^-[t0] and N^-[t1]?", found is not None)
if found:
    w_size, adj, t0, t1 = found
    print(f"  w_size={w_size} (total |H|={w_size+2}), t0={t0}, t1={t1}, adj={adj}")
    # Verify on H = W + {b0, b1} with t0->b0, t1->b1!
    n = w_size + 2
    adjH = adj + [0, 0]
    adjH[t0] |= (1 << w_size)
    adjH[t1] |= (1 << (w_size + 1))
    B = (1 << w_size) | (1 << (w_size + 1))
    qksH = all_qks(n, adjH, (1<<n)-1)
    av = [q for q in qksH if (q & B) == 0]
    print(f"  Verified on H (n={n}, sf={is_source_free(n, adjH)}): total QKs={len(qksH)}, B-avoiding={len(av)}")

# Test 2: Construct an explicit small oriented witness where Lane 58's Theorem 1.2A FAILS for EVERY Lemma-1 IS,
# yet our Theorem 2.1 (Iterated 2-Step Blocker-Avoidance Lift, k=2) SUCCEEDS!
# Construction:
# Q = {q0, q1, q2} (uniform w = 1/3 each), U = {u0, u1, u2} a C_3 (u0->u1->u2->u0), u_i -> q_i.
# Unique Lemma-1 ISs in U are {u0}, {u1}, {u2}.
# For S = {u0}: N++_D[u0] contains {u0, u1, u2, q0, q1} (missing q2).
# Wait: we want TWO blockers B({u0}) = {b1, b2} in H_2, with in-neighbors t1 -> t2 (t1 -> b1, t2 -> b2),
# and NO independent set in H_2 \ B({u0}) 1-dominating {b1, b2}!
# Easy! Make H_2 = {t1, t2, b1, b2} with t1 -> t2, t1 -> b1, t2 -> b2, and b1 -> u0, b2 -> u0!
# To make it symmetric (or make EVERY Lemma-1 IS fail Thm 1.2A):
# Just give Q = {3, 4} (w=(1/2, 1/2)), U = {0, 1} with 0 -> 1, 0 -> 3, 1 -> 4!
# Then UNIQUE Lemma-1 IS in U = {0, 1} is S = {0} (since w'(0)=1/2, w'(1)=1/2, w'(N^+_U[0])=1 > 1/2, w'(N^+_U[1])=1/2)!
# Wait: what about U = V \ Q? Let's make it work for U = V \ Q too!
# If w(3)=1/2, w(4)=1/2, and 0->1, 0->3, 1->4, and we add H_2 = {t1=2, t2=5, b1=6, b2=7} with:
#   b1 -> 0, b2 -> 0 (so B({0}) = {6, 7})
#   t1 -> t2, t1 -> b1, t2 -> b2
#   To make H_2 source-free (and D source-free): add b2 -> t1 (or t2 -> t1? No, orient! Add b1 -> t1? Wait: if b1 -> t1, still no IS in {t1,t2} 1-dominates {b1,b2}!).
#   Wait: if we also add 0 -> t1? NO, t1 must be in H_2 = D - N++_D[0]!
#   For D to be source-free: 3 -> 2 (t1), 4 -> 2 (t1)? NO, then t1 in N++_D[0]!
#   Instead: b1 -> t1 (wait: 6 -> 2, 2 -> 6 would be a digon; instead 7 -> 2 (b2 -> t1)! That's oriented: t1 -> t2 -> b2 -> t1 is a 3-cycle!).
#   Check U = V \ Q = {0, 1, 2, 5, 6, 7}: w'(0)=1/2, w'(1)=1/2, w'(2)=w'(5)=w'(6)=w'(7)=0!
#   Any Lemma-1 IS S subseteq V\Q MUST contain 0 (or contain 1 AND something else? No, w'(N^+_U[1]) = 1/2, not > 1/2! Wait: if S contains 1 AND 6 (nonadjacent to 1), 6 -> 0, so N^+_U[{1, 6}] contains {1, 6, 0}, weight 1 > 1/2!).
#   Aha! If we make Q = {3, 4, 5}, U = {0, 1, 2} a C_3 (0->1->2->0), and attach {t1, t2, b1, b2} to ALL of 0, 1, 2 (b1 -> {0,1,2}, b2 -> {0,1,2}):
#   Then for S = {0}, B({0}) = {b1, b2} AND H_2 = {q2, t1, t2, b1, b2}!
#   Let's check that 10-vertex oriented source-free digraph!
print("\n=== Test 2: Explicit separation of Iterated Lift (Thm 2.1, k=2) from Lane 58 Thm 1.2A (k=1) ===")
# Vertices: 0,1,2 (U = C_3), 3,4,5 (Q = {q0,q1,q2}), 6 (t1), 7 (t2), 8 (b1), 9 (b2)
# Arcs:
#   0->1, 1->2, 2->0
#   0->3, 1->4, 2->5
#   6->7, 6->8, 7->9, 9->6 (oriented 3-cycle 6->7->9->6 plus 6->8!)
#   8->{0,1,2}, 9->{0,1,2} (blockers of ALL of U!)
#   Wait: is 8, 9 independent? Yes!
#   Check U = N^-(Q) = {0, 1, 2}: unique Lemma-1 ISs are {0}, {1}, {2}.
#   What about U = V \ Q = {0, 1, 2, 6, 7, 8, 9}?
#   Since 8->{0,1,2} and 9->{0,1,2}, {8} has N^+_U[8] containing {0,1,2} (weight 1 > 1/2)!
#   To prevent 8 or 9 from being in U, we just use U = N^-(Q) = {0,1,2} — OR even better:
#   make {b1, b2} be IN Q!! Wait: if b1, b2 are in Q, they CAN'T be in U = V \ Q!!
#   YES!! Put b1 = q3, b2 = q4 in Q (with weight 0, or tiny weight epsilon, or equal weight!)!
#   Let's check: Q = {3, 4, 5, 8, 9} (IS!), w(3)=w(4)=w(5)=1/3, w(8)=w(9)=0 (or w=(3/10, 3/10, 3/10, 1/20, 1/20))!
#   Wait: if w(8)=w(9)=0, then 6, 7 have w'=0, AND 8, 9 are in Q (not U = V\Q)!
#   Let's test BOTH!
adj10 = [0]*10
adj10[0] = (1<<1)|(1<<3)
adj10[1] = (1<<2)|(1<<4)
adj10[2] = (1<<0)|(1<<5)
adj10[6] = (1<<7)|(1<<8)
adj10[7] = (1<<9)
adj10[8] = (1<<0)|(1<<1)|(1<<2)
adj10[9] = (1<<0)|(1<<1)|(1<<2)|(1<<6)
# Check oriented & source-free!
for i in range(10):
    for j in range(10):
        assert not (((adj10[i]>>j)&1) and ((adj10[j]>>i)&1))
assert is_source_free(10, adj10)
Q10 = (1<<3)|(1<<4)|(1<<5)|(1<<8)|(1<<9)
# Check Q10 is IS
for q in [3,4,5,8,9]: assert (adj10[q] & Q10) == 0
U10 = ((1<<10)-1) ^ Q10 # = {0, 1, 2, 6, 7}
w10 = {3: Fraction(1,3), 4: Fraction(1,3), 5: Fraction(1,3), 8: Fraction(0), 9: Fraction(0)}
wp = [Fraction(0)] * 10
for q, wq in w10.items():
    ins = [u for u in range(10) if ((U10>>u)&1) and ((adj10[u]>>q)&1)]
    for u in ins: wp[u] += wq / len(ins)
# Check ALL Lemma-1 ISs S subseteq U10 = V \ Q10!
def npp(n, adj, S):
    n1 = 0
    for u in range(n):
        if (S>>u)&1: n1 |= adj[u]
    n2 = S | n1
    for u in range(n):
        if (n1>>u)&1: n2 |= adj[u]
    return n2

l1_S = []
thm12a_ok = 0
thm21_k2_ok = 0
for S in all_indep_sets(10, adj10, U10):
    n1 = S
    for u in range(10):
        if (S>>u)&1: n1 |= (adj10[u] & U10)
    if sum(wp[u] for u in range(10) if (n1>>u)&1) * 2 <= 1: continue
    l1_S.append(S)
    H2 = ((1<<10)-1) ^ npp(10, adj10, S)
    B1 = sum(1<<v for v in range(10) if ((H2>>v)&1) and (adj10[v] & S))
    # Check Thm 1.2A (k=1): B1 == 0 or exists IS T in H2\B1 with B1 subseteq N^+(T)
    ok1 = (B1 == 0)
    if not ok1:
        for T in all_indep_sets(10, adj10, H2 ^ B1):
            outT = 0
            for v in range(10):
                if (T>>v)&1: outT |= adj10[v]
            if (B1 & outT) == B1: ok1 = True; break
    if ok1: thm12a_ok += 1
    # Check Thm 2.1 (k=2): exists IS S1 in H2\B1 with B1 subseteq N++_{H2}(S1) and B2 == 0 (or 1-dom by IS in H3\B2)
    ok2 = ok1
    if not ok2:
        for S1 in all_indep_sets(10, adj10, H2 ^ B1):
            # N++ inside H2
            n1_h = 0
            for v in range(10):
                if (S1>>v)&1: n1_h |= (adj10[v] & H2)
            n2_h = S1 | n1_h
            for v in range(10):
                if (n1_h>>v)&1: n2_h |= (adj10[v] & H2)
            if (B1 & n2_h) != B1: continue
            H3 = H2 ^ n2_h
            B2 = sum(1<<v for v in range(10) if ((H3>>v)&1) and (adj10[v] & S1))
            if B2 == 0:
                ok2 = True; break
    if ok2: thm21_k2_ok += 1

print(f"G10_IterLift (n=10, ori, sf, U=V\\Q): {len(l1_S)} Lemma-1 ISs")
print(f"  Thm 1.2A (k=1) succeeds on: {thm12a_ok}/{len(l1_S)}")
print(f"  Thm 2.1 (k=2) succeeds on:  {thm21_k2_ok}/{len(l1_S)}")
for S in l1_S:
    H2 = ((1<<10)-1) ^ npp(10, adj10, S)
    B1 = sum(1<<v for v in range(10) if ((H2>>v)&1) and (adj10[v] & S))
    print(f"    S={[i for i in range(10) if (S>>i)&1]} -> H2={[i for i in range(10) if (H2>>i)&1]}, B1={[i for i in range(10) if (B1>>i)&1]}")
