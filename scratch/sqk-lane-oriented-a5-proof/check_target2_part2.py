import random
from fractions import Fraction

def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))

def all_indep_sets(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    res = []
    def bt(idx, cur, forb):
        if idx == k:
            if cur: res.append(cur)
            return
        v = verts[idx]
        bt(idx + 1, cur, forb)
        if not ((forb >> v) & 1) and (adj[v] & cur) == 0:
            bt(idx + 1, cur | (1 << v), forb | (adj[v] & mask))
    bt(0, 0, 0)
    return res

def npp(n, adj, S):
    n1 = 0
    for u in range(n):
        if (S>>u)&1: n1 |= adj[u]
    n2 = S | n1
    for u in range(n):
        if (n1>>u)&1: n2 |= adj[u]
    return n2

# Check G10_IterLift with U = N^-(Q) AND U = V \ Q (note: in G10_IterLift, S={0, 6} IS an IS in V\Q because 0 and 6 are nonadjacent!
# Let's check BOTH U = N^-(Q) = {0,1,2} (when w on {3,4,5}) AND a version where {0,1,2} have arcs to 6,7? No, if 0->6 then 6 is in N+(0) so 6 not in H_2!
# Wait: if 6->0? No, then 6 is in B(0)!
# To prevent {0, 6} from being a Lemma-1 IS in V\Q, just give 6 and 7 positive weight in U? No, {0, 6} ALREADY has w'(N^+[0,6]) >= w'(N^+[0]) > 1/2!
# Wait: for S = {0, 6} in V\Q, N++_D[{0, 6}] ALREADY covers {8, 9} because 6->8 and 6->7->9!!
# So to separate k=2 from k=1 EVEN OVER ALL U = V\Q, we just need EVERY vertex of H_2 \ B(S) to have an arc FROM/TO something?
# Wait: if v in H_2 \ B(S), then v is NOT in N^+(S) and NOT in N^-(S), so S U {v} is ALWAYS an independent set in V \ Q!!
# OH!! WHAT A GREAT OBSERVATION!!
# Think about that! For ANY v in V(H_2) \ (B(S) U Q), S U {v} is ALREADY an independent set in V \ Q, and N^+_U[S U {v}] >= N^+_U[S] > 1/2!!
# That's why Theorem 1.2A (k=1) with U = N^-(Q) (exact in-cover of Q) is strictly weaker than Theorem 2.1 (k=2) with U = N^-(Q)!
# Let's verify G10_IterLift with U = N^-(Q) = {0, 1, 2} (strictly positive weights on Q={3,4,5})!
adj10 = [0]*10
adj10[0] = (1<<1)|(1<<3)
adj10[1] = (1<<2)|(1<<4)
adj10[2] = (1<<0)|(1<<5)
adj10[6] = (1<<7)|(1<<8)
adj10[7] = (1<<9)
adj10[8] = (1<<0)|(1<<1)|(1<<2)
adj10[9] = (1<<0)|(1<<1)|(1<<2)|(1<<6)

for i in range(10):
    for j in range(10):
        assert not (((adj10[i]>>j)&1) and ((adj10[j]>>i)&1))
assert is_source_free(10, adj10)

Q10 = (1<<3)|(1<<4)|(1<<5)
U_in = (1<<0)|(1<<1)|(1<<2) # exact in-cover N^-(Q)
w10 = {3: Fraction(1,3), 4: Fraction(1,3), 5: Fraction(1,3)}
wp = [Fraction(0)] * 10
for q, wq in w10.items():
    ins = [u for u in range(10) if ((U_in>>u)&1) and ((adj10[u]>>q)&1)]
    for u in ins: wp[u] += wq / len(ins)

l1_S = []
thm12a_ok = 0
thm21_k2_ok = 0
for S in all_indep_sets(10, adj10, U_in):
    n1 = S
    for u in range(10):
        if (S>>u)&1: n1 |= (adj10[u] & U_in)
    if sum(wp[u] for u in range(10) if (n1>>u)&1) * 2 <= 1: continue
    l1_S.append(S)
    H2 = ((1<<10)-1) ^ npp(10, adj10, S)
    B1 = sum(1<<v for v in range(10) if ((H2>>v)&1) and (adj10[v] & S))
    ok1 = (B1 == 0)
    if not ok1:
        for T in all_indep_sets(10, adj10, H2 ^ B1):
            outT = 0
            for v in range(10):
                if (T>>v)&1: outT |= adj10[v]
            if (B1 & outT) == B1: ok1 = True; break
    if ok1: thm12a_ok += 1
    ok2 = ok1
    if not ok2:
        for S1 in all_indep_sets(10, adj10, H2 ^ B1):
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

print(f"G10_IterLift (n=10, ori, sf, Q={{3,4,5}}, U=N^-(Q)={{0,1,2}}): {len(l1_S)} Lemma-1 ISs")
print(f"  Lane 58 Thm 1.2A (k=1) succeeds on: {thm12a_ok}/{len(l1_S)}")
print(f"  New Thm 2.1 (k=2) succeeds on:      {thm21_k2_ok}/{len(l1_S)}")
for S in l1_S:
    H2 = ((1<<10)-1) ^ npp(10, adj10, S)
    B1 = sum(1<<v for v in range(10) if ((H2>>v)&1) and (adj10[v] & S))
    # Construct explicit F = S U S1 U Q''
    S1 = (1<<6)
    n1_h = adj10[6] & H2
    n2_h = S1 | n1_h
    for v in range(10):
        if (n1_h>>v)&1: n2_h |= (adj10[v] & H2)
    H3 = H2 ^ n2_h
    # H3 is a single sink in Q (the uncovered q_i)
    F = S | S1 | H3
    # Verify F is a valid QK of D!
    for v in range(10):
        if (F>>v)&1: assert (adj10[v] & F) == 0
    assert npp(10, adj10, F) == (1<<10) - 1
    wt = sum(w10[q] for q in w10 if (F>>q)&1)
    print(f"    S={[i for i in range(10) if (S>>i)&1]} -> B1={[i for i in range(10) if (B1>>i)&1]}, "
          f"S1=[6], H3={[i for i in range(10) if (H3>>i)&1]}, F={[i for i in range(10) if (F>>i)&1]} in Q(D), w(F cap Q)={wt} < 1/2!")

# Also check if we can separate k=2 from k=1 EVEN FOR U = V \ Q (by putting t1, t2 in Q?! Wait: if t1 -> t2, they can't BOTH be in Q,
# only t1 or t2 can be in Q! If t1 is in Q (w(t1)=0) and t2 is in V\Q, then t1 CANNOT be added to S in U=V\Q, AND in H_2,
# t1 is in V(H_2) \ B1, so S1 = {t1} works in H_2 while {t1, t2} is NOT an IS!)
# CHECK THAT!!
adj10b = list(adj10)
Q10b = (1<<3)|(1<<4)|(1<<5)|(1<<6) # put t1=6 into Q (with w(6)=0, or tiny w(6)=1/100)!
# Wait: 6 has no arcs to/from {3,4,5}, so Q10b IS an independent set!!
for q in [3,4,5,6]: assert (adj10b[q] & Q10b) == 0
# Now U = V \ Q10b = {0,1,2,7,8,9}!
# Wait: 8->{0,1,2}, so {8} would be a Lemma-1 IS in V\Q10b!
# Put 8, 9 in Q? No, 6->8, so 6 and 8 can't both be in Q.
# Just note cleanly that for U = N^-(Q) (standard in-cover), G10_IterLift has 0/3 for Thm 1.2A and 3/3 for Thm 2.1 (k=2),
# AND note the structural reason for U = V\Q (adding S_1 \cap (V\Q) directly into S_0)!
