from itertools import combinations

# Build P_7
qr7 = {1, 2, 4}
p7 = [0] * 7
for i in range(7):
    for j in range(7):
        if i != j and (j - i) % 7 in qr7:
            p7[i] |= (1 << j)

# All 28 valid 3-subsets of P_7 (complement has no source)
valid_S = []
for comb in combinations(range(7), 3):
    m = sum(1 << x for x in comb)
    comp = 127 ^ m
    has_src = any(((p7[i] | (1 << i)) & comp) == comp for i in range(7) if (comp >> i) & 1)
    if not has_src:
        valid_S.append(m)

print(f"Total valid 3-subsets of P_7: {len(valid_S)}")

# Check: For S_v = {0,1,2} (transitive) and S_v = {1,2,4} (out-nbhd cycle),
# how many ordered 3-cycles (z1 -> z2 -> z3 -> z1) of valid_S kill ALL of G_v = P_7 \ S_v?
for name, Sv in [("transitive {0,1,2}", 0b0000111), ("out-cycle {1,2,4}", 0b0010110)]:
    Gv = 127 ^ Sv
    g_list = [g for g in range(7) if (Gv >> g) & 1]
    # For a single triple (S1, S2, S3) with z1->z2->z3->z1:
    # z1 kills g iff (N^+_{Gv}[g] <= S1) AND (for each b in {z2,z3}: if g->b then z1->b)
    # Wait: for z1, z1->z2 already holds, so only need: if g not in S3 (so g->z3), impossible since z3->z1!
    # Thus z1 kills g iff N^+_{Gv}[g] <= S1 AND g in S3!
    # Similarly z2 kills g iff N^+_{Gv}[g] <= S2 AND g in S1!
    # Similarly z3 kills g iff N^+_{Gv}[g] <= S3 AND g in S2!
    Ng = {}
    for g in g_list:
        Ng[g] = ((1 << g) | p7[g]) & Gv
    cnt = 0
    examples = []
    for S1 in valid_S:
        for S2 in valid_S:
            for S3 in valid_S:
                ok = True
                for g in g_list:
                    k1 = ((Ng[g] & ~S1) == 0) and ((S3 >> g) & 1)
                    k2 = ((Ng[g] & ~S2) == 0) and ((S1 >> g) & 1)
                    k3 = ((Ng[g] & ~S3) == 0) and ((S2 >> g) & 1)
                    if not (k1 or k2 or k3):
                        ok = False
                        break
                if ok:
                    cnt += 1
                    if len(examples) < 3:
                        examples.append((S1, S2, S3))
    print(f"  {name}: {cnt} valid 3-cycles kill all of G_v! Examples: {[tuple(bin(x) for x in e) for e in examples[:2]]}")

# Now test: On B = P_7 (m=7, every v in B has N^-_B(v) a 3-cycle!), can we assign S[0..6] in valid_S
# so that ALL 7 vertices of B fail? (Backtracking search!)
# In P_7, N^-_B(v) = {v+3, v+5, v+6} mod 7 with (v+3) -> (v+5) -> (v+6) -> (v+3)!
print("Backtracking over B = P_7 (m=7) for ANY assignment S[0..6] in valid_S killing all of B...")
# Precompute for each Sv in valid_S the set of valid (S1, S2, S3)
triples_by_Sv = {}
for Sv in valid_S:
    Gv = 127 ^ Sv
    g_list = [g for g in range(7) if (Gv >> g) & 1]
    Ng = {g: ((1 << g) | p7[g]) & Gv for g in g_list}
    ts = []
    for S1 in valid_S:
        for S2 in valid_S:
            for S3 in valid_S:
                ok = True
                for g in g_list:
                    k1 = ((Ng[g] & ~S1) == 0) and ((S3 >> g) & 1)
                    k2 = ((Ng[g] & ~S2) == 0) and ((S1 >> g) & 1)
                    k3 = ((Ng[g] & ~S3) == 0) and ((S2 >> g) & 1)
                    if not (k1 or k2 or k3):
                        ok = False
                        break
                if ok:
                    ts.append((S1, S2, S3))
    triples_by_Sv[Sv] = set(ts)

# Fix S[0] up to Aut(P_7) (only 2 orbits: {0,1,2} and {1,2,4})
sols = []
for S0 in [0b0000111, 0b0010110]:
    # S[3], S[5], S[6] must be in triples_by_Sv[S0]
    for (S3, S5, S6) in triples_by_Sv[S0]:
        # Now check S[1]: N^-_B(1) = (4, 6, 0) -> need (S4, S6, S0) in triples_by_Sv[S1]
        # And S[2]: N^-_B(2) = (5, 0, 1) -> need (S5, S0, S1) in triples_by_Sv[S2]
        # And S[4]: N^-_B(4) = (0, 2, 3) -> need (S0, S2, S3) in triples_by_Sv[S4]
        # And S[3]: N^-_B(3) = (6, 1, 2) -> need (S6, S1, S2) in triples_by_Sv[S3]
        # And S[5]: N^-_B(5) = (1, 3, 4) -> need (S1, S3, S4) in triples_by_Sv[S5]
        # And S[6]: N^-_B(6) = (2, 4, 5) -> need (S2, S4, S5) in triples_by_Sv[S6]
        for (S6_, S1, S2) in triples_by_Sv[S3]:
            if S6_ != S6: continue
            if (S5, S0, S1) not in triples_by_Sv[S2]: continue
            for S4 in valid_S:
                if (S4, S6, S0) not in triples_by_Sv[S1]: continue
                if (S0, S2, S3) not in triples_by_Sv[S4]: continue
                if (S1, S3, S4) not in triples_by_Sv[S5]: continue
                if (S2, S4, S5) not in triples_by_Sv[S6]: continue
                sols.append((S0, S1, S2, S3, S4, S5, S6))
print(f"Total B=P_7 solutions killing all of B: {len(sols)}")
if sols:
    print("  FIRST SOLUTION:", sols[0])
