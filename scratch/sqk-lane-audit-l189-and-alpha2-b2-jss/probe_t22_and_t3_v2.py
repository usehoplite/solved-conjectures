import random
from fractions import Fraction

def in_masks(n, adj):
    inm = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            inm[v] |= (1 << u)
            m ^= lsb
    return inm

# 1. Stress-test b_cnt = 3, 4 with adversarial K_P (e.g., each b_i has ONLY 1 in-neighbor in K_P, and b_i -> all other K_P!)
from probe_t22_deep import solve_bp_lp

random.seed(2026)
for b_cnt in [3, 4]:
    fails = 0
    min_t = 1.0
    best = None
    for trial in range(5000):
        k_cnt = random.randint(b_cnt, b_cnt + 4)
        nP = b_cnt + k_cnt
        adjP = [0] * nP
        # Make B_P a C_3 (for 3) or C_3 + vertex (for 4)
        if b_cnt == 3:
            adjP[0] |= 1 << 1
            adjP[1] |= 1 << 2
            adjP[2] |= 1 << 0
        else:
            for a in range(4):
                for b in range(a + 1, 4):
                    if random.random() < 0.5: adjP[a] |= 1 << b
                    else: adjP[b] |= 1 << a
        # Adversarial: give each b_i in 0..b_cnt-1 ONLY ONE in-neighbor (b_cnt + i) in K_P!
        # Wait: every other k in K_P has b_i -> k!
        for b in range(b_cnt):
            for k in range(b_cnt, nP):
                if k == b_cnt + b:
                    adjP[k] |= 1 << b
                else:
                    if random.random() < 0.85:
                        adjP[b] |= 1 << k
                    else:
                        adjP[k] |= 1 << b
        # K_P tournament or alpha<=2
        for a in range(b_cnt, nP):
            for b in range(a + 1, nP):
                r = random.random()
                if r < 0.45: adjP[a] |= 1 << b
                elif r < 0.90: adjP[b] |= 1 << a
        t, dual = solve_bp_lp(nP, b_cnt, adjP)
        if t < min_t:
            min_t = t
            best = (nP, adjP, t, dual)
        if t < 0.5 - 1e-7:
            fails += 1
    print(f"[ADVERSARIAL b_cnt={b_cnt}] 5000 trials: fails={fails}, min_t={min_t:.6f}")
    if best and best[2] < 0.5 - 1e-7:
        print(f"  WITNESS: nP={best[0]}, t={best[2]:.6f}, dual={[round(x,4) for x in best[3]]}")

# 2. Target 3: Test candidate reductions on C_4, C_5(1,2), and n=6,7 Delta^-<=3 SC escapers!
# Candidate R1 (Augmented C-Swap / Theorem C-Swap+):
#   Suppose R(u) <= N^+_{Hu}(S0), R(u) cap S1 != empty, and we want Branch 2 = S1 U W U Q2 (where W <= N^+(u)!)
#   Wait: when can we add a subset W <= N^+(u) (e.g. W = {w} or an indep set W <= N^+(u)) to Branch 2?!
#   Check ALL conditions for Branch 1 = {u} U S0 U Q1, Branch 2 = W U S1 U Q2:
#   - W <= N^+(u) is an independent set in D!
#   - No arcs between W and S1 (neither W->S1 nor S1->W)
#   - No arcs between W and H2' where H2' = H2 - N[W]? Wait: if W has arcs to/from H2, we just need H2 to stay intact,
#     OR require W has NO arcs to/from V(H2) (or N^-(W) cap V(H2) = empty and replace H2 by H'_u - N^+[S1 U W])!
#   WAIT A SECOND!!
#   Look at C_4 (0->1->2->3->0): u=0, N^+(0)={1}, Hu={2->3}, S0={2}, S1={3}, H2=empty!
#   Here W = {1} <= N^+(0):
#   - W={1} is independent,
#   - No arcs between W={1} and S1={3} (neither 1->3 nor 3->1),
#   - H2 = empty (so vacuously no arcs between W and H2!),
#   - S0={2} <= reach_2(W U S1) (in fact 1->2!),
#   - Marginals on w in W: in Branch 1, w in N^+(u) so w not in Q1 and w in N^+[Q1]; in Branch 2, w in W <= Q2 so w in Q2 and w in N^+[Q2]!
#     Thus Pr[w in Q] = 1/2 <= 1/2 AND Pr[w in N^+[Q]] = 1 >= 1/2!!
#   - Marginals on u: Branch 1 has u in Q1; Branch 2 has u not in Q2 and r in R(u) cap S1 -> u (since W <= N^+(u) and u not in W, wait: could u -> w violate independence? u is NOT in Branch 2!).
#     So Pr[u in Q] = 1/2 <= 1/2 and Pr[u in N^+[Q]] = 1 >= 1/2!!
#   - Marginals on N^+(u) \ W: Branch 1 has u -> v so Pr[v in N^+[Q]] >= 1/2, Pr[v in Q] = 0!
#   - WAIT A SECOND!! WHAT ABOUT H2 when W != empty?!
#     Even better: define H_2(W) := H'_u - N^+_{H'_u}[S1] - N^+_D(W) - N^-_D(W)?
#     No, if we delete N^-_D(W) from H_2, we might lose coverage on N^-_D(W)!
#     SO require: W has NO in-neighbors in V(H_2) (i.e. N^-_D(W) cap V(H_2) = empty!), AND NO arcs between W and S1!
#     Wait: if N^-_D(W) cap V(H_2) = empty, we can STILL delete N^+_D(W) cap V(H_2) from H_2 (just like S1!), because every v in N^+_D(W) cap V(H_2) is ALREADY 1-reached by W in Branch 2 (so Pr[v in N^+[Q]] >= 1/2 in Branch 2, AND in Branch 1 it's covered by H_1 with prob >= 1/2!!)!
#     Let H_2' := H_2 - N^+_D(W) = H'_u - (S1 U N^+_{H'_u}(S1) U N^+_D(W))!
#     Check independence of W U S1 U Q_2' (where Q_2' ~ Full-Coverage S(H_2')-Relaxed JSS on H_2'):
#     - W indep, S1 indep, Q_2' indep.
#     - No arcs between W and S1.
#     - No arcs S1 -> V(H_2') (since V(H_2') <= V(H_2)), no arcs V(H_2') -> S1 (since S1 = S(H'_u)).
#     - No arcs W -> V(H_2') (by def of H_2' = H_2 - N^+_D(W)!).
#     - No arcs V(H_2') -> W (by hypothesis N^-_D(W) cap V(H_2') = empty!!).
#     - Check 2-reachability of W U S1 U Q_2':
#       - For any s in S(H_2'): s is a source of H_2' = H'_u - (N^+_{H'_u}[S1] U N^+_D(W)).
#         Since s is NOT in S0 and NOT in S1, s has an in-neighbor in H'_u, which MUST lie in N^+_{H'_u}(S1) U (N^+_D(W) cap V(H'_u))!
#         In BOTH cases, S1 U W 2-reaches s!!
#       - So W U S1 U Q_2' 2-reaches ALL of V(H'_u)!!
#       - And r in R(u) cap S1 1-reaches u and 2-reaches N^+(u)!
#       - And S0 <= reach_2(W U S1) covers S0!
#     - Check marginals for v in N^+_D(W) cap V(H_2):
#       - Branch 1: v is in V(H_u) \ S0, so covered with prob >= 1/2 and in Q with prob <= 1/2!
#       - Branch 2: v is in N^+_D(W), so v not in Q and v in N^+[Q] (prob 1)!
#       - Total: Pr[v in Q] <= 1/4 <= 1/2, Pr[v in N^+[Q]] >= 3/4 >= 1/2!!
#   HOLD EVERYTHING!! THAT'S **THEOREM C-SWAP-W (OUT-NEIGHBOR-AUGMENTED C-SWAP)** — IT KILLS C_4 IN ONE SHOT!!

# Candidate R2 (What kills C_5(1,2)?!):
#   Wait: in C_5(1,2), ALL 5 vertices are KINGS (K(D) = V)!
#   Wait: in ANY source-free digraph D, when does a **King** or **All-Kings** or **Direct-2-QK-Pair** kill it?
#   Specifically, **Semidominated / King-Bearing / Disjoint-QK-Cover**:
#   - Even simpler: if D has a **king** k? No, a single king k doesn't give JSS by itself.
#   - If D has a **vertex u whose H_u is empty** (i.e. u out-dominates V, not possible in Delta^-<=3 for n>=5).
#   - Wait: in C_5(1,2), why does JSS hold? Because the uniform distribution over the 5 kings {0},{1},{2},{3},{4} has Pr[v in Q]=1/5 <= 1/2 and Pr[v in N^+[Q]]=3/5 >= 1/2!
#   - More generally: **Theorem K-Avg (Direct King-Uniform / All-Kings-Degree Check)**? No, that's a base case, not a reduction!
#   - What about a **2-Step Source-Peeling** or **C-Swap-W** on n=6,7 Delta^-<=3 SC escapers? Let's test C-Swap-W AND see what escapes!

from probe_t22_and_t3 import is_sc, has_gid, has_gnid, peel_sets, reach2_mask, has_thm_c, has_thm_c_swap, has_u_star_star_peel_not_indep

def has_thm_c_swap_w(n, adj):
    inm = in_masks(n, adj)
    und = [adj[v] | inm[v] for v in range(n)]
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if Ru == 0 or (Ru & ~N_S0) != 0 or (Ru & S1) == 0:
            continue
        # H2 = Hp \ (S1 U N_S1)
        H2 = Hp & ~(S1 | N_S1)
        # Candidate vertices w in N^+(u) non-adjacent to S1:
        cand = []
        m = adj[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            if (und[w] & S1) == 0:
                cand.append(w)
            m ^= lsb
        # Try subsets W of cand (size 0, 1, 2, or greedy maximal indep set in cand)
        # First check size 0 (standard C-Swap)
        if (S0 & ~reach2_mask(n, adj, S1)) == 0:
            return True
        # Check size 1 and 2 subsets W of cand
        for i in range(len(cand)):
            w1 = cand[i]
            W = 1 << w1
            H2p = H2 & ~adj[w1]
            if (inm[w1] & H2p) == 0:
                if (S0 & ~reach2_mask(n, adj, S1 | W)) == 0:
                    return True
            for j in range(i + 1, len(cand)):
                w2 = cand[j]
                if (und[w1] >> w2) & 1:
                    continue
                W2 = W | (1 << w2)
                H2p2 = H2 & ~(adj[w1] | adj[w2])
                if ((inm[w1] | inm[w2]) & H2p2) == 0:
                    if (S0 & ~reach2_mask(n, adj, S1 | W2)) == 0:
                        return True
    return False

# Also test **Theorem C-W (Out-Neighbor-Augmented Theorem C)**!
# Wait: in Theorem C, Branch 1 = S0 U Q1, Branch 2 = {u} U S1 U Q2.
# What if Branch 1 ALSO includes W <= N^+(u)?!
# Check: if Branch 1 = W U S0 U Q1, Branch 2 = {u} U S1 U Q2:
# - u is in Branch 2, covered by R(u) cap (S0 U W)? Wait: W <= N^+(u), so w in W has u -> w, and if w <-> u (digon) then w -> u!
# - More importantly, if R(u) cap S0 != empty, u is already covered in Branch 1!
#   Wait: why would W help in Theorem C? In Theorem C, Branch 1 = S0 U Q1 doesn't need W to cover S0!
#   What if R(u) cap S0 == empty, and R(u) <= N_S1, and w in W <= N^+(u) has w <-> u (a digon!)?!
#   YES!! If u has a digon w <-> u, W={w} covers u in Branch 1! (That's when R(u) cap S0 == empty!)
def has_thm_c_digon_w(n, adj):
    inm = in_masks(n, adj)
    und = [adj[v] | inm[v] for v in range(n)]
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        # Branch 2 = {u} U S1 U Q2 needs Ru <= S0 U N_S1 (so Ru disjoint from S1 U H2)
        if (Ru & ~(S0 | N_S1)) != 0:
            continue
        # Branch 1 = W U S0 U Q1' needs:
        # - some x in S0 U W with x -> u (so either Ru & S0 != 0, or w in W has w <-> u!)
        # - W <= N^+(u) indep, no arcs between W and S0, N^-(W) cap (H1 \ N^+(W)) = empty!
        if (Ru & S0) != 0:
            return True # already Thm C
        H1 = Hu & ~(S0 | N_S0)
        digons = adj[u] & inm[u]
        m = digons
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            if (und[w] & S0) == 0:
                H1p = H1 & ~adj[w]
                if (inm[w] & H1p) == 0:
                    return True
            m ^= lsb
    return False

# Check C_4 and C_5(1,2):
c4 = [1<<1, 1<<2, 1<<3, 1<<0]
c5_12 = [(1<<((i+1)%5))|(1<<((i+2)%5)) for i in range(5)]
print(f"\n[CHECK C_4] Thm C={has_thm_c(4, c4)}, C-Swap={has_thm_c_swap(4, c4)}, C-Swap-W={has_thm_c_swap_w(4, c4)}")
print(f"[CHECK C_5(1,2)] Thm C={has_thm_c(5, c5_12)}, C-Swap={has_thm_c_swap(5, c5_12)}, C-Swap-W={has_thm_c_swap_w(5, c5_12)}")

# Benchmark on n=6, 7 Delta^- <= 3 SC escapers!
random.seed(99)
for n in [6, 7]:
    sc_cnt = 0
    esc_base = 0
    rescued_cswap = 0
    rescued_cswap_w = 0
    rescued_cdig = 0
    still_esc = 0
    still_examples = []
    for trial in range(40000):
        adj = [0] * n
        for v in range(n):
            d = random.randint(1, min(3, n - 1))
            ins = random.sample([x for x in range(n) if x != v], d)
            for x in ins:
                adj[x] |= (1 << v)
        if not is_sc(n, adj):
            continue
        sc_cnt += 1
        if has_gid(n, adj) or has_gnid(n, adj) or has_thm_c(n, adj) or has_u_star_star_peel_not_indep(n, adj):
            continue
        esc_base += 1
        cs = has_thm_c_swap(n, adj)
        csw = has_thm_c_swap_w(n, adj)
        cd = has_thm_c_digon_w(n, adj)
        if cs: rescued_cswap += 1
        if csw: rescued_cswap_w += 1
        if cd: rescued_cdig += 1
        if not (csw or cd):
            still_esc += 1
            if len(still_examples) < 3:
                still_examples.append(adj)
    print(f"\n[T3 BENCHMARK n={n} Delta^-<=3 SC] sc={sc_cnt}, base_esc(GID+GNID+C+U**)={esc_base}:")
    print(f"  Rescued by C-Swap:   {rescued_cswap}/{esc_base} ({100.0*rescued_cswap/max(1,esc_base):.1f}%)")
    print(f"  Rescued by C-Swap-W: {rescued_cswap_w}/{esc_base} ({100.0*rescued_cswap_w/max(1,esc_base):.1f}%)")
    print(f"  Rescued by C-DigonW: {rescued_cdig}/{esc_base} ({100.0*rescued_cdig/max(1,esc_base):.1f}%)")
    print(f"  Remaining escapers:  {still_esc}/{esc_base} ({100.0*still_esc/max(1,esc_base):.1f}% of base, {100.0*still_esc/max(1,sc_cnt):.2f}% of all SC)")
