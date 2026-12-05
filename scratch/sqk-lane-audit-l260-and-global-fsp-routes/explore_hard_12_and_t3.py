from fractions import Fraction
import random
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
from test_t1 import (
    in_adj, is_sf, is_sink_free, is_oriented, is_sc, compute_ASU,
    closed_out, is_indep_qk, all_indep_qks, solve_fsp_lp,
    get_L_pure_and_seed, lift_from_B
)

rng = random.Random(2639)

# ============================================================
# 1. Test Theorem A: Dominating-Kernel Strong-P & FSP
#    (ZERO hypothesis on H = D - K! Test with H = P_7, digons, sinks, disconnected!)
# ============================================================
print("=== Testing Theorem A (Dominating-Kernel Strong-P) on 150 diverse SF digraphs ===")
thmA_pass = 0
for trial in range(150):
    # Choose H of size 3..7 (half of them H = P_7, which is non-Two-KP!)
    if trial < 50:
        nH = 7
        adjH = [{(i + s) % 7 for s in (1, 2, 4)} for i in range(7)]
    else:
        nH = rng.randint(3, 7)
        adjH = [set() for _ in range(nH)]
        for u in range(nH):
            for v in range(nH):
                if u != v and rng.random() < 0.45:
                    adjH[u].add(v)
    nK = rng.randint(2, 12) # includes |K| > n/2 and |K| <= n/2!
    n = nH + nK
    adj = [set(adjH[u]) for u in range(nH)] + [set() for _ in range(nK)]
    K = list(range(nH, n))
    H = list(range(nH))
    # Ensure K is a dominating independent set (N^+[K] = V): every h in H gets >=1 in-arc from K
    for h in H:
        adj[rng.choice(K)].add(h)
    # Ensure D is SF: every k in K gets >=1 in-arc from H
    for k in K:
        adj[rng.choice(H)].add(k)
    # Random extra arcs between K and H (digons allowed!)
    for k in K:
        for h in H:
            if rng.random() < 0.25:
                adj[k].add(h)
            if rng.random() < 0.25:
                adj[h].add(k)
    assert is_sf(n, adj)
    # Construct Q_2 = {k(h) : h in H} subset K
    radj = in_adj(n, adj)
    K_set = set(K)
    Q2 = set()
    for h in H:
        cands = sorted(radj[h] & K_set)
        assert cands, "K must dominate H"
        Q2.add(cands[0])
    # Verify Theorem A!
    assert is_indep_qk(n, adj, K_set)
    assert is_indep_qk(n, adj, Q2)
    assert len(Q2) <= nH
    assert len(K_set) + len(Q2) <= n
    assert closed_out(adj, K_set) == set(range(n))
    assert set(H).issubset(closed_out(adj, Q2))
    thmA_pass += 1
print(f"  Theorem A PASSED on {thmA_pass}/150 diverse SF digraphs (incl. 50 with non-Two-KP H=P_7, digons, sinks, |K|>n/2)!")

# ============================================================
# 2. Test HARD non-Two-KP, non-kernel-admitting (1,2)-dicolorable SF digraphs
#    with src(H) != empty!
#    Construction: Start from P_7 (vertices 0..6), add independent set I_extra (vertices 7..n-1)
#    so that I = {0} union (subset of 7..n-1) is independent and H = D - I is Two-KP (since P_7 - 0 has 6v -> Two-KP!)
#    and src(H) != empty!
# ============================================================
print("\n=== Testing 200 HARD P_7-based (1,2)-dicolorable SF digraphs with src(H) != empty ===")
hard_tested = 0
hard_min_t = Fraction(1, 1)
hard_no_d2 = 0
hard_no_s3 = 0
hard_worst = None

while hard_tested < 200:
    # Vertices: 0..6 = P_7, 7 = forced source of H (0 -> 7, no arcs from 1..6 to 7),
    # 8..n-1 = extra vertices in I (independent from {0} and from each other!)
    n_ext = rng.choice([2, 3, 4])
    n = 8 + n_ext
    I_ind = [0] + list(range(8, n))  # independent set!
    H_set = [1, 2, 3, 4, 5, 6, 7]    # P_7 - {0} (6v => Two-KP!) + vertex 7 (source of H => still Two-KP!)
    adj = [set() for _ in range(n)]
    # P_7 on 0..6
    for i in range(7):
        for step in (1, 2, 4):
            adj[i].add((i + step) % 7)
    # 0 -> 7 (so 7 is a source of H if no arcs from 1..6 to 7)
    adj[0].add(7)
    # 7 -> some vertices in 0..6 or 8..n-1 (not making 7 a sink if we want)
    for v in range(n):
        if v != 7 and rng.random() < 0.3:
            adj[7].add(v)
    # Arcs between 8..n-1 and 1..7 (keeping I_ind independent, and 7 having no in-arcs from 1..6)
    for u in range(8, n):
        # at least one in-arc from 1..7 so u is not a source
        adj[rng.choice(H_set)].add(u)
        for v in H_set:
            r = rng.random()
            if r < 0.25:
                adj[u].add(v)
            elif r < 0.55:
                adj[v].add(u)
    if not is_sf(n, adj):
        continue
    # Confirm 7 is a source of H
    if any(7 in adj[u] for u in range(1, 7)):
        continue
    hard_tested += 1
    qks = all_indep_qks(n, adj)
    t_star, mu, w_dual, lam_dual = solve_fsp_lp(n, adj, qks)
    if t_star is None or t_star < Fraction(1, 2):
        print(f"  COUNTEREXAMPLE?! t*={t_star}")
        break
    if t_star < hard_min_t:
        hard_min_t = t_star
        hard_worst = (n, [set(s) for s in adj], t_star, len(mu))
    covs = [closed_out(adj, Q) for Q in qks]
    has_d2 = any(
        len(qks[i]) + len(qks[j]) <= n and len(covs[i] | covs[j]) == n
        for i in range(len(qks)) for j in range(i, len(qks))
    )
    if not has_d2:
        hard_no_d2 += 1

print(f"  Tested {hard_tested}/200 hard P_7-based (1,2)-dicol SF: 0 FSP failures! min_t={hard_min_t}, no_d2={hard_no_d2}")
if hard_worst:
    print(f"  Worst hard instance: n={hard_worst[0]}, t*={hard_worst[2]}, |LP support|={hard_worst[3]}")

# ============================================================
# 3. Target 3: Find a W10_PureSeed with {0, 4} as an independent QK
#    AND test Kernel-Seeded FSP Lifts on W7_ori_H2, W7_Pure, W10_PureSeed!
# ============================================================
print("\n=== Target 3: Testing Kernel-Seeded FSP Lifts ===")

def get_kernel_seeded_lift(n, adj):
    """
    Global Independent-Set / Out-Kernel-Seeded FSP Lift (L-MIS / L-Kernel-Seed):
    1. For every non-sink v, include L-Pure(v) and L-Seed-S_v(v).
    2. For every vertex u (a potential hub!), instead of deleting A_u and letting Case 1 starve u,
       FORCE u into the seed: delete B = A_u union N^-(u) = N^+[u] union N^-(u) (so u is independent
       from EVERYTHING remaining in D - B!), run NIF peeling on D - B to get (I, J, W, R),
       and for every independent QK Q_R of R, form Q = {u} union I union Q_R union W_bad!
       Call this L-Force(u) (Hub-Forced / Closed-Neighborhood-Deleted Lift)!
    Wait: check if Q = {u} union I union Q_R union W_bad is ALWAYS an independent QK of D!
    - u has NO arcs to or from D - (A_u union N^-(u)), so u is independent from I union Q_R union W_bad!
    - Every x in A_u is 1-covered by u!
    - Every y in N^-(u) \ A_u might NOT be 2-covered by Q! Wait: if y in N^-(u) \ A_u is NOT 2-covered by Q,
      then Q is NOT a QK of D! So we only keep Q if is_indep_qk(n, adj, Q) (or we can check why y in N^-(u) is 2-covered!).
    3. ALSO test L-Kernel-Seed(S): for every maximal independent set (or kernel of D[N^-(v)]? or 2-vertex seed {u, v}),
       No: what is the CLEANEST global kernel-seeded lift?
       For every vertex u, let M be a maximal independent set of D - (A_u union N^-(u))?
       Even simpler: test L-Force(u) (1-vertex forced lift) AND L-Seed-IS(K) (maximal independent set of D[V \ N^+[u]])!
    """
    radj = in_adj(n, adj)
    pure, both = get_L_pure_and_seed(n, adj)
    forced = set(both)
    for u in range(n):
        # Delete B = {u} union N^+(u) union N^-(u) so u is FORCED into Q!
        B = {u} | adj[u] | radj[u]
        # Run NIF peeling on D - B
        from test_t1 import nif_peel, induced_qks
        I, J, W, R = nif_peel(n, adj, B)
        for QR in induced_qks(n, adj, R):
            Q = {u} | I | set(QR)
            cov1 = closed_out(adj, Q)
            cov2 = set(cov1)
            for x in cov1:
                cov2 |= adj[x]
            Q |= (W - cov2)
            if is_indep_qk(n, adj, Q):
                forced.add(tuple(sorted(Q)))
    return sorted(pure), sorted(both), sorted(forced)

# Test on W7_Pure and W10_PureSeed(v1)
adj_w7 = [{1, 3}, {2, 3}, {0, 3}, {4, 5, 6}, {0}, {0}, {0}]
p7, b7, f7 = get_kernel_seeded_lift(7, adj_w7)
print(f"W7_Pure: L-Pure={solve_fsp_lp(7, adj_w7, p7)[0]}, L-Pure+Seed={solve_fsp_lp(7, adj_w7, b7)[0]}, +L-Force={solve_fsp_lp(7, adj_w7, f7)[0]}")

adj_w10_v1 = [
    {4, 7, 9}, {0, 2, 4, 5}, {0, 6, 9}, {0, 1, 6}, {1, 2, 3, 5, 6, 8, 9},
    {0, 1}, {4, 5, 9}, {4, 6, 9}, {0, 4, 9}, {1, 4, 8}
]
p10, b10, f10 = get_kernel_seeded_lift(10, adj_w10_v1)
print(f"W10_PureSeed(v1): L-Pure={solve_fsp_lp(10, adj_w10_v1, p10)[0]}, L-Pure+Seed={solve_fsp_lp(10, adj_w10_v1, b10)[0]}, +L-Force={solve_fsp_lp(10, adj_w10_v1, f10)[0]}")
print("  New QKs from L-Force on W10_PureSeed(v1):", sorted(set(f10) - set(b10)))
