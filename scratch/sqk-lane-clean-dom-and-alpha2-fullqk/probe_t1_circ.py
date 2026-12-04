import random

def test_graph(n, adj, name, num_orders=8):
    in_adj = [set() for _ in range(n)]
    digons = 0
    trans = 0
    for u in range(n):
        for w in adj[u]:
            in_adj[w].add(u)
            if u in adj[w]: digons += 1
        for w in adj[u]:
            if adj[u] & adj[w]: trans += 1
    digons //= 2
    d_in = [len(in_adj[u]) for u in range(n)]
    d_out = [len(adj[u]) for u in range(n)]
    if min(d_in) == 0 or min(d_out) == 0:
        return None
    e = 1 if n % 2 == 0 else 0
    min_margin = 10**9
    dom_fails = 0
    for v in range(n):
        rem0 = set(range(n)) - (adj[v] | {v})
        for trial in range(num_orders):
            rem = set(rem0)
            Q0, R0 = set(), set()
            while True:
                non_iso = [x for x in rem if not (in_adj[x] & rem) and (adj[x] & rem)]
                if not non_iso: break
                if trial == 0: q = min(non_iso)
                elif trial == 1: q = max(non_iso)
                else: q = random.choice(non_iso)
                Q0.add(q)
                out_q = adj[q] & rem
                R0 |= out_q
                rem -= ({q} | out_q)
            S_iso = {x for x in rem if not (in_adj[x] & rem)}
            I_cov = {s for s in S_iso if (in_adj[s] & R0)}
            S_un = S_iso - I_cov
            margin = len(S_un) - (len(adj[v]) + 2 + e + (len(R0) - len(Q0)) + len(I_cov))
            if margin < min_margin:
                min_margin = margin
            covered = set()
            for s in S_iso:
                covered |= adj[s]
            if adj[v].issubset(covered):
                dom_fails += 1
    print(f"{name}: n={n} D+={max(d_out)} D-={max(d_in)} dig={digons} trans={trans} min_thm21p={min_margin} dom_fails={dom_fails}")
    return min_margin, dom_fails

# Test G_circ(k, m, d, L):
# h(c,j) -> H_{c+1} u L_{c,j}
# l(c,j,r) -> {h(c, (j+a)%m) : a in 1..d}
for m, d in [(5, 2), (6, 2), (7, 2), (7, 3), (8, 3), (9, 3)]:
    for L in [3, 4]:
        k = 3
        stride = m * (1 + L)
        n = k * stride
        adj = [set() for _ in range(n)]
        def hub(c, j): return (c % k) * stride + (j % m)
        def leaf(c, j, r): return (c % k) * stride + m + (j % m) * L + r
        for c in range(k):
            for j in range(m):
                h = hub(c, j)
                for j2 in range(m):
                    adj[h].add(hub(c + 1, j2))
                for r in range(L):
                    lf = leaf(c, j, r)
                    adj[h].add(lf)
                    for a in range(1, d + 1):
                        adj[lf].add(hub(c, j + a))
        test_graph(n, adj, f"G_circ(3,{m},{d},{L})", num_orders=4)

# WAIT A SECOND! Look at WHY G_circ cascaded:
# Because l(c, j+1, r) pointed to j+d+1, which was STILL in H_0!
# What if l(c, j, r) points to {h(c, j2) : j2 != j} EXCEPT one hub — wait:
# What if H_c has TWO cliques of hubs? No:
# What if in G(k, m, L), each leaf l(c, j, r) points to H_c \ {h(c, j)} (so it DOESN'T cascade!),
# EXCEPT we want ONE hub w* in N^+(l) NOT covered by S_iso(l)!
# WAIT: if N^+(l) <= H_c, and l points to w* in H_c, then w* is deleted, so w*'s leaves are in S_l.
# For l NOT to cascade, EVERY leaf in S_l must have N^+(s) <= N^+(l) u {h(c, j)} (or similar)!
# Wait: if N^+(l) = {w1, w2} (d=2), and L(w1) -> {w2, h} and L(w2) -> {w1, h}: that's m=3 (G(k,3,L)), where w1 IS covered by L(w2) and w2 IS covered by L(w1)!
# What if L(w1) -> {h} (d=1!) and L(w2) -> {h} (d=1!)?!
# WAIT A SECOND!! STOP EVERYTHING!!
# CHECK THAT!!
# If L(w1) -> {h} (ONLY h, NOT w2!!) and L(w2) -> {h} (ONLY h, NOT w1!!):
# Then at a leaf l of h (with N^+(l) = {w1, w2}):
#   - S_l = L(w1) u L(w2) (size 2L)!
#   - Peeling 1 leaf q1 in L(w1) deletes R_0 = {h} (size 1)!
#   - After deleting h, ALL remaining leaves of L(w1) u L(w2) are ISOLATED in H_0!
#   - AND NONE OF THEM POINT TO w1 OR w2!! (They ONLY pointed to h!!)
#   - SO N^+(S_un(l)) = {h}, which DOES NOT CONTAIN w1 OR w2!!
#   - WAIT: what about l's siblings L(h) \ {l} (which land in I_cov(l))?!
#     They DO point to {w1, w2}, so they WOULD cover {w1, w2}!!
#   - UNLESS h HAS ONLY L = 1 LEAF (no siblings!), OR h's leaves go to DIFFERENT pairs {w1, w2}!!
#   HOLD EVERYTHING!! TEST A 2-LEVEL HUB-LEAF GRAPH WHERE h HAS L_h = 1 LEAF (SO 0 SIBLINGS!)
#   AND w1, w2 HAVE L_w = 5 LEAVES EACH!!
print("\n--- Testing Asymmetric Leaf-Count / Zero-Sibling Construction ---")
# Layer c:
#   - Type A hubs A_c (size mA): each a in A_c has 1 leaf la (0 siblings!!), and la -> B_c (size mB)!
#   - Type B hubs B_c (size mB): each b in B_c has L leaves Lb, and every leaf in Lb -> A_c (ONLY A_c, NOT B_c!!)!
#   WAIT A SECOND!!
#   Check Clean-Dom at la (leaf of a in A_c):
#     - N^+(la) = B_c!
#     - S_{la} = union_{b in B_c} Lb (size mB * L)!
#     - Every s in Lb points ONLY to A_c!
#     - Wait: peeling 1 leaf from Lb deletes ALL of A_c (mA hubs)!
#     - So |R0| = mA! If mA = 1, |R0| = 1, and a has NO OTHER LEAVES (0 siblings => |I_cov| = 0!!)!
#     - AND S_iso(la) = (union Lb) \ {q1}, whose out-neighbors are ONLY A_c (disjoint from B_c = N^+(la)!!)!
#   NOW CHECK Clean-Dom at lb (leaf of b in B_c):
#     - N^+(lb) = A_c (size mA = 1, just {a}!!)!
#     - S_{lb} = {la} (ONLY 1 vertex!) — too small for Thm 2.1+!
#   AHA! For lb to pass Thm 2.1+, A_c needs >= 2 + d^+(lb) leaves!
#   SO GIVE A_c mA hubs (say mA=3), each with 1 leaf la_j, and lb -> A_c (size 3) => S_{lb} has only 3 leaves.
#   What if each a in A_c has L leaves, with DIFFERENT out-neighborhoods?!
#   Wait: if la_1 -> {b_1, b_2} and la_2 -> {b_3, b_4} (DISJOINT!), then la_2 does NOT cover {b_1, b_2}!!
#   OH!! MY!! GOD!!
#   TEST THAT RIGHT NOW!!
#   In layer c:
#     - m hubs H_c = {0..m-1},
#     - Each hub j has L leaves l(c, j, r) (r = 0..L-1),
#     - Suppose we have m*L "sub-hubs" B_c? No, just m hubs A_c and m*L hubs B_c:
#       Wait: if a in A_c has L leaves la_0..la_{L-1}, and la_r -> B_{c, j, r} (DISJOINT sets of size 2 in B_c!),
#       and every leaf of B_c -> A_c:
#       1. At la_r: N^+(la_r) = B_{c, j, r} (size 2).
#          S_{la_r} = leaves of B_{c, j, r} (size 2 * LB).
#          Peeling 1 leaf deletes A_c (size mA), freeing ALL other leaves of A_c (in I_cov).
#          NONE of the other leaves of A_c point to B_{c, j, r} (because the B_{c, j, r} are PAIRWISE DISJOINT!!)!
#          AND NONE of the leaves of B_c point to B_c (they only point to A_c!!)!
#          SO N^+(la_r) cap N^+(S_iso(la_r)) = EMPTY!!
#       2. Wait: what about |I_cov| at la_r? Deleting A_c frees mA*LA - 1 leaves of A_c — HUGE I_cov!
#       UNLESS each leaf of B_{c, j, r} ONLY points to {a_j} (size 1, NOT all of A_c!!)!
#       Check if each leaf of B_{c, j, r} ONLY points to {a_j}:
#         - Deleting a_j frees ONLY LA - 1 siblings of la_r!
#         - So |I_cov(la_r)| = LA - 1!
#         - Meanwhile |S_un(la_r)| = 2 * LB - 1!
#         - We just need 2*LB - 1 >= 2 + 2 + e + 0 + (LA - 1), i.e., 2*LB >= LA + 4 + e!!
#         - AND what about at a leaf lb of b in B_{c, j, r}?!
#           N^+(lb) = {a_j} (size 1) => S_{lb} = L(a_j) (size LA)!
#           Each leaf la_r' in L(a_j) points to B_{c, j, r'} (which is NOT deleted unless r'=r, so it's NON-ISOLATED!).
#           Wait: if lb points to {a_j} (only 1 vertex), then in H_0(lb), la_r' points to B_{c,j,r'} which cascades!
#   Let's check a quick 2-bipartite-layer test!
print("Done circulant check.")
