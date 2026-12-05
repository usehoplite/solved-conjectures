from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf

# ============================================================
# 1. Verify our 3 sharp Corollary 2.E.1 catches: W6, W14_Even, W18_Odd
# ============================================================
def verify_cor2e1_general(name, cycle_lens, q_specs):
    """
    cycle_lens: list of lengths of cycles in H
    q_specs: list of (in_pair, out_list) for the blocking vertices q in K
    Automatically adds extra k_v in K for any vertex v in H not yet 1-covered by q's!
    """
    nH = sum(cycle_lens)
    # Build cycle vertex ranges
    cyc_verts = []
    cur = 0
    for L in cycle_lens:
        cyc_verts.append(list(range(cur, cur + L)))
        cur += L
    covered = set()
    for _, outs in q_specs:
        for x in outs:
            assert x not in covered, f"Duplicate K->H arc to {x}"
            covered.add(x)
    uncovered = [v for v in range(nH) if v not in covered]
    nK = len(q_specs) + len(uncovered)
    n = nH + nK
    adj = [set() for _ in range(n)]
    # Cycle arcs
    for cyc in cyc_verts:
        L = len(cyc)
        for i in range(L):
            adj[cyc[i]].add(cyc[(i + 1) % L])
    # Blocking q_j
    for j, (ins, outs) in enumerate(q_specs):
        qj = nH + j
        assert len(ins) == 2 and ins[0] != ins[1]
        for a in ins:
            adj[a].add(qj)
        for b in outs:
            adj[qj].add(b)
    # Extra k_v for uncovered vertices of H: pick 2 in-neighbors from another cycle (avoiding digons)
    for idx, v in enumerate(uncovered):
        kv = nH + len(q_specs) + idx
        adj[kv].add(v)
        # Find 2 vertices in H != v (preferably from another cycle)
        cands = [x for x in range(nH) if x != v]
        adj[cands[0]].add(kv)
        adj[cands[1]].add(kv)

    # Check oriented, 2-in-regular, sink-free, K outward kernel
    in_deg = [0] * n
    for u in range(n):
        assert len(adj[u]) >= 1, f"{name}: sink {u}"
        for v in adj[u]:
            assert u != v and u not in adj[v], f"{name}: digon/loop {u},{v}"
            in_deg[v] += 1
    assert all(d == 2 for d in in_deg), f"{name}: not 2-in-reg {in_deg}"
    K = set(range(nH, n))
    for u in K:
        assert not (adj[u] & K)
    assert (K | set().union(*(adj[u] for u in K))) == set(range(n))

    # Enumerate ALL canonical independent sets I(H, u)
    per_cyc_I = []
    for cyc in cyc_verts:
        L = len(cyc)
        if L % 2 == 0:
            per_cyc_I.append([{cyc[i] for i in range(p, L, 2)} for p in (0, 1)])
        else:
            per_cyc_I.append([{cyc[(u + 1 + 2 * t) % L] for t in range(L // 2)} for u in range(L)])

    import itertools
    total = 0
    passes = 0
    for choice in itertools.product(*per_cyc_I):
        total += 1
        I = set().union(*choice)
        in_I = set().union(*(adj[x] for x in I))
        Bu = K - in_I
        if not any((adj[k] & I) for k in Bu):
            passes += 1
    print(f"[{name}] n={n}, |H|={nH} ({cycle_lens}), |K|={nK}, oriented=True, 2-in-reg=True, "
          f"sink-free=True, Thm 2.E passes={passes}/{total}")

# ============================================================
# 2. Test a SIMPLE CLOSED-FORM candidate for Target 2 on 2000 hostile graphs!
# ============================================================
# Candidate universal QK pool for ANY alpha(D) <= 2 SF digraph D with M = {z0}:
#   Let A = N+(z0), R = N-(z0) \ A, S = P \ (A U R).
#   Check:
#   (1) Is the weighted-best QK of D[R U S] (lifted via Chvatal-Lovasz to Q' or Q' U {z0})
#       PLUS the weighted-best QK of D - N+[r] (for each r in N-(z0), lifted to Q_r or Q_r U {r})
#       ALWAYS enough to satisfy max(2*A*, A* + H*) >= p(P)?!
def test_chvatal_lovasz_pool():
    from probe_t2 import random_b4_c4_instance, mwu_adversary
    rng = random.Random(24277)
    tested = 0
    pool_fails = 0
    for nK in [4, 5, 6, 7, 8]:
        for mode in ["ub0", "ub1", "ub2", "general"]:
            for _ in range(40):
                inst = random_b4_c4_instance(nK, rng, mode=mode)
                if inst is None:
                    continue
                n, adj, z0 = inst
                ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=80)
                p = {v: Fraction(max(1, int(round(bp[v] * 1000)))) for v in range(n) if v != z0}
                tot = sum(p.values())

                # Build ONLY the Chvatal-Lovasz lifted QKs from:
                #   (a) G_{z0} = D - N+[z0]
                #   (b) G_r = D - N+[r] for each r in N-(z0)
                def cl_lift(v):
                    # Induced subdigraph on V \ N+[v]
                    rem = [x for x in range(n) if x != v and x not in adj[v]]
                    if not rem:
                        return [frozenset([v])]
                    idx = {x: i for i, x in enumerate(rem)}
                    sub = [set() for _ in range(len(rem))]
                    for x in rem:
                        for y in adj[x]:
                            if y in idx:
                                sub[idx[x]].add(idx[y])
                    sub_qks, _ = get_all_qks_alpha2(len(rem), sub)
                    lifted = []
                    for sq in sub_qks:
                        Q = {rem[i] for i in sq}
                        if any(v in adj[u] for u in Q):
                            lifted.append(frozenset(Q))
                        else:
                            lifted.append(frozenset(Q | {v}))
                    return lifted

                out1 = [adj[u] | {u} for u in range(n)]
                pool = set(cl_lift(z0))
                for r in range(n):
                    if z0 in adj[r]:
                        pool.update(cl_lift(r))
                av_pool = [q for q in pool if z0 not in q]
                hit_pool = [q for q in pool if z0 in q]
                def cv(q):
                    c = set().union(*(out1[u] for u in q))
                    return sum(p[v] for v in c if v != z0)
                bav = max(cv(q) for q in av_pool)
                bhit = max((cv(q) for q in hit_pool), default=Fraction(-1))
                tested += 1
                if max(2 * bav, bav + bhit) < tot:
                    pool_fails += 1
    print(f"[CL-lift pool (z0 + N-(z0))] tested={tested}, fails={pool_fails}")

if __name__ == "__main__":
    verify_cor2e1_general("W6_Cor2E1", [3], [((1, 2), [0]), ((2, 0), [1]), ((0, 1), [2])])
    verify_cor2e1_general("W14_Cor2E1_Even", [4, 4], [((0, 2), [4, 5]), ((1, 3), [6, 7])])
    verify_cor2e1_general("W18_Cor2E1_Odd", [3, 9], [((0, 1), [3, 6, 9]), ((1, 2), [4, 7, 10]), ((2, 0), [5, 8, 11])])
    test_chvatal_lovasz_pool()
