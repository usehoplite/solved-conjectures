import random
from itertools import combinations

def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        if u != v:
            out[u] |= (1 << v)
            inn[v] |= (1 << u)
    return n, out, inn

def all_qks(n, out, inn):
    reach2 = [0] * n
    adj = [0] * n
    for i in range(n):
        r = (1 << i) | out[i]
        o = out[i]
        while o:
            j = (o & -o).bit_length() - 1
            o &= o - 1
            r |= out[j]
        reach2[i] = r
        adj[i] = (1 << i) | out[i] | inn[i]
    all_mask = (1 << n) - 1
    res = []
    def dfs(v, cur, cov, avail):
        if cov == all_mask:
            res.append(cur)
        if v >= n:
            return
        rem = avail & (~((1 << v) - 1))
        if cov != all_mask:
            mc = cov
            t = rem
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                mc |= reach2[u]
            if mc != all_mask:
                return
        if not rem:
            return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur | (1 << u), cov | reach2[u], avail & ~adj[u])
        dfs(u + 1, cur, cov, avail & ~(1 << u))
    dfs(0, 0, 0, all_mask)
    return res, reach2, adj

def find_min_deficient_H1(n, q_mask, inn):
    # Find smallest nonempty A subset Q with |N^-(A)| < |A|
    q_verts = [i for i in range(n) if (q_mask >> i) & 1]
    for r in range(2, len(q_verts) + 1):
        for comb in combinations(q_verts, r):
            u_mask = 0
            for v in comb:
                u_mask |= inn[v]
            if bin(u_mask).count('1') < r:
                a_mask = 0
                for v in comb:
                    a_mask |= (1 << v)
                return a_mask, u_mask
    return 0, 0

def cl_repair(n, out, inn, seed_mask):
    # Given independent set seed_mask, extend/repair to a QK of D by running CL on uncovered vertices
    # First compute reach2 of seed_mask
    def get_reach2(mask):
        r = mask
        t = mask
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            r |= out[u]
            o = out[u]
            while o:
                v = (o & -o).bit_length() - 1
                o &= o - 1
                r |= out[v]
        return r

    # Standard CL on induced subdigraph H (bitmask), prioritizing vertices with largest out-degree
    def cl_sub(H):
        if H == 0:
            return 0
        # Check for sources in H
        sources = 0
        t = H
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            if (inn[u] & H) == 0:
                sources |= (1 << u)
        if sources:
            rem = H & ~sources
            s = sources
            while s:
                u = (s & -s).bit_length() - 1
                s &= s - 1
                rem &= ~out[u]
            return sources | cl_sub(rem)
        # Pick vertex with max out-degree in H
        best_u = -1
        best_d = -1
        t = H
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            d = bin(out[u] & H).count('1')
            if d > best_d:
                best_d = d
                best_u = u
        rem = H & ~(1 << best_u) & ~out[best_u]
        q_sub = cl_sub(rem)
        if (inn[best_u] & q_sub) == 0:
            return q_sub | (1 << best_u)
        return q_sub

    # Also check: to preserve independence with seed_mask, we can only pick from vertices NOT adjacent to seed_mask,
    # OR we can run CL on D - N^+[seed_mask] and drop conflicts in seed_mask.
    all_m = (1 << n) - 1
    # Method 1: CL on H = V \ N^+[seed_mask], then keep seed_mask vertices that have no in-neighbor in Q_sub?
    # Better: delete N^+[seed_mask] from V, run CL on remainder to get Q_sub,
    # Wait: if Q_sub has an arc INTO seed_mask, we drop that vertex from seed_mask (it's 1-dominated by Q_sub, and its out-neighbors are 2-dominated by Q_sub!).
    # Wait: does that ALWAYS produce a valid QK of D?!
    # CHECK! Let H = V \ N^+[seed_mask]. Let Q_sub be a QK of H.
    # For any s in seed_mask: no arc s -> Q_sub (since N^+(s) was deleted!).
    # Only possible arcs between seed_mask and Q_sub are Q_sub -> seed_mask!
    # So set Q' = Q_sub U {s in seed_mask : N^-(s) cap Q_sub == empty}!
    # Claim: Q' is ALWAYS a valid QK of D!
    # Proof:
    # 1. Q' is independent: seed_mask is independent, Q_sub is independent, no arc seed_mask -> Q_sub, and we removed all s with Q_sub -> s!
    # 2. 2-domination:
    #    - Every v in H is 2-dominated by Q_sub subset Q'.
    #    - Every s in seed_mask \ Q' has q -> s for some q in Q_sub (1-dominated!), and every v in N^+(s) has q -> s -> v (2-dominated!).
    #    - Every s in seed_mask cap Q' 1-dominates N^+[s]!
    # THAT'S ALWAYS A VALID QK!! (It's the Generalized Chvatal-Lovasz Extension Lemma!)
    n_plus_seed = seed_mask
    t = seed_mask
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        n_plus_seed |= out[u]
    H = all_m & ~n_plus_seed
    q_sub = cl_sub(H)
    q_final = q_sub
    t = seed_mask
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        if (inn[u] & q_sub) == 0:
            q_final |= (1 << u)
    return q_final

def out_kernel_of_induced(n, out, inn, U):
    # Find an out-kernel K subset U of D[U] if one exists (K indep, U subset N^+[K])
    verts = [i for i in range(n) if (U >> i) & 1]
    k = len(verts)
    for mask in range(1, 1 << k):
        K = 0
        for b in range(k):
            if (mask >> b) & 1:
                K |= (1 << verts[b])
        # check independent and 1-dominating U
        indep = True
        cov = K
        t = K
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            if out[u] & K:
                indep = False
                break
            cov |= (out[u] & U)
        if indep and (cov & U) == U:
            return K
    return 0

def test_pivots_on_random():
    rng = random.Random(123)
    stats = {
        "total_h1_fail_min_qks": 0,
        "u_has_out_kernel": 0,
        "u_conflicts_q_minus_a": 0,
        "a_has_private_n2": 0,
        "a_all_sinks": 0,
        "p1_strict_improve_on_nonmin": 0,
        "p1_total_nonmin": 0,
        "p1_strict_improve_on_min": 0,
        "p2_valid_without_conflict": 0,
        "min_A_sizes": {},
    }
    for n in [6, 7, 8, 9]:
        for _ in range(1500):
            # random oriented source-free
            arcs = []
            for i in range(n):
                for j in range(i+1, n):
                    r = rng.random()
                    if r < 0.18: arcs.append((i, j))
                    elif r < 0.36: arcs.append((j, i))
            _, out, inn = make_digraph(n, arcs)
            if not all(inn[i] != 0 for i in range(n)):
                continue
            qks, reach2, adj = all_qks(n, out, inn)
            min_sz = min(bin(q).count('1') for q in qks)
            for q in qks:
                a_mask, u_mask = find_min_deficient_H1(n, q, inn)
                if a_mask == 0:
                    continue
                sz = bin(q).count('1')
                K = out_kernel_of_induced(n, out, inn, u_mask)
                if sz > min_sz:
                    stats["p1_total_nonmin"] += 1
                    if K:
                        # Try Generalized CL pivot seeded with K!
                        q_new = cl_repair(n, out, inn, K)
                        if bin(q_new).count('1') < sz:
                            stats["p1_strict_improve_on_nonmin"] += 1
                else:
                    stats["total_h1_fail_min_qks"] += 1
                    asz = bin(a_mask).count('1')
                    stats["min_A_sizes"][asz] = stats["min_A_sizes"].get(asz, 0) + 1
                    if K:
                        stats["u_has_out_kernel"] += 1
                    q_rem = q & ~a_mask
                    # Check if U conflicts with Q \ A
                    conflict = False
                    t = u_mask
                    while t:
                        u = (t & -t).bit_length() - 1
                        t &= t - 1
                        if (out[u] | inn[u]) & q_rem:
                            conflict = True
                            break
                    if conflict:
                        stats["u_conflicts_q_minus_a"] += 1
                    # Check if A is all sinks
                    all_sinks = True
                    t = a_mask
                    while t:
                        v = (t & -t).bit_length() - 1
                        t &= t - 1
                        if out[v] != 0:
                            all_sinks = False
                            break
                    if all_sinks:
                        stats["a_all_sinks"] += 1
                    # Check if A has private N^{++} targets not covered by (Q\A) U K
                    if K:
                        cov_rem = 0
                        t = q_rem | K
                        while t:
                            v = (t & -t).bit_length() - 1
                            t &= t - 1
                            cov_rem |= reach2[v]
                        if cov_rem != (1 << n) - 1:
                            stats["a_has_private_n2"] += 1
                        elif not conflict:
                            stats["p2_valid_without_conflict"] += 1
    print("--- TARGET 2: HALL-DEFICIENCY PIVOT ANATOMY (random oriented source-free n=6..9) ---")
    for k, v in stats.items():
        print(f"  {k}: {v}")

test_pivots_on_random()
