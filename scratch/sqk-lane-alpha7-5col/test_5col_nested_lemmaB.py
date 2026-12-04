import random
from itertools import combinations
from fractions import Fraction

# Find an out-1-kernel of a bipartite digraph on subset `mask` (always exists by Richardson's theorem!)
def bipartite_out_kernel(n, out, mask, c_mask_a):
    # mask is a subset of C_a U C_b; c_mask_a is C_a
    # Simple exact search or iterative peeling of sources?
    # Even better: Gale-Shapley / Richardson on bipartite!
    # For small n <= 20, exact fast search for an independent 1-dominating set in mask:
    verts = [v for v in range(n) if (mask >> v) & 1]
    if not verts: return 0
    # Greedy/recursive with pruning
    adj = [0] * n
    for v in verts:
        adj[v] = (out[v] & mask)
    in_m = [0] * n
    for u in verts:
        t = adj[u]
        while t:
            v = (t & -t).bit_length() - 1; t &= t - 1
            in_m[v] |= (1 << u)
    undir = [adj[v] | in_m[v] for v in range(n)]
    def dfs(K, cand, dom):
        uncov = mask & ~dom
        if uncov == 0: return K
        # pick uncov vertex with fewest in-neighbors in cand
        bu, bc = -1, 100
        t = uncov
        while t:
            u = (t & -t).bit_length() - 1; t &= t - 1
            opts = cand & (in_m[u] | (1 << u))
            c = opts.bit_count()
            if c == 0: return None
            if c < bc: bc, bu = c, u
        opts = cand & (in_m[bu] | (1 << bu))
        while opts:
            v = (opts & -opts).bit_length() - 1; opts &= opts - 1
            res = dfs(K | (1 << v), cand & ~undir[v] & ~(1 << v), dom | (1 << v) | adj[v])
            if res is not None: return res
            cand &= ~(1 << v)
        return None
    res = dfs(0, mask, 0)
    assert res is not None
    return res

def closed_out1(n, out, S):
    d = S
    t = S
    while t:
        v = (t & -t).bit_length() - 1; t &= t - 1
        d |= out[v]
    return d

# Given 5-colorable H = C_0 U ... U C_4, build S_{a,b; c,d} via nested Lemma B:
# 1. A = C_a U C_b; R1 = V \ N+[A] <= C_c U C_d U C_e
# 2. Inside H[R1], apply Lemma B to B = R1 cap (C_c U C_d):
#    R2 = R1 \ N+_{R1}[B] <= C_e (independent set! So T2 = R2 is its unique QK!)
#    B' = B \ N+(T2); K_B = out-1-kernel of H[B']; T1 = T2 U K_B in Q(H[R1])
# 3. A' = A \ N+(T1); K_A = out-1-kernel of H[A']; S = T1 U K_A in Q(H)!
def build_nested_qks(n, out, cmask):
    all_m = (1 << n) - 1
    qks = []
    for a, b in combinations(range(5), 2):
        rem_cols = [x for x in range(5) if x not in (a, b)]
        A = cmask[a] | cmask[b]
        R1 = all_m & ~closed_out1(n, out, A)
        for c, d in combinations(rem_cols, 2):
            B = R1 & (cmask[c] | cmask[d])
            R2 = R1 & ~closed_out1(n, out, B)
            # R2 is a subset of the 5th color class C_e -> independent!
            T2 = R2
            B_prime = B & ~closed_out1(n, out, T2)
            K_B = bipartite_out_kernel(n, out, B_prime, cmask[c])
            T1 = T2 | K_B
            A_prime = A & ~closed_out1(n, out, T1)
            K_A = bipartite_out_kernel(n, out, A_prime, cmask[a])
            S = T1 | K_A
            qks.append(S)
    return qks

rng = random.Random(42)
for mode in ["complete", "sparse"]:
    worst_uniform = Fraction(1, 1)
    fail_ps = 0
    for tr in range(200):
        n = 15
        out = [0] * n
        cmask = [0] * 5
        for i in range(n): cmask[i % 5] |= (1 << i)
        for i in range(n):
            for j in range(i + 1, n):
                if (i % 5) != (j % 5):
                    if mode == "complete":
                        if rng.random() < 0.5: out[i] |= (1 << j)
                        else: out[j] |= (1 << i)
                    else:
                        r = rng.random()
                        if r < 0.35: out[i] |= (1 << j)
                        elif r < 0.70: out[j] |= (1 << i)
        qks = build_nested_qks(n, out, cmask)
        covs = [closed_out1(n, out, S) for S in qks]
        # Check uniform coverage over the 30 nested QKs
        min_c = min(sum(1 for cv in covs if (cv >> v) & 1) for v in range(n))
        frac = Fraction(min_c, len(covs))
        if frac < worst_uniform: worst_uniform = frac
        # Check Pair-Split among just these 30 nested QKs
        all_m = (1 << n) - 1
        ps = any((covs[i] | covs[j]) == all_m for i in range(len(covs)) for j in range(i, len(covs)))
        if not ps: fail_ps += 1
    print(f"5-col {mode} n=15 (200 trials): worst uniform(30 nested QKs) = {worst_uniform} ({float(worst_uniform):.4f}), Pair-Split fails among 30 = {fail_ps}/200")
