import random
from probe_universal_a2_and_a3 import get_B, get_non_adj, all_qks_alpha2, gen_alpha2

def repair_to_qk_dist(n, adj, B, M, w, I, depth=0):
    # Returns a list of (prob, qk_tuple)
    if depth > n + 2:
        return []
    if len(I) == 1:
        K = B[I[0]]
    else:
        K = B[I[0]] & B[I[1]]
    if K == 0:
        return [(1.0, I)]
    # Find a QK of D[K]
    # Compute B inside D[K]
    k_verts = [x for x in range(n) if (K >> x) & 1]
    B_K = {}
    for x in k_verts:
        r = (1 << x) | (adj[x] & K)
        m = adj[x] & K
        while m:
            y = (m & -m).bit_length() - 1
            r |= (adj[y] & K)
            m &= m - 1
        B_K[x] = K ^ r
    # Check if D[K] has a 2-QK
    for i in range(len(k_verts)):
        x = k_verts[i]
        for j in range(i + 1, len(k_verts)):
            y = k_verts[j]
            if ((M[x] >> y) & 1) and (B_K[x] & B_K[y]) == 0:
                # Lemma A: {x, y} is a valid 2-QK of ALL of D with N^+[I] subsetneq N^+[{x, y}]!
                assert (B[x] & B[y]) == 0
                return [(1.0, (x, y))]
    # Otherwise D[K] has a 1-QK z
    z = None
    for x in k_verts:
        if B_K[x] == 0:
            z = x
            break
    assert z is not None
    if len(I) == 1 and ((M[I[0]] >> z) & 1):
        assert (B[I[0]] & B[z]) == 0
        return [(1.0, (I[0], z))]
    # Now z beats at least one vertex of I.
    # Sample u in M(z) ~ w_u / w(M(z)) if w(M(z)) > 0, else just {z}, and recursively repair!
    Mz = M[z]
    W_Mz = sum(w[u] for u in range(n) if (Mz >> u) & 1)
    if W_Mz == 0:
        return repair_to_qk_dist(n, adj, B, M, w, (z,), depth + 1)
    out = []
    for u in range(n):
        if ((Mz >> u) & 1) and w[u] > 0:
            p = w[u] / W_Mz
            sub = repair_to_qk_dist(n, adj, B, M, w, (z, u), depth + 1)
            for ps, qs in sub:
                out.append((p * ps, qs))
    return out

def eval_repaired_norm_greedy(n, adj, w):
    B = get_B(n, adj)
    M, _ = get_non_adj(n, adj)
    W = sum(w)
    exp_cov = 0.0
    total_p = 0.0
    for v in range(n):
        if w[v] == 0: continue
        pv = w[v] / W
        Mv = M[v]
        W_Mv = sum(w[u] for u in range(n) if (Mv >> u) & 1)
        if W_Mv == 0:
            dist = repair_to_qk_dist(n, adj, B, M, w, (v,))
            for p, q in dist:
                cm = 0
                for x in q: cm |= (1 << x) | adj[x]
                cov = sum(w[x] for x in range(n) if (cm >> x) & 1)
                exp_cov += pv * p * cov
                total_p += pv * p
        else:
            for u in range(n):
                if ((Mv >> u) & 1) and w[u] > 0:
                    pu = w[u] / W_Mv
                    dist = repair_to_qk_dist(n, adj, B, M, w, (v, u))
                    for p, q in dist:
                        cm = 0
                        for x in q: cm |= (1 << x) | adj[x]
                        cov = sum(w[x] for x in range(n) if (cm >> x) & 1)
                        exp_cov += pv * pu * p * cov
                        total_p += pv * pu * p
    return exp_cov / W, total_p

random.seed(101)
fails_half = 0
fails_strict = 0
loops = 0
worst_val = 1.0
worst_ex = None
for n in [5, 6, 7, 8, 9]:
    for _ in range(300):
        adj = gen_alpha2(n, random.uniform(0.05, 0.45), random.uniform(0.0, 0.1))
        for _ in range(3):
            w = [random.randint(0, 4) for _ in range(n)]
            if sum(w) == 0: w[0] = 1
            val, tp = eval_repaired_norm_greedy(n, adj, w)
            if abs(tp - 1.0) > 1e-6:
                loops += 1
                continue
            W = sum(w)
            lb = 0.5 + 0.5 * sum(x*x for x in w) / (W * W)
            if val < 0.5 - 1e-9:
                fails_half += 1
                if val < worst_val:
                    worst_val = val
                    worst_ex = (n, adj, w, val, lb)
            if val < lb - 1e-9:
                fails_strict += 1

print(f"Repaired NormGreedy: loops={loops}, fails_half={fails_half}, fails_strict={fails_strict}, worst_val={worst_val:.6f}")
if worst_ex:
    n, adj, w, val, lb = worst_ex
    print(f"  Worst fail: n={n}, val={val:.6f}, lb={lb:.6f}, w={w}")
