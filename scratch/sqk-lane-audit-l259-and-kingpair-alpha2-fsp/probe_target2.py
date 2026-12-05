import random
from fractions import Fraction
from audit_l259 import (
    bits, is_oriented, is_sc, alpha_le_2, n_plus_closed, n_pp_closed,
    all_is, all_qks, exact_lp_min_max
)

def king_pairs(adj):
    """
    Family K(D): all QKs of D that are either:
      - a singleton king {x}, or
      - a pair {x, k} where k is a king of D[N_Gbar(x)] (or x is a king of D[N_Gbar(k)]).
    """
    n = len(adj)
    kings_of_gbar = []
    for x in range(n):
        gbar = [v for v in range(n) if v != x and not ((adj[x] >> v) & 1) and not ((adj[v] >> x) & 1)]
        gbar_mask = sum(1 << v for v in gbar)
        ks = set()
        for k in gbar:
            m1 = (1 << k) | (adj[k] & gbar_mask)
            m2 = m1
            for u in bits(m1, n):
                m2 |= (adj[u] & gbar_mask)
            if m2 == gbar_mask:
                ks.add(k)
        kings_of_gbar.append(ks)

    qks = all_qks(adj)
    K = []
    for Q in qks:
        if len(Q) == 1:
            K.append(Q)
        elif len(Q) == 2:
            a, b = Q
            if (b in kings_of_gbar[a]) or (a in kings_of_gbar[b]):
                K.append(Q)
    return K

def exact_lp_family(adj, fam):
    n = len(adj)
    rows = []
    for Q in fam:
        m = n_plus_closed(adj, Q)
        rows.append([1 if (m >> j) & 1 else 0 for j in range(n)])
    return exact_lp_min_max(rows)

def gen_random_ori_alpha2(n, gbar_edge_prob, rng):
    gbar = [0] * n
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(edges)
    for u, v in edges:
        if rng.random() < gbar_edge_prob:
            if (gbar[u] & gbar[v]) == 0:
                gbar[u] |= (1 << v)
                gbar[v] |= (1 << u)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if not ((gbar[i] >> j) & 1):
                if rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
    return adj

def gen_bipartite_gbar_ori(n1, n2, p_miss, rng):
    n = n1 + n2
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            same_part = (i < n1 and j < n1) or (i >= n1 and j >= n1)
            if same_part or rng.random() >= p_miss:
                if rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
    return adj

def test_candidates_on_instance(adj, w):
    n = len(adj)
    qks = set(all_qks(adj))

    def cov(Q):
        m = n_plus_closed(adj, Q)
        return sum(w[v] for v in bits(m, n))

    def cl_recursive(sub_nodes, mode="min_diff"):
        if not sub_nodes:
            return ()
        sub_mask = sum(1 << v for v in sub_nodes)
        if mode == "min_diff":
            x = min(sub_nodes, key=lambda v: (sum(w[u] for u in bits(adj[v] & sub_mask, n)) - w[v],
                                              bin(adj[v] & sub_mask).count("1"), v))
        elif mode == "min_out":
            x = min(sub_nodes, key=lambda v: (sum(w[u] for u in bits(adj[v] & sub_mask, n)),
                                              bin(adj[v] & sub_mask).count("1"), v))
        elif mode == "max_w":
            x = max(sub_nodes, key=lambda v: (w[v], -sum(w[u] for u in bits(adj[v] & sub_mask, n)), v))
        rem = [v for v in sub_nodes if v != x and not ((adj[x] >> v) & 1)]
        QH = cl_recursive(rem, mode)
        if any((adj[q] >> x) & 1 for q in QH):
            return QH
        else:
            return tuple(sorted(QH + (x,)))

    res = {}
    for mode in ["min_diff", "min_out", "max_w"]:
        Q = cl_recursive(list(range(n)), mode)
        assert Q in qks, f"CL {mode} returned non-QK {Q}"
        res[f"CL_{mode}"] = cov(Q)

    best_wk = Fraction(-1)
    for x in range(n):
        if (x,) in qks:
            best_wk = max(best_wk, cov((x,)))
        gbar = [v for v in range(n) if v != x and not ((adj[x] >> v) & 1) and not ((adj[v] >> x) & 1)]
        if gbar:
            gbar_mask = sum(1 << v for v in gbar)
            kx = max(gbar, key=lambda k: (sum(w[u] for u in bits((1 << k) | (adj[k] & gbar_mask), n)),
                                          bin(adj[k] & gbar_mask).count("1"), k))
            pair = tuple(sorted((x, kx)))
            if pair in qks:
                best_wk = max(best_wk, cov(pair))
    res["weighted_king_pair"] = best_wk

    K = king_pairs(adj)
    res["K_family"] = max(cov(Q) for Q in K)
    return res

rng = random.Random(42)

print("=== Testing random oriented SC alpha<=2 digraphs (n=6..10) ===")
min_qk_lp = Fraction(1)
min_K_lp = Fraction(1)
min_K_non_sc_lp = Fraction(1)
cand_mins = {}
cand_fails = {}
tested_sc = 0
tested_non_sc = 0

for trial in range(400):
    n = rng.choice([6, 7, 8, 9, 10])
    if trial % 2 == 0:
        adj = gen_random_ori_alpha2(n, rng.choice([0.3, 0.5, 0.7, 0.9]), rng)
    else:
        n1 = rng.randint(2, n - 2)
        adj = gen_bipartite_gbar_ori(n1, n - n1, rng.choice([0.5, 0.8, 1.0]), rng)
    assert is_oriented(adj) and alpha_le_2(adj)
    sc = is_sc(adj)
    qks = all_qks(adj)
    K = king_pairs(adj)
    t_qk, w_qk, _ = exact_lp_family(adj, qks)
    t_K, w_K, _ = exact_lp_family(adj, K)
    if sc:
        tested_sc += 1
        if t_qk < min_qk_lp:
            min_qk_lp = t_qk
        if t_K < min_K_lp:
            min_K_lp = t_K
        for w in [w_qk, w_K]:
            res = test_candidates_on_instance(adj, w)
            for k, val in res.items():
                if k not in cand_mins or val < cand_mins[k]:
                    cand_mins[k] = val
                if val < Fraction(1, 2):
                    cand_fails[k] = cand_fails.get(k, 0) + 1
    else:
        tested_non_sc += 1
        if t_K < min_K_non_sc_lp:
            min_K_non_sc_lp = t_K

print(f"Tested SC={tested_sc}, non-SC={tested_non_sc}")
print(f"Min QK LP (SC) = {min_qk_lp}")
print(f"Min K(D) LP (SC) = {min_K_lp}")
print(f"Min K(D) LP (non-SC) = {min_K_non_sc_lp}")
for k in sorted(cand_mins):
    print(f"  Candidate {k:20s}: min={cand_mins[k]}, fails(<1/2)={cand_fails.get(k, 0)}")
