from fractions import Fraction
import random
from explore import (
    is_source_free, is_sink_free, is_qk, all_qks,
    induced_subgraph, nif_peel, get_A_S_U, build_lifts_for_pair
)
from test_fsp_mix import check_fsp_exact, simplex_max
from probe_fsp_adv import build_fixed_mu_lifts, check_dist_mix_fsp
from probe_t2_deep import check_dist_mix_fsp_star

# 1. Check C5_star2_to2 FSP* over ALL QKs vs Thm 1.2 lifts
adj_c5s2 = [[1], [2, 5, 6], [3], [4], [0], [2], [2]]
n = len(adj_c5s2)
qks_all = all_qks(n, adj_c5s2)
dists_from_all_qks = [('qk', i, None, {q: Fraction(1)}) for i, q in enumerate(qks_all)]
ok_all_star, opt_all_star = check_dist_mix_fsp_star(n, adj_c5s2, dists_from_all_qks)
dists_thm12 = build_fixed_mu_lifts(n, adj_c5s2)
ok_t12_star, opt_t12_star = check_dist_mix_fsp_star(n, adj_c5s2, dists_thm12)
print(f"C5_star2_to2 (n=7, oriented!): ALL-QKs FSP* = {opt_all_star} ({ok_all_star}), Thm1.2-lifts FSP* = {opt_t12_star} ({ok_t12_star})")

# 2. Find smallest ORIENTED witness where minimizer-only Thm 1.2 lift fails FSP
rng = random.Random(31415)
best_ori_min_fail = None
for n in [4, 5, 6]:
    for trial in range(400):
        p = rng.uniform(0.25, 0.55)
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u+1, n):
                r = rng.random()
                if r < p/2:
                    adj[u].append(v)
                elif r < p:
                    adj[v].append(u)
        if not (is_source_free(n, adj) and is_sink_free(n, adj)):
            continue
        fvals = [len(get_A_S_U(n, adj, u)[1]) - len(get_A_S_U(n, adj, u)[2]) for u in range(n)]
        fmin = min(fvals)
        dists_all = build_fixed_mu_lifts(n, adj)
        dists_min = [d for d in dists_all if fvals[d[1]] == fmin]
        ok, opt, _ = check_dist_mix_fsp(n, adj, dists_min)
        if not ok:
            if best_ori_min_fail is None or (n, opt) < (best_ori_min_fail[0], best_ori_min_fail[1]):
                best_ori_min_fail = (n, opt, adj, fvals)
                if n <= 5 and opt == 0:
                    break
    if best_ori_min_fail and best_ori_min_fail[0] == n:
        break

print("Smallest oriented minimizer-only FSP failure:", best_ori_min_fail)

# 3. Find smallest sink-free witness for Obstruction (O2): W_i \ W_{i,bad} != empty with 1-cov < 1/2
best_o2 = None
for n in [5, 6, 7, 8]:
    for trial in range(500):
        p = rng.uniform(0.18, 0.42)
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    if trial % 2 == 0 and u > v and u in adj[v]:
                        continue
                    adj[u].append(v)
        if not (is_source_free(n, adj) and is_sink_free(n, adj)):
            continue
        fvals = [len(get_A_S_U(n, adj, u)[1]) - len(get_A_S_U(n, adj, u)[2]) for u in range(n)]
        fmin = min(fvals)
        for v in range(n):
            if fvals[v] != fmin:
                continue
            Av, Sv, Uv = get_A_S_U(n, adj, v)
            for s1 in Sv:
                As1, Ss1, Us1 = get_A_S_U(n, adj, s1)
                S_both = Sv & Ss1
                S_only = (Sv - {s1}) - S_both
                S_new = Ss1 - (Av | Sv)
                Ns1 = set(adj[s1])
                U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
                U_rem = (Uv - Ns1) - U_only
                Uv_keep = Uv - U_rem
                H1 = set(range(n)) - (Av | Sv | Uv | S_new)
                I1, J1, W1, R1 = nif_peel(adj, H1)
                if R1:
                    continue
                res = build_lifts_for_pair(n, adj, v, s1, frozenset(), frozenset())
                w_good1 = res['W1'] - res['W1_bad']
                w_good2 = res['W2'] - res['W2_bad']
                if w_good1 & w_good2:
                    # check 1-cov of a vertex in w_good1 & w_good2 under (Q1+Q2)/2
                    Q1, Q2 = res['Q1'], res['Q2']
                    c1 = set(Q1) | {y for u in Q1 for y in adj[u]}
                    c2 = set(Q2) | {y for u in Q2 for y in adj[u]}
                    for w in (w_good1 & w_good2):
                        if w not in c1 and w not in c2:
                            best_o2 = (n, v, s1, w, adj, sorted(Q1), sorted(Q2))
                            break
                if best_o2:
                    break
            if best_o2:
                break
        if best_o2:
            break
    if best_o2:
        break

print("Smallest Obstruction (O2) witness (W_i\\W_{i,bad} with 1-cov=0):", best_o2)
