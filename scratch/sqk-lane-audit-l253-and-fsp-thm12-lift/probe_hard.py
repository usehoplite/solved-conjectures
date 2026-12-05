from fractions import Fraction
import random
from explore import (
    is_source_free, is_sink_free, is_qk, all_qks,
    induced_subgraph, nif_peel, get_A_S_U, build_lifts_for_pair
)
from test_fsp_mix import check_fsp_exact, collect_thm12_qks, simplex_max
from probe_fsp_adv import build_fixed_mu_lifts, check_dist_mix_fsp

# 1. Check min opt over 300 more diverse sink-free SF digraphs (including B_k gadgets, blowups, sparse n=7..9)
def make_Bk(k):
    # 0 -> 1, 1 -> 2..k+1, 2..k+1 -> 0
    adj = [[1], list(range(2, k+2))] + [[0] for _ in range(k)]
    return adj

def make_blowup(base_adj, parts_adj):
    # Replace vertex i of base_adj with parts_adj[i]
    offsets = []
    cur = 0
    for p in parts_adj:
        offsets.append(cur)
        cur += len(p)
    n = cur
    adj = [[] for _ in range(n)]
    for i, p in enumerate(parts_adj):
        off = offsets[i]
        for u, nbrs in enumerate(p):
            for v in nbrs:
                adj[off + u].append(off + v)
        for j in base_adj[i]:
            offj = offsets[j]
            for u in range(len(p)):
                for v in range(len(parts_adj[j])):
                    adj[off + u].append(offj + v)
    return adj

C3 = [[1], [2], [0]]
C4 = [[1], [2], [3], [0]]
C5 = [[1], [2], [3], [4], [0]]
P7 = [[(i+r)%7 for r in (1,2,4)] for i in range(7)]

specials = [
    ("B_4", make_Bk(4)),
    ("B_5", make_Bk(5)),
    ("P_7", P7),
    ("C3[C3,C3,C3]", make_blowup(C3, [C3, C3, C3])),
]

# Also test: take a sink-free graph where we ONLY allow ONE canonical s1 per v (minimizing f(s1))
def build_one_per_v_lifts(n, adj):
    dists = build_fixed_mu_lifts(n, adj)
    # Group by v, pick s1 minimizing f(s1)
    fvals = {}
    for u in range(n):
        _, S, U = get_A_S_U(n, adj, u)
        fvals[u] = len(S) - len(U)
    by_v = {}
    for item in dists:
        tag, v, s1, mu = item
        if v not in by_v:
            by_v[v] = item
        else:
            _, _, old_s1, _ = by_v[v]
            if s1 is not None and (old_s1 is None or fvals[s1] < fvals[old_s1]):
                by_v[v] = item
    return list(by_v.values())

for name, adj in specials:
    n = len(adj)
    if n <= 9:
        dists_all = build_fixed_mu_lifts(n, adj)
        ok_all, opt_all, _ = check_dist_mix_fsp(n, adj, dists_all)
        dists_one = build_one_per_v_lifts(n, adj)
        ok_one, opt_one, _ = check_dist_mix_fsp(n, adj, dists_one)
        print(f"{name:15s} (n={n}): all-pairs opt={opt_all} (pass={ok_all}), one-per-v opt={opt_one} (pass={ok_one})")

# Random search for ANY failure of one-per-v OR all-pairs on n=5..9
rng = random.Random(2026)
min_opt_all = Fraction(1)
min_opt_one = Fraction(1)
fail_one = []
fail_all = []
count = 0
for n in [5, 6, 7, 8]:
    for trial in range(60):
        # bias toward sparse oriented graphs (harder for FSP!)
        p = rng.uniform(0.15, 0.38)
        for _ in range(400):
            adj = [[] for _ in range(n)]
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < p:
                        if trial % 3 != 0 and u > v and u in adj[v]:
                            continue
                        adj[u].append(v)
            if is_source_free(n, adj) and is_sink_free(n, adj):
                break
        else:
            continue
        count += 1
        dists_all = build_fixed_mu_lifts(n, adj)
        ok_all, opt_all, dual_all = check_dist_mix_fsp(n, adj, dists_all)
        if opt_all < min_opt_all:
            min_opt_all = opt_all
        if not ok_all:
            fail_all.append((n, opt_all, adj, dual_all))
        dists_one = build_one_per_v_lifts(n, adj)
        ok_one, opt_one, dual_one = check_dist_mix_fsp(n, adj, dists_one)
        if opt_one < min_opt_one:
            min_opt_one = opt_one
        if not ok_one:
            fail_one.append((n, opt_one, adj, dual_one))

print(f"\nRandom screen ({count} sink-free SF digraphs, n=5..8):")
print(f"  All-pairs fixed-mu_R: failures={len(fail_all)}/{count}, min_opt={min_opt_all}")
print(f"  One-per-v fixed-mu_R: failures={len(fail_one)}/{count}, min_opt={min_opt_one}")
if fail_one:
    n, opt, adj, dual = fail_one[0]
    print(f"  First one-per-v failure: n={n}, opt={opt}, adj={adj}")
if fail_all:
    n, opt, adj, dual = fail_all[0]
    print(f"  First all-pairs failure: n={n}, opt={opt}, adj={adj}")
