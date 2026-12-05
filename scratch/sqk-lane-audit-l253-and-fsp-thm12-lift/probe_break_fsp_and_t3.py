from fractions import Fraction
import random
from explore import (
    is_source_free, is_sink_free, is_qk, all_qks,
    induced_subgraph, nif_peel, get_A_S_U, build_lifts_for_pair
)
from test_fsp_mix import check_fsp_exact, simplex_max
from probe_fsp_adv import build_fixed_mu_lifts, check_dist_mix_fsp
from probe_hard import build_one_per_v_lifts

# Part A: Try to BREAK all-pairs and one-per-v fixed-mu_R Thm 1.2 FSP lift!
# Construction idea:
# Take a cycle C_5 (0->1->2->3->4->0) or gadget where vertex 0 has a B_k attachment:
# 0 -> 1, 1 -> {5..5+k-1}, {5..5+k-1} -> 2 (or -> 0, or -> 1)?
# Wait: if 5..5+k-1 -> 1 (digon with 1!), then for v=0: A_0={0,1}, S_0={5..5+k-1} (size k!), U_0=empty!
# Wait: what if we also have a sink-free graph where 0 is only reachable from a vertex that is never in Q?
def test_graph(name, adj):
    n = len(adj)
    assert is_source_free(n, adj) and is_sink_free(n, adj), f"{name} not SF+sinkfree"
    dists_all = build_fixed_mu_lifts(n, adj)
    ok_all, opt_all, _ = check_dist_mix_fsp(n, adj, dists_all)
    dists_one = build_one_per_v_lifts(n, adj)
    ok_one, opt_one, _ = check_dist_mix_fsp(n, adj, dists_one)
    # Also check: what if we ONLY allow mu_v with E|Q| <= n/2?
    small_dists = [d for d in dists_all if sum(p*len(Q) for Q,p in d[3].items()) <= Fraction(n, 2)]
    ok_sm, opt_sm, _ = check_dist_mix_fsp(n, adj, small_dists)
    print(f"{name:22s} (n={n}): all={str(opt_all):>6s} ({ok_all}), one={str(opt_one):>6s} ({ok_one}), small-only={str(opt_sm):>6s} ({ok_sm})")
    return ok_all, ok_one, ok_sm

# 1. C5 with B_k attached at 0->1
for k in [2, 3, 4]:
    # 0->1->2->3->4->0, plus 5..5+k-1 with 1->j and j->0
    adj = [[1], [2] + list(range(5, 5+k)), [3], [4], [0]] + [[0] for _ in range(k)]
    test_graph(f"C5_Bk(k={k},->0)", adj)

for k in [2, 3, 4]:
    # 0->1->2->3->4->0, plus 5..5+k-1 with 1->j and j->1 (digon!)
    adj = [[1], [2] + list(range(5, 5+k)), [3], [4], [0]] + [[1] for _ in range(k)]
    test_graph(f"C5_Bk(k={k},->1)", adj)

for k in [2, 3, 4]:
    # 0->1->2->3->4->0, plus 5..5+k-1 with 1->j and j->2
    adj = [[1], [2] + list(range(5, 5+k)), [3], [4], [0]] + [[2] for _ in range(k)]
    test_graph(f"C5_Bk(k={k},->2)", adj)

# 2. Two copies of C_5 joined, or C_3 -> C_5 with B_k
# Wait: what about C_5 -> C_3 where C_5 has B_k?
# 3. Search over ALL non-isomorphic / random sparse 1-out-regular-plus-few-arcs graphs!
rng = random.Random(999)
fails_sm = 0
fails_one = 0
fails_all = 0
n_tested = 0
first_sm = None
first_one = None
first_all = None

for trial in range(300):
    n = rng.choice([6, 7, 8, 9])
    # Start with a Hamiltonian cycle or disjoint cycles, add a few random arcs
    adj = [[] for _ in range(n)]
    if trial % 2 == 0:
        for i in range(n):
            adj[i].append((i + 1) % n)
        extra = rng.randint(0, n)
    else:
        # two cycles
        k = n // 2
        for i in range(k):
            adj[i].append((i + 1) % k)
        for i in range(k, n):
            adj[i].append(k + (i - k + 1) % (n - k))
        extra = rng.randint(1, n)
    for _ in range(extra):
        u = rng.randrange(n)
        v = rng.randrange(n)
        if u != v and v not in adj[u]:
            adj[u].append(v)
    n_tested += 1
    dists_all = build_fixed_mu_lifts(n, adj)
    ok_all, opt_all, _ = check_dist_mix_fsp(n, adj, dists_all)
    if not ok_all:
        fails_all += 1
        if first_all is None:
            first_all = (n, opt_all, adj)
    dists_one = build_one_per_v_lifts(n, adj)
    ok_one, opt_one, _ = check_dist_mix_fsp(n, adj, dists_one)
    if not ok_one:
        fails_one += 1
        if first_one is None:
            first_one = (n, opt_one, adj)
    small_dists = [d for d in dists_all if sum(p*len(Q) for Q,p in d[3].items()) <= Fraction(n, 2)]
    ok_sm, opt_sm, _ = check_dist_mix_fsp(n, adj, small_dists)
    if not ok_sm:
        fails_sm += 1
        if first_sm is None:
            first_sm = (n, opt_sm, adj)

print(f"\nCycle+extra screen ({n_tested} graphs, n=6..9):")
print(f"  small-only (E|Q|<=n/2) failures: {fails_sm}/{n_tested}")
print(f"  one-per-v failures:              {fails_one}/{n_tested}")
print(f"  all-pairs failures:              {fails_all}/{n_tested}")
if first_sm:
    print(f"  First small-only fail: n={first_sm[0]}, opt={first_sm[1]}, adj={first_sm[2]}")
if first_one:
    print(f"  First one-per-v fail:  n={first_one[0]}, opt={first_one[1]}, adj={first_one[2]}")
if first_all:
    print(f"  First all-pairs fail:  n={first_all[0]}, opt={first_all[1]}, adj={first_all[2]}")
