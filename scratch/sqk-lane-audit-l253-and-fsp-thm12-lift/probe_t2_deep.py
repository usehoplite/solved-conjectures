from fractions import Fraction
import random
from explore import (
    is_source_free, is_sink_free, is_qk, all_qks,
    induced_subgraph, nif_peel, get_A_S_U, build_lifts_for_pair
)
from test_fsp_mix import check_fsp_exact, simplex_max
from probe_fsp_adv import build_fixed_mu_lifts, check_dist_mix_fsp

# Test: Can ANY graph fail `small-only` (only mu_{v,s1} with E|Q| <= n/2) or `all-pairs`?
# Let's test ALL 200+ graphs where we force high f(0) and check exact min_opt for small-only, all-pairs, and minimizer-only!
def test_family(graphs, label):
    f_min, f_sm, f_all = 0, 0, 0
    worst_sm = (Fraction(2), None)
    worst_all = (Fraction(2), None)
    for name, adj in graphs:
        n = len(adj)
        dists_all = build_fixed_mu_lifts(n, adj)
        fvals = [len(get_A_S_U(n, adj, u)[1]) - len(get_A_S_U(n, adj, u)[2]) for u in range(n)]
        fmin = min(fvals)
        dists_min = [d for d in dists_all if fvals[d[1]] == fmin]
        dists_sm = [d for d in dists_all if sum(p*len(Q) for Q,p in d[3].items()) <= Fraction(n, 2)]
        ok_min, opt_min, _ = check_dist_mix_fsp(n, adj, dists_min)
        ok_sm, opt_sm, _ = check_dist_mix_fsp(n, adj, dists_sm)
        ok_all, opt_all, _ = check_dist_mix_fsp(n, adj, dists_all)
        if not ok_min: f_min += 1
        if not ok_sm: f_sm += 1
        if not ok_all: f_all += 1
        if opt_sm < worst_sm[0]: worst_sm = (opt_sm, (name, n, adj))
        if opt_all < worst_all[0]: worst_all = (opt_all, (name, n, adj))
    print(f"[{label}] ({len(graphs)} graphs): min-only fails={f_min}, small-only fails={f_sm} (worst={worst_sm[0]}), all-pairs fails={f_all} (worst={worst_all[0]})")
    if f_sm > 0:
        print("  WORST small-only:", worst_sm[1])
    if f_all > 0:
        print("  WORST all-pairs:", worst_all[1])

# Build targeted asymmetric graphs:
# 1. Oriented cycles C_k with attached high-f digon/oriented stars
targeted = []
# C_m (0->1->...->m-1->0) plus k leaves with 1->j, j->1 (or j->0, j->2)
for m in [4, 5, 6]:
    for k in [2, 3]:
        for target_back in [0, 1, 2]:
            adj = [[(i+1)%m] for i in range(m)]
            for j in range(m, m+k):
                adj[1].append(j)
                adj.append([target_back])
            targeted.append((f"C{m}_star{k}_to{target_back}", adj))

# 2. Oriented-only (no digons!) graphs with Subcase 2a or large S_new
# Take a 3-cycle + 3-cycle + bridges, or 4-cycle + 5-cycle + bridges
rng = random.Random(202605)
for trial in range(150):
    n = rng.choice([5, 6, 7, 8])
    # random oriented sink-free SF digraph with low density (hardest for FSP!)
    for _ in range(500):
        adj = [[] for _ in range(n)]
        # ensure each vertex has >=1 out and >=1 in by random permutation + extra arcs
        perm = list(range(n))
        rng.shuffle(perm)
        # avoid fixed points
        if any(perm[i] == i for i in range(n)):
            continue
        for i in range(n):
            adj[i].append(perm[i])
        extra = rng.randint(0, n)
        for _ in range(extra):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v and v not in adj[u] and u not in adj[v]:
                adj[u].append(v)
        if is_source_free(n, adj) and is_sink_free(n, adj):
            targeted.append((f"ori_perm_n{n}_{trial}", adj))
            break

test_family(targeted, "Targeted + Oriented Permutations")

# 3. Check ALL-VERTEX FSP* (2p + q >= 1) on the same family!
def check_dist_mix_fsp_star(n, adj, dists):
    m = len(dists)
    if m == 0:
        return False, Fraction(0)
    c = [Fraction(0)] * m + [Fraction(1)]
    A = [[Fraction(1)] * m + [Fraction(0)]]
    b = [Fraction(1)]
    row_sz = []
    val_mat = [[Fraction(0)] * m for _ in range(n)]
    for i, (_, _, _, dist) in enumerate(dists):
        esz = sum(p * len(Q) for Q, p in dist.items())
        row_sz.append(2 * esz - n)
        for Q, p in dist.items():
            c1 = set()
            for u in Q:
                c1.update(adj[u])
            for x in range(n):
                if x in Q:
                    val_mat[x][i] += 2 * p
                elif x in c1:
                    val_mat[x][i] += p
    A.append(row_sz + [Fraction(0)])
    b.append(Fraction(0))
    for x in range(n):
        A.append([-val_mat[x][i] for i in range(m)] + [Fraction(1)])
        b.append(Fraction(0))
    opt, _, _ = simplex_max(c, A, b)
    return opt >= Fraction(1), opt

fsp_star_fails = 0
worst_star = (Fraction(5), None)
for name, adj in targeted[:60]:
    n = len(adj)
    dists_all = build_fixed_mu_lifts(n, adj)
    ok, opt = check_dist_mix_fsp_star(n, adj, dists_all)
    if not ok:
        fsp_star_fails += 1
    if opt < worst_star[0]:
        worst_star = (opt, (name, n, adj))
print(f"[FSP* on first 60 targeted] all-pairs fails={fsp_star_fails}/60, worst 2p+q={worst_star[0]} on {worst_star[1][0]}")
