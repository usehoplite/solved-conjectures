from fractions import Fraction
import random
from explore import (
    is_source_free, is_sink_free, is_qk, all_qks,
    induced_subgraph, nif_peel, get_A_S_U, build_lifts_for_pair
)
from test_fsp_mix import check_fsp_exact, collect_thm12_qks

def build_fixed_mu_lifts(n, adj):
    """
    For each v in V(D), build the EXACT induced FSP-lift distributions mu_v:
    - If S_v = empty: compute an exact FSP dist on R = D - A_v, lift to mu_v.
    - If S_v != empty: for each non-sink s1 in S_v, compute exact FSP dists on R1, R2,
      lift to mu_1 and mu_2, and include BOTH mu_1, mu_2 AND their 1/2 average mu_v.
    Returns list of distributions (each is dict Q -> Fraction) and also checks FSP on their convex hull!
    """
    in_nb = [{u for u in range(n) if v in adj[u]} for v in range(n)]
    dists = []
    cache_fsp = {}

    def get_fsp_dist(verts):
        key = tuple(sorted(verts))
        if key in cache_fsp:
            return cache_fsp[key]
        if not key:
            cache_fsp[key] = {frozenset(): Fraction(1)}
            return cache_fsp[key]
        vl, sub = induced_subgraph(adj, key)
        qks = all_qks(len(vl), sub)
        ok, opt, x_opt, _ = check_fsp_exact(len(vl), sub, qks)
        assert ok, f"Subgraph {key} failed FSP!"
        # normalize x_opt (sum of p_i)
        tot = sum(x_opt[:len(qks)])
        dist = {}
        for i, q in enumerate(qks):
            if x_opt[i] > 0:
                mapped = frozenset(vl[idx] for idx in q)
                dist[mapped] = x_opt[i] / tot
        cache_fsp[key] = dist
        return dist

    for v in range(n):
        Av, Sv, Uv = get_A_S_U(n, adj, v)
        if not Sv:
            R = set(range(n)) - Av
            mu_R = get_fsp_dist(R)
            mu_v = {}
            for qr, prob in mu_R.items():
                Q = qr if (qr & in_nb[v]) else (qr | {v})
                mu_v[Q] = mu_v.get(Q, Fraction(0)) + prob
            dists.append(('Sv=0', v, None, mu_v))
        else:
            for s1 in sorted(Sv):
                if len(adj[s1]) == 0:
                    continue
                As1, Ss1, Us1 = get_A_S_U(n, adj, s1)
                S_both = Sv & Ss1
                S_only = (Sv - {s1}) - S_both
                S_new = Ss1 - (Av | Sv)
                Ns1 = set(adj[s1])
                U_only = {u for u in (Uv - Ns1) if any(u in adj[s] for s in S_only)}
                U_rem = (Uv - Ns1) - U_only
                Uv_keep = Uv - U_rem
                H1 = set(range(n)) - (Av | Sv | Uv | S_new)
                _, _, _, R1 = nif_peel(adj, H1)
                H2 = set(range(n)) - (Av | Sv | Uv_keep | S_new)
                _, _, _, R2 = nif_peel(adj, H2)
                mu_R1 = get_fsp_dist(R1)
                mu_R2 = get_fsp_dist(R2)
                mu1 = {}
                for q1, p1 in mu_R1.items():
                    Q1 = build_lifts_for_pair(n, adj, v, s1, q1, next(iter(mu_R2)))['Q1']
                    mu1[Q1] = mu1.get(Q1, Fraction(0)) + p1
                mu2 = {}
                for q2, p2 in mu_R2.items():
                    Q2 = build_lifts_for_pair(n, adj, v, s1, next(iter(mu_R1)), q2)['Q2']
                    mu2[Q2] = mu2.get(Q2, Fraction(0)) + p2
                mu_avg = {}
                for Q, p in mu1.items():
                    mu_avg[Q] = mu_avg.get(Q, Fraction(0)) + p / 2
                for Q, p in mu2.items():
                    mu_avg[Q] = mu_avg.get(Q, Fraction(0)) + p / 2
                dists.append(('avg', v, s1, mu_avg))
    return dists

def check_dist_mix_fsp(n, adj, dists):
    """Check if convex hull of `dists` (list of (tag, v, s1, dict Q->prob)) satisfies FSP."""
    from test_fsp_mix import simplex_max
    m = len(dists)
    if m == 0:
        return False, Fraction(0), None
    c = [Fraction(0)] * m + [Fraction(1)]
    A = []
    b = []
    A.append([Fraction(1)] * m + [Fraction(0)])
    b.append(Fraction(1))
    # Row 1: sum alpha_i (2 E_i|Q| - n) <= 0
    row_sz = []
    cov_mat = [[Fraction(0)] * m for _ in range(n)]
    for i, (_, _, _, dist) in enumerate(dists):
        esz = sum(p * len(Q) for Q, p in dist.items())
        row_sz.append(2 * esz - n)
        for Q, p in dist.items():
            c1 = set(Q)
            for u in Q:
                c1.update(adj[u])
            for x in c1:
                cov_mat[x][i] += p
    A.append(row_sz + [Fraction(0)])
    b.append(Fraction(0))
    for x in range(n):
        A.append([-cov_mat[x][i] for i in range(m)] + [Fraction(1)])
        b.append(Fraction(0))
    opt, x_opt, dual = simplex_max(c, A, b)
    return opt >= Fraction(1, 2), opt, dual

# Test 1: Non-SC condensations (source SCC -> sink SCC)
def make_condensation(adj1, adj2, bridge_edges):
    n1, n2 = len(adj1), len(adj2)
    adj = [list(a) for a in adj1] + [[v + n1 for v in a] for a in adj2]
    for u, v in bridge_edges:
        adj[u].append(v + n1)
    return adj

C3 = [[1], [2], [0]]
C4 = [[1], [2], [3], [0]]
C5 = [[1], [2], [3], [4], [0]]
K2 = [[1], [0]]

test_graphs = []
# C3 -> C5 with various bridges
test_graphs.append(("C3->C5_1edge", make_condensation(C3, C5, [(0, 0)])))
test_graphs.append(("C3->C5_all", make_condensation(C3, C5, [(u, v) for u in range(3) for v in range(5)])))
test_graphs.append(("K2->C5_1edge", make_condensation(K2, C5, [(0, 0)])))
test_graphs.append(("C5->K2_1edge", make_condensation(C5, K2, [(0, 0)])))
test_graphs.append(("C5->C3_1edge", make_condensation(C5, C3, [(0, 0)])))
test_graphs.append(("C3->C3_1edge", make_condensation(C3, C3, [(0, 0)])))
test_graphs.append(("C4->C5_1edge", make_condensation(C4, C5, [(0, 0)])))
test_graphs.append(("C5->C4_1edge", make_condensation(C5, C4, [(0, 0)])))

# Also add 200 random sparse/medium sink-free SF digraphs on n=4..8
rng = random.Random(12345)
for n in range(4, 9):
    for trial in range(40):
        p = rng.uniform(0.15, 0.45)
        for _ in range(300):
            adj = [[] for _ in range(n)]
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < p:
                        if trial % 2 == 1 and u > v and u in adj[v]:
                            continue
                        adj[u].append(v)
            if is_source_free(n, adj) and is_sink_free(n, adj):
                test_graphs.append((f"rand_n{n}_{trial}", adj))
                break

fails_fixed = []
fails_allqk = []
for name, adj in test_graphs:
    n = len(adj)
    dists = build_fixed_mu_lifts(n, adj)
    ok, opt, dual = check_dist_mix_fsp(n, adj, dists)
    if not ok:
        fails_fixed.append((name, n, opt, adj, dual))
        qall = collect_thm12_qks(n, adj, only_minimizers=False)
        ok2, opt2, _, dual2 = check_fsp_exact(n, adj, qall)
        if not ok2:
            fails_allqk.append((name, n, opt2, adj, dual2))

print(f"Tested {len(test_graphs)} sink-free SF digraphs:")
print(f"  Fixed-mu_R convex-hull of {{mu_v}} FSP failures: {len(fails_fixed)}/{len(test_graphs)}")
print(f"  All-small-QK Thm 1.2 lift family FSP failures:   {len(fails_allqk)}/{len(test_graphs)}")
for item in fails_fixed[:5]:
    name, n, opt, adj, dual = item
    print(f"  FAIL(fixed): {name} n={n} opt={opt} adj={adj}")
for item in fails_allqk[:5]:
    name, n, opt, adj, dual = item
    print(f"  FAIL(allqk): {name} n={n} opt={opt} adj={adj}")
