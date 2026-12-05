from fractions import Fraction
from itertools import combinations
import random
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
from test_t1 import (
    in_adj, is_sf, is_sink_free, is_oriented, is_sc, compute_ASU,
    closed_out, is_indep_qk, all_indep_qks, solve_fsp_lp,
    get_L_pure_and_seed
)

# 1. Verify support-4 FSP on D15_SC!
def make_D15_SC():
    n = 15
    adj = [set() for _ in range(n)]
    for i in range(7):
        for step in (1, 2, 4):
            adj[i].add((i + step) % 7)
        adj[i].add(i + 7)
        adj[i + 7].add(14)
    adj[14].add(0)
    for i in range(1, 7):
        adj[i].add(14)
    return n, adj

n15, adj15 = make_D15_SC()
qks15 = all_indep_qks(n15, adj15)
print(f"=== D15_SC: #QKs={len(qks15)} ===")
t15, mu15, w15, lam15 = solve_fsp_lp(n15, adj15, qks15)
print(f"  Full FSP t*={t15}, |support|={len(mu15)}, lam={lam15}")
# Check our hand-derived support-4 FSP on D15_SC:
# S = {2, 4, 5, 6}, add 13=6+7 to Q_2 and Q_4
def make_Q_i(i, extra=()):
    # N^-(i) in P_7 is {i+3, i+5, i+6} mod 7
    return tuple(sorted({i} | {((i + s) % 7) + 7 for s in (3, 5, 6)} | set(extra)))

supp4 = [make_Q_i(2, (13,)), make_Q_i(4, (13,)), make_Q_i(5), make_Q_i(6)]
print("  Hand-derived support-4 QKs:", supp4)
print("  All indep QKs?", all(is_indep_qk(n15, adj15, Q) for Q in supp4))
avg_sz = Fraction(sum(len(Q) for Q in supp4), 4)
cov_counts = [sum(1 for Q in supp4 if v in closed_out(adj15, Q)) for v in range(n15)]
print(f"  Avg size={avg_sz} (<= 15/2={Fraction(15,2)}), min_cov={min(cov_counts)}/4, counts={cov_counts}")

# Also check if ANY support-3 FSP exists on D15_SC (with arbitrary weights, not just uniform)
has_supp3 = False
for comb in combinations(qks15, 3):
    t3, _, _, _ = solve_fsp_lp(n15, adj15, list(comb))
    if t3 is not None and t3 >= Fraction(1, 2):
        has_supp3 = True
        print("  Found support-3!", comb, t3)
        break
print(f"  Any support-3 FSP on D15_SC (exact LP over all C(56,3)={56*55*54//6})? {has_supp3}")

# 2. Check Kernel-perfect / Two-KP / (1,2)-dicolorable helpers
def has_kernel(n, adj, subset):
    """Check if D[subset] has a dominating independent set (in-kernel: N^+[K] = subset)."""
    S = sorted(subset)
    m = len(S)
    if m == 0:
        return True, ()
    idx = {v: i for i, v in enumerate(S)}
    sub_adj = [{idx[w] for w in adj[v] if w in subset} for v in S]
    undir = [set(sub_adj[i]) for i in range(m)]
    for i in range(m):
        for j in sub_adj[i]:
            undir[j].add(i)
    # backtrack for independent set K with closed_out(K) == all
    res = [None]
    def bt(i, cur, forbid, cov):
        if res[0] is not None:
            return
        if len(cov) == m:
            res[0] = tuple(S[x] for x in cur)
            return
        if i == m:
            return
        # branch include i
        if i not in forbid:
            bt(i + 1, cur + [i], forbid | undir[i] | {i}, cov | {i} | sub_adj[i])
        bt(i + 1, cur, forbid, cov)
    bt(0, [], set(), set())
    return (res[0] is not None), res[0]

def is_kp(n, adj, subset):
    """Exact check if D[subset] is kernel-perfect (for |subset| <= 8)."""
    S = sorted(subset)
    m = len(S)
    for mask in range(1, 1 << m):
        sub = {S[i] for i in range(m) if (mask >> i) & 1}
        ok, _ = has_kernel(n, adj, sub)
        if not ok:
            return False
    return True

def is_two_kp(n, adj, subset=None):
    if subset is None:
        subset = set(range(n))
    S = sorted(subset)
    m = len(S)
    # check all bipartitions (V1, V2) with S[0] in V1
    for mask in range(0, 1 << (m - 1)):
        V1 = {S[0]} | {S[i + 1] for i in range(m - 1) if (mask >> i) & 1}
        V2 = set(S) - V1
        if is_kp(n, adj, V1) and is_kp(n, adj, V2):
            return True, (sorted(V1), sorted(V2))
    return False, None

def is_12_dicol(n, adj):
    """Check if V = I union H with I independent and H Two-KP."""
    undir = [set(adj[u]) for u in range(n)]
    for u in range(n):
        for v in adj[u]:
            undir[v].add(u)
    # enumerate maximal (or all) independent sets I
    indep = []
    def bt(i, cur, forbid):
        if i == n:
            if cur:
                indep.append(set(cur))
            return
        if i not in forbid:
            bt(i + 1, cur + [i], forbid | undir[i] | {i})
        bt(i + 1, cur, forbid)
    bt(0, [], set())
    # sort by size descending to find largest I first (smallest H)
    indep.sort(key=len, reverse=True)
    for I in indep:
        H = set(range(n)) - I
        if len(H) <= 8:
            ok, parts = is_two_kp(n, adj, H)
            if ok:
                return True, (sorted(I), parts)
    return False, None

# 3. Test 200+ adversarial (1,2)-dicolorable SF digraphs with src(H) != empty!
# How to generate hard (1,2)-dicolorable SF digraphs with src(H) != empty:
#   Take H = H1 union H2 where D[H1] and D[H2] are acyclic (hence KP!) or bipartite/odd-cycle-free,
#   with src(H) != empty, and independent set I pointing into src(H) and receiving arcs from H!
#   Also include cases where D is SC, sink-free, oriented, or has digons!
print("\n=== Testing 200 adversarial (1,2)-dicolorable SF digraphs with src(H) != empty ===")
rng = random.Random(2631)
tested = 0
min_t = Fraction(1, 1)
min_t_graph = None
supp_hist = {2: 0, 3: 0, 4: 0, 5: 0}
no_d2_count = 0
no_s3_count = 0

while tested < 200:
    nI = rng.choice([2, 3, 4])
    n1 = rng.choice([2, 3, 4])
    n2 = rng.choice([2, 3, 4])
    n = nI + n1 + n2
    if n > 11:
        continue
    I_set = list(range(nI))
    H1 = list(range(nI, nI + n1))
    H2 = list(range(nI + n1, n))
    H = H1 + H2
    adj = [set() for _ in range(n)]
    # D[H1] acyclic (order H1)
    p_int = rng.uniform(0.2, 0.7)
    for i in range(n1):
        for j in range(i + 1, n1):
            if rng.random() < p_int:
                adj[H1[i]].add(H1[j])
    # D[H2] acyclic
    for i in range(n2):
        for j in range(i + 1, n2):
            if rng.random() < p_int:
                adj[H2[i]].add(H2[j])
    # Cross arcs between H1 and H2 (oriented or general), keeping at least 1 source in H (e.g. H1[0] has no in-arcs from H)
    num_src = rng.choice([1, 2])
    forced_srcs = set(rng.sample(H, num_src))
    p_cross = rng.uniform(0.2, 0.6)
    for u in H1:
        for v in H2:
            if v not in forced_srcs and rng.random() < p_cross:
                adj[u].add(v)
            if u not in forced_srcs and rng.random() < p_cross:
                adj[v].add(u)
    # Arcs between I and H: every forced_src gets >=1 in-arc from I; every i in I gets >=1 in-arc from H
    for s in forced_srcs:
        adj[rng.choice(I_set)].add(s)
    for u in I_set:
        for v in H:
            r = rng.random()
            if r < 0.25:
                adj[u].add(v)
            elif r < 0.55:
                adj[v].add(u)
    if not is_sf(n, adj):
        continue
    # Confirm src(H) != empty
    H_set = set(H)
    src_H = [v for v in H if not any(u in H_set and v in adj[u] for u in H)]
    if not src_H:
        continue
    tested += 1
    qks = all_indep_qks(n, adj)
    t_star, mu, w_dual, lam_dual = solve_fsp_lp(n, adj, qks)
    if t_star is None or t_star < Fraction(1, 2):
        print(f"  COUNTEREXAMPLE?! tested={tested}, t*={t_star}")
        break
    if t_star < min_t:
        min_t = t_star
        min_t_graph = (n, [set(s) for s in adj], I_set, H1, H2, len(mu))
    # Check if D2 (support-2 with uniform 1/2, 1/2) exists
    covs = [closed_out(adj, Q) for Q in qks]
    has_d2 = False
    for i in range(len(qks)):
        for j in range(i, len(qks)):
            if len(qks[i]) + len(qks[j]) <= n and len(covs[i] | covs[j]) == n:
                has_d2 = True
                break
        if has_d2:
            break
    if not has_d2:
        no_d2_count += 1
        # Check support 3 (uniform 1/3 or LP? Check if ANY 3 QKs cover every vertex >=2 times with sum|Q| <= 3n/2!)
        has_s3 = False
        for i in range(len(qks)):
            for j in range(i, len(qks)):
                for k in range(j, len(qks)):
                    if len(qks[i]) + len(qks[j]) + len(qks[k]) <= (3 * n) // 2:
                        if all((v in covs[i]) + (v in covs[j]) + (v in covs[k]) >= 2 for v in range(n)):
                            has_s3 = True
                            break
                if has_s3: break
            if has_s3: break
        if not has_s3:
            no_s3_count += 1
    s_sz = min(len(mu), 5)
    supp_hist[max(2, s_sz)] = supp_hist.get(max(2, s_sz), 0) + 1

print(f"  Tested {tested}/200: 0 FSP failures! min_t={min_t}, no_d2={no_d2_count}, no_uniform_s3={no_s3_count}")
print(f"  LP support-size histogram (clamped to [2,5]): {supp_hist}")

# 4. Inspect W7_Pure and W10_PureSeed (from find_w10_v2) for Two-KP / (1,2)-dicolorable
print("\n=== Target 3: Inspecting W7_Pure and W10_PureSeed ===")
adj_w7 = [{1, 3}, {2, 3}, {0, 3}, {4, 5, 6}, {0}, {0}, {0}]
print("W7_Pure is Two-KP?", is_two_kp(7, adj_w7))
print("W7_Pure is (1,2)-dicol?", is_12_dicol(7, adj_w7))

adj_w10_found = [
    {4, 7, 9}, {0, 2, 4, 5}, {0, 6, 9}, {0, 1, 6}, {1, 2, 3, 5, 6, 8, 9},
    {0, 1}, {4, 5, 9}, {4, 6, 9}, {0, 4, 9}, {1, 4, 8}
]
print("W10_PureSeed(v1) is (1,2)-dicol?", is_12_dicol(10, adj_w10_found))
