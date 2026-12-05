from fractions import Fraction
import random
import sys
sys.path.append("scratch/sqk-lane-audit-l258-and-thm12-wcross-repair")
from explore_t3_fsp import (
    in_adj, is_indep_qk, all_indep_qks, qk_to_dist, nif_peel,
    solve_fsp_exact, get_fsp_dist_on_sub, pure_v_lift_dist, seed_Sv_lift_dist
)

def get_adversarial_fsp_dist_on_sub(n, adj, radj, R, v):
    """
    Choose an exact FSP distribution mu_R on D[R] that MAXIMIZES Pr[Q_R cap N^-(v) != empty]
    (forcing Case 1 as often as possible, starving N^+(v)!) while still being a valid FSP dist on D[R].
    """
    R = sorted(R)
    m = len(R)
    if m == 0:
        return [(frozenset(), Fraction(1))]
    idx = {u: i for i, u in enumerate(R)}
    sub_adj = [set() for _ in range(m)]
    for i, u in enumerate(R):
        for w in adj[u]:
            if w in idx: sub_adj[i].add(idx[w])
    qks = all_indep_qks(m, sub_adj)
    # Check if we can just pick the FSP dist among qks hitting N^-(v) if feasible,
    # else use standard FSP dist!
    hitting = [q for q in qks if any(R[i] in radj[v] for i in q)]
    if hitting:
        ds_hit = [qk_to_dist(m, sub_adj, q) for q in hitting]
        res = solve_fsp_exact(m, ds_hit)
        if res is not None and res[0] >= Fraction(1, 2):
            _, p_vec, _, _ = res
            return [(frozenset(R[i] for i in hitting[j]), p_vec[j]) for j in range(len(hitting)) if p_vec[j] > 0]
    return get_fsp_dist_on_sub(n, adj, R)

def pure_v_lift_adv(n, adj, radj, v):
    Av = {v} | adj[v]
    I, J, W, R = nif_peel(n, adj, Av)
    mu_R = get_adversarial_fsp_dist_on_sub(n, adj, radj, R, v)
    cov = [Fraction(0)] * n
    exp_sz = Fraction(0)
    for QR, prob in mu_R:
        Q_base = I | QR
        c1 = set(Q_base)
        for u in Q_base: c1 |= adj[u]
        c2 = set(c1)
        for u in c1: c2 |= adj[u]
        W_bad = {w for w in W if w not in c2}
        if (Q_base & radj[v]) == set():
            Q = Q_base | {v}
        else:
            Q = Q_base | W_bad
        assert is_indep_qk(n, adj, Q)
        c1Q = set(Q)
        for u in Q: c1Q |= adj[u]
        for u in c1Q: cov[u] += prob
        exp_sz += prob * len(Q)
    return (cov, exp_sz)

def seed_Sv_lift_adv(n, adj, radj, v):
    Av = {v} | adj[v]
    Sv = {x for x in range(n) if x not in Av and radj[x].issubset(Av)}
    B = set(Av) | Sv
    for s in Sv: B |= adj[s]
    I, J, W, R = nif_peel(n, adj, B)
    mu_R = get_adversarial_fsp_dist_on_sub(n, adj, radj, R, v)
    cov = [Fraction(0)] * n
    exp_sz = Fraction(0)
    for QR, prob in mu_R:
        Q_base = Sv | I | QR
        if (Q_base & radj[v]) == set():
            Q = Q_base | {v}
        else:
            Q = Q_base
        assert is_indep_qk(n, adj, Q)
        c1Q = set(Q)
        for u in Q: c1Q |= adj[u]
        for u in c1Q: cov[u] += prob
        exp_sz += prob * len(Q)
    return (cov, exp_sz)

# 1. Test W11_DualHub (n=11, oriented, SC, sink-free)
# 0,1,2 = R1 (0->1->2->0), all -> 6 (h1)
# 3,4,5 = R2 (3->4->5->3), all -> 7 (h2)
# 6 (h1) -> 8,9,10; 7 (h2) -> 8,9,10
# 8,9,10 -> 0, 3
n11 = 11
adj11 = [
    {1, 6}, {2, 6}, {0, 6},
    {4, 7}, {5, 7}, {3, 7},
    {8, 9, 10}, {8, 9, 10},
    {0, 3}, {0, 3}, {0, 3}
]
radj11 = in_adj(n11, adj11)
p11 = [pure_v_lift_adv(n11, adj11, radj11, v) for v in range(n11)]
s11 = [seed_Sv_lift_adv(n11, adj11, radj11, v) for v in range(n11)]
rp11 = solve_fsp_exact(n11, p11)
rc11 = solve_fsp_exact(n11, p11 + s11)
print(f"W11_DualHub (adv mu_R): L-Pure t*={rp11[0]}, L-Pure+Seed-S_v t*={rc11[0]}")

# 2. Test 300 diverse sink-free SF digraphs (n=5..8) under ADVERSARIAL mu_R!
rng = random.Random(999)
adv_pure_fails = 0
adv_combo_fails = 0
min_t_adv_combo = Fraction(2)
worst_adv = None

for trial in range(300):
    n = rng.randint(5, 8)
    ori = (trial % 2 == 0)
    adj = [set() for _ in range(n)]
    for i in range(n): adj[i].add((i + 1) % n)
    p = rng.uniform(0.08, 0.42)
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p:
                if ori and u in adj[v]: continue
                adj[u].add(v)
    radj = in_adj(n, adj)
    p_ds = [pure_v_lift_adv(n, adj, radj, v) for v in range(n)]
    s_ds = [seed_Sv_lift_adv(n, adj, radj, v) for v in range(n)]
    rp = solve_fsp_exact(n, p_ds)
    rc = solve_fsp_exact(n, p_ds + s_ds)
    if rp is None or rp[0] < Fraction(1, 2): adv_pure_fails += 1
    if rc is None or rc[0] < Fraction(1, 2):
        adv_combo_fails += 1
    if rc is not None and rc[0] < min_t_adv_combo:
        min_t_adv_combo = rc[0]
        worst_adv = (n, [sorted(a) for a in adj], rc[0], rc[2], rc[3])

print(f"300 sink-free SF digraphs under ADVERSARIAL mu_R (n=5..8):")
print(f"  L-Pure fails: {adv_pure_fails}")
print(f"  L-Pure + Seed-S_v fails: {adv_combo_fails}, min t*={min_t_adv_combo}")
if worst_adv:
    print(f"  Worst: n={worst_adv[0]}, t*={worst_adv[2]}, lam={worst_adv[4]}, w={[str(x) for x in worst_adv[3]]}")
    print(f"    adj={worst_adv[1]}")
