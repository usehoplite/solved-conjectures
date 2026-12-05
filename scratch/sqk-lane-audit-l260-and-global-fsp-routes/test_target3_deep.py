from fractions import Fraction
import random
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
from test_t1 import (
    in_adj, is_sf, is_sink_free, is_oriented, is_sc, compute_ASU,
    closed_out, is_indep_qk, all_indep_qks, solve_fsp_lp,
    get_L_pure_and_seed, nif_peel, induced_qks
)
from explore_target2_3 import has_kernel, is_kp, is_two_kp, is_12_dicol, make_D15_SC

rng = random.Random(2632)

# 1. Find W10_PureSeed where {0, 4} IS an independent QK, t_both = 1/3, t_plus_04 >= 1/2, t_all = 1
print("=== 1. Finding W10_PureSeed with {0, 4} as independent QK ===")
def badness_w10(adj):
    if not (is_sf(10, adj) and is_sink_free(10, adj) and is_sc(10, adj)):
        return 10000
    if not is_indep_qk(10, adj, {0, 4}):
        return 5000
    _, both = get_L_pure_and_seed(10, adj)
    if not both:
        return 5000
    hits = [len(closed_out(adj, Q) & {2, 5, 8}) for Q in both]
    cnt2 = sum(1 for h in hits if h >= 2)
    return max(hits) * 100 + cnt2

w10_clean = None
for restart in range(100):
    adj = [set() for _ in range(10)]
    adj[4].update([2, 5, 8])
    for t in (2, 5, 8):
        adj[t].add(0)
    adj[1].update([6, 4, 2])
    adj[6].update([9, 4, 5])
    adj[9].update([1, 4, 8])
    adj[0].update([1, 3, 7, 6, 9])
    adj[3].update([4, 6])
    adj[7].update([4, 9])
    # Ensure {0, 4} is a QK (no arc between 0 and 4)
    for _ in range(rng.randint(0, 6)):
        u, v = rng.randrange(10), rng.randrange(10)
        if u == v or (u in (2,5,8) and v in (2,5,8)) or (u == 4 and v in (0,2,5,8)) or (u == 0 and v == 4):
            continue
        if v in adj[u]: adj[u].remove(v)
        else: adj[u].add(v)
    cur = badness_w10(adj)
    for step in range(300):
        if cur <= 100:
            break
        u, v = rng.randrange(10), rng.randrange(10)
        if u == v or (u in (2,5,8) and v in (2,5,8)) or (u == 4 and v in (0,2,5,8)) or (u == 0 and v == 4):
            continue
        if v in adj[u]:
            adj[u].remove(v)
            nb = badness_w10(adj)
            if nb <= cur or rng.random() < 0.03:
                cur = nb
            else:
                adj[u].add(v)
        else:
            adj[u].add(v)
            nb = badness_w10(adj)
            if nb <= cur or rng.random() < 0.03:
                cur = nb
            else:
                adj[u].remove(v)
    if cur <= 100:
        pure, both = get_L_pure_and_seed(10, adj)
        tb, mub, wb, lamb = solve_fsp_lp(10, adj, both)
        if tb is not None and tb < Fraction(1, 2):
            tplus, _, _, _ = solve_fsp_lp(10, adj, sorted(set(both) | {(0, 4)}))
            all10 = all_indep_qks(10, adj)
            tall, _, _, _ = solve_fsp_lp(10, adj, all10)
            if tb == Fraction(1, 3) and tplus >= Fraction(1, 2) and tall == Fraction(1, 1):
                w10_clean = [set(s) for s in adj]
                print(f"FOUND W10_PureSeed (restart {restart})! ori={is_oriented(10, adj)}")
                print(f"  t_pure={solve_fsp_lp(10, adj, pure)[0]}, t_both={tb}, t_plus_04={tplus}, t_all={tall}")
                print(f"  dual_w={wb}, lam={lamb}")
                print("  adj=", [(u, sorted(adj[u])) for u in range(10)])
                print("  has dominating kernel?", has_kernel(10, adj, set(range(10))))
                print("  is (1,2)-dicolorable?", is_12_dicol(10, adj))
                break

# 2. Test L-Force(u) and L-Kernel-Seed on W7_Pure, W10_PureSeed, D15_SC, and 300 random/adversarial SF digraphs!
def get_L_force(n, adj):
    radj = in_adj(n, adj)
    out = set()
    for u in range(n):
        B = {u} | adj[u] | radj[u]
        I, J, W, R = nif_peel(n, adj, B)
        for QR in induced_qks(n, adj, R):
            Q = {u} | I | set(QR)
            cov1 = closed_out(adj, Q)
            cov2 = set(cov1)
            for x in cov1:
                cov2 |= adj[x]
            Q |= (W - cov2)
            if is_indep_qk(n, adj, Q):
                out.add(tuple(sorted(Q)))
    return out

def get_L_all_3(n, adj):
    pure, both = get_L_pure_and_seed(n, adj)
    forced = get_L_force(n, adj)
    return sorted(set(both) | forced)

print("\n=== 2. Testing L-Pure + L-Seed-S_v + L-Force on key witnesses ===")
adj_w7 = [{1, 3}, {2, 3}, {0, 3}, {4, 5, 6}, {0}, {0}, {0}]
print("W7_Pure: L_all_3 t* =", solve_fsp_lp(7, adj_w7, get_L_all_3(7, adj_w7))[0])
if w10_clean:
    q10 = get_L_all_3(10, w10_clean)
    print("W10_PureSeed: L_all_3 t* =", solve_fsp_lp(10, w10_clean, q10)[0], "has (0,4)?", (0, 4) in q10)

n15, adj15 = make_D15_SC()
q15 = get_L_all_3(n15, adj15)
print("D15_SC: L_all_3 t* =", solve_fsp_lp(n15, adj15, q15)[0], f"(#qks={len(q15)}/56)")

# 3. Try to REFUTE L-Pure + L-Seed-S_v + L-Force by hill-climbing on n = 8, 9, 10!
print("\n=== 3. Stress-testing L-Pure + L-Seed-S_v + L-Force on 200 random + hill-climb (n=8,9,10) ===")
rand_fails = 0
for trial in range(200):
    n = rng.choice([7, 8, 9])
    p = rng.uniform(0.25, 0.55)
    adj = [{v for v in range(n) if v != u and rng.random() < p} for u in range(n)]
    if not (is_sf(n, adj) and is_sink_free(n, adj)):
        continue
    qs = get_L_all_3(n, adj)
    t, _, _, _ = solve_fsp_lp(n, adj, qs)
    if t is None or t < Fraction(1, 2):
        rand_fails += 1
        print(f"  RANDOM FAIL on n={n}: t*={t}")
        break
print(f"  Random 200 trials (n=7,8,9): fails={rand_fails}")

# Hill-climb specifically trying to make L_all_3 hit <= 1 of {2, 5, 8} on n=10!
hc_fail = None
for restart in range(40):
    adj = [set(s) for s in w10_clean] if w10_clean else [set() for _ in range(10)]
    if not w10_clean:
        break
    def bad3(a):
        if not (is_sf(10, a) and is_sink_free(10, a) and is_sc(10, a)):
            return 10000
        qs = get_L_all_3(10, a)
        if not qs:
            return 10000
        hits = [len(closed_out(a, Q) & {2, 5, 8}) for Q in qs]
        return max(hits) * 100 + sum(1 for h in hits if h >= 2)
    # perturb
    for _ in range(rng.randint(1, 5)):
        u, v = rng.randrange(10), rng.randrange(10)
        if u != v and not (u in (2,5,8) and v in (2,5,8)):
            if v in adj[u]: adj[u].remove(v)
            else: adj[u].add(v)
    cur = bad3(adj)
    for step in range(120):
        if cur <= 100:
            break
        u, v = rng.randrange(10), rng.randrange(10)
        if u == v or (u in (2,5,8) and v in (2,5,8)):
            continue
        if v in adj[u]:
            adj[u].remove(v)
            nb = bad3(adj)
            if nb <= cur or rng.random() < 0.03: cur = nb
            else: adj[u].add(v)
        else:
            adj[u].add(v)
            nb = bad3(adj)
            if nb <= cur or rng.random() < 0.03: cur = nb
            else: adj[u].remove(v)
    if cur <= 100:
        qs = get_L_all_3(10, adj)
        t3, _, w3, lam3 = solve_fsp_lp(10, adj, qs)
        if t3 is not None and t3 < Fraction(1, 2):
            tall, _, _, _ = solve_fsp_lp(10, adj, all_indep_qks(10, adj))
            print(f"  REFUTED L_all_3 on n=10 (restart {restart})! t_all_3={t3}, t_full={tall}, ori={is_oriented(10, adj)}")
            print(f"    dual_w={w3}, lam={lam3}")
            print("    adj=", [(u, sorted(adj[u])) for u in range(10)])
            hc_fail = adj
            break
if not hc_fail:
    print("  Hill-climb (40 restarts) found 0 refutations of L_all_3 on n=10.")
