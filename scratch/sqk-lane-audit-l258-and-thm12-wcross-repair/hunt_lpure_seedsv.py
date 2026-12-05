from fractions import Fraction
import random
import sys
sys.path.append("scratch/sqk-lane-audit-l258-and-thm12-wcross-repair")
from explore_t3_fsp import (
    in_adj, is_indep_qk, all_indep_qks, qk_to_dist, nif_peel,
    solve_fsp_exact, get_fsp_dist_on_sub, pure_v_lift_dist, seed_Sv_lift_dist
)

def test_lpure_seedsv(n, adj):
    radj = in_adj(n, adj)
    if not all(len(radj[u]) > 0 and len(adj[u]) > 0 for u in range(n)):
        return None
    p_ds = [pure_v_lift_dist(n, adj, radj, v) for v in range(n)]
    s_ds = [seed_Sv_lift_dist(n, adj, radj, v) for v in range(n)]
    r_p = solve_fsp_exact(n, p_ds)
    r_ps = solve_fsp_exact(n, p_ds + s_ds)
    return r_p, r_ps

rng = random.Random(260260)

# 1. Test 500 diverse graphs (cycles, blowups, condensations, random sparse/dense, oriented/general, n=4..8)
min_t_pure = Fraction(2)
min_t_combo = Fraction(2)
pure_fail_cnt = 0
combo_fail_cnt = 0
worst_combo = None

for trial in range(400):
    n = rng.randint(5, 8)
    ori = (trial % 2 == 0)
    adj = [set() for _ in range(n)]
    mode = trial % 4
    if mode == 0:
        # cycle + random
        for i in range(n): adj[i].add((i + 1) % n)
        p = rng.uniform(0.05, 0.35)
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    if ori and u in adj[v]: continue
                    adj[u].add(v)
    elif mode == 1:
        # W7_Pure-like: 3-cycle + hub + independent layer
        adj[0].add(1); adj[1].add(2); adj[2].add(0)
        for i in range(3): adj[i].add(3)
        for x in range(4, n):
            adj[3].add(x)
            adj[x].add(rng.randrange(3))
        # add a few random arcs
        for _ in range(rng.randint(0, 4)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v and (not ori or u not in adj[v]):
                adj[u].add(v)
    elif mode == 2:
        # Two SCCs (source SCC C_3 -> sink SCC)
        adj[0].add(1); adj[1].add(2); adj[2].add(0)
        for i in range(3, n):
            adj[i].add(3 + (i - 3 + 1) % (n - 3))
        for _ in range(rng.randint(1, n)):
            u = rng.randrange(3)
            v = rng.randrange(3, n)
            adj[u].add(v)
        for _ in range(rng.randint(0, 3)):
            u, v = rng.randrange(3, n), rng.randrange(3, n)
            if u != v and (not ori or u not in adj[v]):
                adj[u].add(v)
    else:
        # random functional + extra
        for u in range(n):
            v = (u + rng.randint(1, n - 1)) % n
            adj[u].add(v)
        radj = in_adj(n, adj)
        for u in range(n):
            if not radj[u]:
                v = (u + rng.randint(1, n - 1)) % n
                if not (ori and u in adj[v]):
                    adj[v].add(u)
        for _ in range(rng.randint(0, n)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v and (not ori or u not in adj[v]):
                adj[u].add(v)
    res = test_lpure_seedsv(n, adj)
    if res is None: continue
    rp, rps = res
    if rp is None or rp[0] < Fraction(1, 2):
        pure_fail_cnt += 1
    if rp is not None and rp[0] < min_t_pure:
        min_t_pure = rp[0]
    if rps is None or rps[0] < Fraction(1, 2):
        combo_fail_cnt += 1
    if rps is not None and rps[0] < min_t_combo:
        min_t_combo = rps[0]
        worst_combo = (n, [sorted(a) for a in adj], rps[0], rps[2], rps[3])

print(f"400 diverse sink-free SF digraphs (n=5..8):")
print(f"  L-Pure: fails={pure_fail_cnt}, min t*={min_t_pure}")
print(f"  L-Pure + Seed-S_v: fails={combo_fail_cnt}, min t*={min_t_combo}")
if worst_combo:
    print(f"  Worst L-Pure+Seed-S_v: n={worst_combo[0]}, t*={worst_combo[2]}, lam={worst_combo[4]}, w={[str(x) for x in worst_combo[3]]}")
    print(f"    adj={worst_combo[1]}")

# 2. Hill-climb specifically to minimize t* of L-Pure + Seed-S_v on n=6, 7, 8!
print("\n=== Hill-climbing to break L-Pure + Seed-S_v (n=6, 7, 8) ===")
for n in [6, 7, 8]:
    best_t = Fraction(2)
    best_info = None
    for restart in range(25):
        adj = [set() for _ in range(n)]
        for i in range(n): adj[i].add((i + 1) % n)
        for _ in range(rng.randint(1, n)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v and u not in adj[v]: adj[u].add(v)
        res = test_lpure_seedsv(n, adj)
        if res is None: continue
        cur = res[1][0]
        if cur < best_t:
            best_t = cur
            best_info = ([sorted(a) for a in adj], res[1])
        for step in range(40):
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v: continue
            had = v in adj[u]
            if had: adj[u].remove(v)
            else: adj[u].add(v)
            r2 = test_lpure_seedsv(n, adj)
            if r2 is not None and r2[1][0] <= cur:
                cur = r2[1][0]
                if cur < best_t:
                    best_t = cur
                    best_info = ([sorted(a) for a in adj], r2[1])
            else:
                if had: adj[u].add(v)
                else: adj[u].remove(v)
    print(f"  n={n}: min t*(L-Pure + Seed-S_v) = {best_t}")
    if best_t < Fraction(1, 2):
        print(f"    COUNTEREXAMPLE FOUND! adj={best_info[0]}, dual w={[str(x) for x in best_info[1][2]]}, lam={best_info[1][3]}")
