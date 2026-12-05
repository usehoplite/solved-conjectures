from fractions import Fraction
import random
import sys
sys.path.append("scratch/sqk-lane-audit-l258-and-thm12-wcross-repair")
from explore_t3_fsp import (
    in_adj, pure_v_lift_dist, seed_Sv_lift_dist, solve_fsp_exact
)

def eval_combo(n, adj):
    radj = in_adj(n, adj)
    if not all(len(radj[u]) > 0 and len(adj[u]) > 0 for u in range(n)):
        return None
    p_ds = [pure_v_lift_dist(n, adj, radj, v) for v in range(n)]
    s_ds = [seed_Sv_lift_dist(n, adj, radj, v) for v in range(n)]
    return solve_fsp_exact(n, p_ds + s_ds)

base8 = [set(a) for a in [[1, 2, 7], [4, 6], [7], [0, 7], [2, 5, 7], [0, 7], [4, 7], [0, 3]]]
rng = random.Random(777)

for n in [9, 10]:
    best_t = Fraction(2)
    best_adj = None
    best_res = None
    for restart in range(25):
        adj = [set(a) for a in base8] + [set() for _ in range(n - 8)]
        # Connect new vertices similarly to vertex 2 or 5 (hub 4 -> new, new -> 7, etc.)
        for u in range(8, n):
            adj[4].add(u)
            adj[u].add(7)
            if rng.random() < 0.5:
                adj[u].add(0)
            if rng.random() < 0.5:
                adj[rng.randrange(8)].add(u)
        r = eval_combo(n, adj)
        if r is None: continue
        cur = r[0]
        if cur < best_t:
            best_t = cur; best_adj = [sorted(a) for a in adj]; best_res = r
        for step in range(45):
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v: continue
            had = v in adj[u]
            if had: adj[u].remove(v)
            else: adj[u].add(v)
            r2 = eval_combo(n, adj)
            if r2 is not None and r2[0] <= cur:
                cur = r2[0]
                if cur < best_t:
                    best_t = cur; best_adj = [sorted(a) for a in adj]; best_res = r2
                    if best_t < Fraction(1, 2):
                        break
            else:
                if had: adj[u].add(v)
                else: adj[u].remove(v)
        if best_t < Fraction(1, 2):
            break
    print(f"n={n}: best t*(L-Pure + Seed-S_v) = {best_t}")
    if best_res:
        print(f"  adj={best_adj}")
        print(f"  dual w={[str(x) for x in best_res[2]]}, lam={best_res[3]}")
