#!/usr/bin/env python3
"""
Targeted Simulated Annealing / Hill-Climbing hunter to break (H1) small-only or (H2) all-pairs
Theorem 1.2 convex-hull FSP (both delete_Snew and keep_Snew, both standard and adversarial starve_x mu_R).
"""
import random, math
from hunt_allpairs_fsp import solve_fsp_lp_float, make_graph, random_sf_sinkfree
from adversarial_hunt_t2 import compute_profiles_adv

def is_sf_sinkfree(n, out_n, in_n):
    for i in range(n):
        if not out_n[i] or not in_n[i]:
            return False
    return True

def score_graph(n, out_n, in_n, lift_mode="delete_Snew", adv_mode="starve_x"):
    """Return (min_t_sm, min_t_all, best_tx)."""
    if adv_mode == "none":
        profs = compute_profiles_adv(n, out_n, in_n, lift_mode, "none")
        ok_all, t_all = solve_fsp_lp_float([p[0] for p in profs], [p[1] for p in profs], n)
        sm = [p for p in profs if p[1] <= n / 2.0 + 1e-9]
        ok_sm, t_sm = solve_fsp_lp_float([p[0] for p in sm], [p[1] for p in sm], n)
        return (t_sm if ok_sm else -1.0), (t_all if ok_all else -1.0), -1
    min_sm, min_all, best_tx = 9.0, 9.0, 0
    # Test a few candidate target vertices (or all vertices for n<=8)
    for tx in range(n):
        profs = compute_profiles_adv(n, out_n, in_n, lift_mode, "starve_x", target_x=tx)
        ok_all, t_all = solve_fsp_lp_float([p[0] for p in profs], [p[1] for p in profs], n)
        sm = [p for p in profs if p[1] <= n / 2.0 + 1e-9]
        ok_sm, t_sm = solve_fsp_lp_float([p[0] for p in sm], [p[1] for p in sm], n)
        ts = t_sm if ok_sm else -1.0
        ta = t_all if ok_all else -1.0
        if ts < min_sm:
            min_sm = ts
            best_tx = tx
        if ta < min_all:
            min_all = ta
    return min_sm, min_all, best_tx

def run_sa(n, lift_mode, adv_mode, target_hull="H1", restarts=20, steps=120, seed=1):
    rng = random.Random(seed)
    best_overall = (9.0, 9.0, -1, None)
    for r in range(restarts):
        ori = (r % 2 == 0)
        p = rng.uniform(0.2, 0.55)
        _, on, inn = random_sf_sinkfree(n, p, rng, oriented=ori)
        ts, ta, tx = score_graph(n, on, inn, lift_mode, adv_mode)
        cur_val = ts if target_hull == "H1" else ta
        if cur_val < best_overall[0]:
            best_overall = (cur_val, ta if target_hull == "H1" else ts, tx, [(u, v) for u in range(n) for v in sorted(on[u])])
        if cur_val < 0.5 - 1e-6:
            return best_overall
        for step in range(steps):
            # Try toggling a random arc
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u == v:
                continue
            had = (v in on[u])
            if had:
                if len(on[u]) <= 1 or len(inn[v]) <= 1:
                    continue
                on[u].remove(v); inn[v].remove(u)
            else:
                on[u].add(v); inn[v].add(u)
            ts2, ta2, tx2 = score_graph(n, on, inn, lift_mode, adv_mode)
            val2 = ts2 if target_hull == "H1" else ta2
            temp = 0.05 * (1.0 - step / steps) + 0.002
            if val2 <= cur_val or rng.random() < math.exp((cur_val - val2) / temp):
                cur_val = val2
                if val2 < best_overall[0]:
                    best_overall = (val2, ta2 if target_hull == "H1" else ts2, tx2, [(a, b) for a in range(n) for b in sorted(on[a])])
                if val2 < 0.5 - 1e-6:
                    return best_overall
            else:
                # revert
                if had:
                    on[u].add(v); inn[v].add(u)
                else:
                    on[u].remove(v); inn[v].remove(u)
    return best_overall

for lm in ("delete_Snew", "keep_Snew"):
    for am in ("none", "starve_x"):
        for nn in (6, 7, 8):
            res = run_sa(nn, lm, am, "H1", restarts=12, steps=80, seed=100 + nn)
            status = "BREAK!!" if res[0] < 0.5 - 1e-6 else "survived"
            print(f"SA [{lm:11s} | {am:8s} | n={nn}] H1_min={res[0]:.6f} (other={res[1]:.6f}, tx={res[2]}) -> {status}")
            if res[0] < 0.5 - 1e-6:
                print(f"   WITNESS (n={nn}): {res[3]}")
