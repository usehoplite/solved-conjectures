#!/usr/bin/env python3
"""Exact Fraction certification of W6_H2 (n=6) and W7_ori_H2 (n=7, strictly oriented)."""
from fractions import Fraction
from inspect_and_hunt_h1_h2 import (
    make_graph, solve_fsp_lp_exact, compute_profiles_exact
)

w6_arcs = [(0, 1), (1, 4), (2, 0), (2, 1), (2, 5), (3, 2), (3, 4), (4, 2), (4, 3), (5, 0), (5, 4)]
w7_ori_arcs = [(0, 2), (0, 4), (0, 5), (1, 0), (1, 5), (1, 6), (2, 1), (2, 3), (3, 0), (3, 1), (3, 4), (4, 2), (5, 3), (5, 4), (5, 6), (6, 2)]

for name, n, arcs, tx in [
    ("W6_H2", 6, w6_arcs, 1),
    ("W7_ori_H2", 7, w7_ori_arcs, 2),
]:
    _, on, inn = make_graph(n, arcs)
    is_ori = all(u not in on[v] for u in range(n) for v in on[u])
    assert all(len(on[u]) >= 1 and len(inn[u]) >= 1 for u in range(n))
    print(f"\n=== {name} (n={n}, oriented={is_ori}, target_x={tx}) ===")
    for lm in ("delete_Snew", "keep_Snew"):
        for adv_lbl, t_arg in [("std_muR", None), (f"adv_tx={tx}", tx)]:
            profs = compute_profiles_exact(n, on, inn, lm, target_x=t_arg)
            ok_all, t_all, _, dw_all, dl_all = solve_fsp_lp_exact([p[0] for p in profs], [p[1] for p in profs], n)
            sm = [p for p in profs if p[1] <= Fraction(n, 2)]
            ok_sm, t_sm, _, dw_sm, dl_sm = solve_fsp_lp_exact([p[0] for p in sm], [p[1] for p in sm], n)
            print(f"  {lm:11s} | {adv_lbl:8s} -> H1_sm t*={t_sm} | H2_all t*={t_all} (dual_w={[str(x) for x in dw_all]}, lam={dl_all})")
            if t_all < Fraction(1, 2):
                for cov, esz, lbl in profs:
                    val = sum(dw_all[x] * cov[x] for x in range(n)) - dl_all * esz
                    print(f"      {lbl}: E|Q|={esz}, cov={[str(c) for c in cov]}, w.cov - lam*E|Q| = {val} (rhs={t_all - dl_all*Fraction(n,2)})")
