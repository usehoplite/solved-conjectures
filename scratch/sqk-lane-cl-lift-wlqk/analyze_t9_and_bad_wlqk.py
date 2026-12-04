#!/usr/bin/env python3
from fractions import Fraction
import sys
sys.path.insert(0, "scratch/sqk-lane-cl-lift-wlqk")
from cl_lift_exact import (
    cl_lift_exact_analysis, enumerate_qks, induced_subgraph,
    closed_out_mask, exact_simplex_min, is_source_free, is_indom_free, independence_number
)

def check_bad_wlqk(n, adj, w):
    """Check if for EVERY x, the Q' in Q(H_x) with w(N^+_H[L_x(Q')]) < 1/2 ALREADY support a WLQK distribution on H_x."""
    full = (1 << n) - 1
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_mask[v] |= (1 << u)
    all_bad_feasible = True
    per_x = []
    for x in range(n):
        hx = full & ~(adj[x] | (1 << x))
        k, sa, ov = induced_subgraph(n, adj, hx)
        if k == 0:
            per_x.append((x, False, 0, 0))
            all_bad_feasible = False
            continue
        qs = enumerate_qks(k, sa)
        bad_sc = []
        for sq in qs:
            oq = 0
            for i in range(k):
                if (sq >> i) & 1:
                    oq |= (1 << ov[i])
            hit = (oq & in_mask[x]) != 0
            lifted = oq if hit else (oq | (1 << x))
            lcov = closed_out_mask(adj, lifted)
            lv = sum(w[v] for v in range(n) if (lcov >> v) & 1)
            if lv < Fraction(1, 2):
                bad_sc.append(closed_out_mask(sa, sq))
        if not bad_sc:
            per_x.append((x, False, 0, len(qs)))
            all_bad_feasible = False
            continue
        mq = len(bad_sc)
        A_ge = [[Fraction(1) if ((bad_sc[q] >> i) & 1) else Fraction(0) for q in range(mq)] for i in range(k)]
        b_ge = [Fraction(1, 2)] * k
        A_eq = [[Fraction(1)] * mq]
        b_eq = [Fraction(1)]
        val, _ = exact_simplex_min([Fraction(0)] * mq, A_ge, b_ge, A_eq, b_eq)
        feas = (val is not None)
        per_x.append((x, feas, mq, len(qs)))
        if not feas:
            all_bad_feasible = False
    return all_bad_feasible, per_x

# 1. n=9 tournament
adj9 = [212,157,168,401,324,91,398,304,39]
w9_raw = [0.0000,0.1231,0.0000,0.0429,0.0000,0.1376,0.1634,0.2996,0.2332]
# Try clean simple rational weights near w9_raw: [0, 3, 0, 1, 0, 3, 4, 7, 6] / 24
w9_clean = [Fraction(v, 24) for v in [0, 3, 0, 1, 0, 3, 4, 7, 6]]
res9_c = cl_lift_exact_analysis(9, adj9, w9_clean)
print("=== n=9 Tournament (clean weights [0,3,0,1,0,3,4,7,6]/24) ===")
is_t9 = all((((adj9[u] >> v) & 1) + ((adj9[v] >> u) & 1) == 1) for u in range(9) for v in range(u+1, 9))
print(f"is_tournament={is_t9}, sf={is_source_free(9, adj9)}, indom={is_indom_free(9, adj9)}")
print(f"CL_Max_Emin = {res9_c['CL_Max_Emin']} ({float(res9_c['CL_Max_Emin']):.6f}) < 1/2? {res9_c['CL_Max_Emin'] < Fraction(1,2)}")
print(f"E_min per x = {[str(v) for v in res9_c['E_min']]}")
print(f"CL_Avg_Emin = {res9_c['CL_Avg_Emin']} ({float(res9_c['CL_Avg_Emin']):.6f})")
print(f"CL_Max_Emax = {res9_c['CL_Max_Emax']} ({float(res9_c['CL_Max_Emax']):.6f})")
print(f"CL_Max_Dmax = {res9_c['CL_Max_Dmax']} ({float(res9_c['CL_Max_Dmax']):.6f})")

# Strictly positive clean weights: [1, 300, 1, 100, 1, 300, 400, 700, 600] / 2403
w9_pos = [Fraction(v, 2403) for v in [1, 300, 1, 100, 1, 300, 400, 700, 600]]
res9_p = cl_lift_exact_analysis(9, adj9, w9_pos)
print(f"Strictly positive w>0: CL_Max_Emin = {res9_p['CL_Max_Emin']} ({float(res9_p['CL_Max_Emin']):.6f}) < 1/2? {res9_p['CL_Max_Emin'] < Fraction(1,2)}")

# Check bad-QK WLQK on n=9 tournament
ok_bad9, per_x9 = check_bad_wlqk(9, adj9, w9_clean)
print(f"n=9 all_bad_wlqk_feasible = {ok_bad9}")
for row in per_x9:
    print(" ", row)

# 2. Exact check for CL_Avg_Emax (n=6) and CL_Avg_Dmax (n=7)
print("\n=== n=6 CL_Avg_Emax ===")
adj6 = [42,49,34,6,13,25]
w6 = [Fraction(v, 10000) for v in [4021,3620,0,0,0,2359]]
res6 = cl_lift_exact_analysis(6, adj6, w6)
print(f"n=6 alpha={independence_number(6, adj6)} sf={is_source_free(6, adj6)} indom={is_indom_free(6, adj6)}")
print(f"CL_Avg_Emax = {res6['CL_Avg_Emax']} ({float(res6['CL_Avg_Emax']):.6f}) < 1/2? {res6['CL_Avg_Emax'] < Fraction(1,2)}")

print("\n=== n=7 CL_Avg_Dmax ===")
adj7 = [110,52,27,87,33,8,52]
w7 = [Fraction(v, 10000) for v in [1562,0,3259,4682,365,0,132]]
res7 = cl_lift_exact_analysis(7, adj7, w7)
print(f"n=7 alpha={independence_number(7, adj7)} sf={is_source_free(7, adj7)} indom={is_indom_free(7, adj7)}")
print(f"CL_Avg_Dmax = {res7['CL_Avg_Dmax']} ({float(res7['CL_Avg_Dmax']):.6f}) < 1/2? {res7['CL_Avg_Dmax'] < Fraction(1,2)}")
