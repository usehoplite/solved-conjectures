#!/usr/bin/env python3
from fractions import Fraction
import sys
sys.path.insert(0, "scratch/sqk-lane-cl-lift-wlqk")
from test_bad_wlqk_exact import bad_wlqk_exact
from cl_lift_exact import cl_lift_exact_analysis, is_source_free, is_indom_free

adj15 = [5438,5924,29680,26262,7586,13768,25499,8707,2696,23601,14788,239,27080,19219,3507]
w15_raw = [0.04329,0.00000,0.14374,0.12468,0.00000,0.17172,0.07369,0.04839,0.00000,0.16120,0.01469,0.21861,0.00000,0.00000,0.00000]
# Strictly positive perturbation: replace 0 with 1 out of 100000
ints_pos = [max(1, int(round(x * 100000))) for x in w15_raw]
s_pos = sum(ints_pos)
w15_pos = [Fraction(v, s_pos) for v in ints_pos]

is_t = all((((adj15[u] >> v) & 1) + ((adj15[v] >> u) & 1) == 1) for u in range(15) for v in range(u+1, 15))
mv, vs = bad_wlqk_exact(15, adj15, w15_pos)
print(f"T15* is_tournament={is_t}, sf={is_source_free(15, adj15)}, indom={is_indom_free(15, adj15)}, w>0={all(v > 0 for v in w15_pos)}")
print(f"min_x BadWLQK(T15*, w>0) = {mv} ({float(mv):.6f}) >= 1/2? {mv >= Fraction(1,2)}")
print(f"per x = {[str(v) for v in vs]}")

res = cl_lift_exact_analysis(15, adj15, w15_pos)
print(f"CL_Max_Emin = {res['CL_Max_Emin']} ({float(res['CL_Max_Emin']):.6f}) < 1/2? {res['CL_Max_Emin'] < Fraction(1,2)}")
print(f"CL_Avg_Emin = {res['CL_Avg_Emin']} ({float(res['CL_Avg_Emin']):.6f}) < 1/2? {res['CL_Avg_Emin'] < Fraction(1,2)}")
print(f"CL_Max_Dmin = {res['CL_Max_Dmin']} ({float(res['CL_Max_Dmin']):.6f}) < 1/2? {res['CL_Max_Dmin'] < Fraction(1,2)}")
print(f"CL_Max_Emax = {res['CL_Max_Emax']} ({float(res['CL_Max_Emax']):.6f})")
print(f"CL_Max_Dmax = {res['CL_Max_Dmax']} ({float(res['CL_Max_Dmax']):.6f})")

# Also check T9 with strictly positive clean weights [1, 600, 1, 200, 1, 700, 800, 1500, 1200] / 5003
adj9 = [212,157,168,401,324,91,398,304,39]
w9_pos = [Fraction(v, 5003) for v in [1, 600, 1, 200, 1, 700, 800, 1500, 1200]]
res9 = cl_lift_exact_analysis(9, adj9, w9_pos)
print(f"\nT9 (w>0) CL_Max_Emin = {res9['CL_Max_Emin']} ({float(res9['CL_Max_Emin']):.6f}) < 1/2? {res9['CL_Max_Emin'] < Fraction(1,2)}")
print(f"T9 (w>0) CL_Avg_Emin = {res9['CL_Avg_Emin']} ({float(res9['CL_Avg_Emin']):.6f}) < 1/2? {res9['CL_Avg_Emin'] < Fraction(1,2)}")
