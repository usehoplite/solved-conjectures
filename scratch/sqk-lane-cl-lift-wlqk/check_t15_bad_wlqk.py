#!/usr/bin/env python3
from fractions import Fraction
import sys
sys.path.insert(0, "scratch/sqk-lane-cl-lift-wlqk")
from test_bad_wlqk_exact import bad_wlqk_exact
from cl_lift_exact import cl_lift_exact_analysis, is_source_free, is_indom_free

adj15 = [29992,5925,9201,26502,11659,9432,29467,28739,20128,23729,22724,4335,8508,3842,14390]
w15_raw = [0.03945,0,0.07969,0.1424,0,0.1857,0.08732,0.06202,0,0.1534,0.01751,0.2137,0,0,0.01884]
ints = [int(round(x * 100000)) for x in w15_raw]
s = sum(ints)
w15 = [Fraction(v, s) for v in ints]

mv, vs = bad_wlqk_exact(15, adj15, w15)
print(f"T15 sf={is_source_free(15, adj15)} indom={is_indom_free(15, adj15)}")
print(f"min_x BadWLQK = {mv} ({float(mv):.6f})")
print(f"per x = {[str(v) for v in vs]}")
res = cl_lift_exact_analysis(15, adj15, w15)
print(f"CL_Max_Emin = {res['CL_Max_Emin']} ({float(res['CL_Max_Emin']):.6f})")
print(f"CL_Max_Emax = {res['CL_Max_Emax']} ({float(res['CL_Max_Emax']):.6f})")
print(f"CL_Max_Dmax = {res['CL_Max_Dmax']} ({float(res['CL_Max_Dmax']):.6f})")
