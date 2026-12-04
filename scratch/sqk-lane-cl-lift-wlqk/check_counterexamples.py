#!/usr/bin/env python3
from fractions import Fraction
from cl_lift_exact import cl_lift_exact_analysis, is_source_free, is_indom_free, independence_number

def rat_w(ws, scale=10000):
    ints = [int(round(x * scale)) for x in ws]
    s = sum(ints)
    return [Fraction(v, s) for v in ints]

# 1. C_3[E_k, E_k, E_k] for k=1,2,3
print("=== 1. Exact p_x^* = 1 on C_3[E_k, E_k, E_k] ===")
for k in [1, 2, 3]:
    n = 3 * k
    adj = [0] * n
    for p in range(3):
        nxt = (p + 1) % 3
        for i in range(k):
            u = p * k + i
            for j in range(k):
                v = nxt * k + j
                adj[u] |= (1 << v)
    res = cl_lift_exact_analysis(n, adj)
    print(f"k={k} (n={n}, alpha={independence_number(n, adj)}, sf={is_source_free(n, adj)}, indom={is_indom_free(n, adj)}): min_p* = {res['min_p_star']}, p* = {res['p_star']}")

# 2. n=13 tournament CL_Max_Emin
print("\n=== 2. n=13 Tournament CL_Max_Emin ===")
adj13 = [1512,4249,3747,6372,6157,1618,5526,7216,702,1243,6426,4963,805]
w13_raw = [0.0678,0.0000,0.1592,0.1565,0.0805,0.0000,0.1065,0.0000,0.0000,0.1410,0.0823,0.1815,0.0248]
# Check tournament property
is_tourn = all((((adj13[u] >> v) & 1) + ((adj13[v] >> u) & 1) == 1) for u in range(13) for v in range(u+1, 13))
w13 = rat_w(w13_raw, 10000)
res13 = cl_lift_exact_analysis(13, adj13, w13)
print(f"is_tournament={is_tourn}, sf={is_source_free(13, adj13)}, indom={is_indom_free(13, adj13)}")
print(f"CL_Max_Emin = {res13['CL_Max_Emin']} ({float(res13['CL_Max_Emin']):.6f}) < 1/2? {res13['CL_Max_Emin'] < Fraction(1,2)}")
print(f"CL_Avg_Emin = {res13['CL_Avg_Emin']} ({float(res13['CL_Avg_Emin']):.6f})")
print(f"CL_Max_Emax = {res13['CL_Max_Emax']} ({float(res13['CL_Max_Emax']):.6f})")
print(f"CL_Max_Dmax = {res13['CL_Max_Dmax']} ({float(res13['CL_Max_Dmax']):.6f})")
# Strictly positive perturbation of w13
w13_pos_ints = [max(1, int(round(x * 100000))) for x in w13_raw]
s_pos = sum(w13_pos_ints)
w13_pos = [Fraction(v, s_pos) for v in w13_pos_ints]
res13_pos = cl_lift_exact_analysis(13, adj13, w13_pos)
print(f"Strictly positive w>0: CL_Max_Emin = {res13_pos['CL_Max_Emin']} ({float(res13_pos['CL_Max_Emin']):.6f}) < 1/2? {res13_pos['CL_Max_Emin'] < Fraction(1,2)}")

# 3. n=8 CL_Max_Dmin (sf=1, indom=1, alpha=3)
print("\n=== 3. n=8 CL_Max_Dmin (sf=1, indom=1, alpha=3) ===")
adj8 = [32,77,48,192,193,26,161,6]
w8_raw = [0.0275,0.1349,0.2082,0.0000,0.1985,0.0926,0.0972,0.2411]
w8_pos_ints = [max(1, int(round(x * 10000))) for x in w8_raw]
w8_pos = [Fraction(v, sum(w8_pos_ints)) for v in w8_pos_ints]
res8 = cl_lift_exact_analysis(8, adj8, w8_pos)
print(f"n=8 alpha={independence_number(8, adj8)} sf={is_source_free(8, adj8)} indom={is_indom_free(8, adj8)}")
print(f"CL_Max_Dmin (w>0) = {res8['CL_Max_Dmin']} ({float(res8['CL_Max_Dmin']):.6f}) < 1/2? {res8['CL_Max_Dmin'] < Fraction(1,2)}")
print(f"CL_Max_Emin (w>0) = {res8['CL_Max_Emin']} ({float(res8['CL_Max_Emin']):.6f})")

# 4. n=9 CL_Avg_Emin (sf=1, indom=1, w>0)
print("\n=== 4. n=9 CL_Avg_Emin (sf=1, indom=1, w>0) ===")
adj9 = [162,80,267,48,100,198,393,284,1]
w9_raw = [0.0039,0.1287,0.1992,0.0056,0.0046,0.2648,0.1829,0.2056,0.0046]
w9 = rat_w(w9_raw, 10000)
res9 = cl_lift_exact_analysis(9, adj9, w9)
print(f"n=9 alpha={independence_number(9, adj9)} sf={is_source_free(9, adj9)} indom={is_indom_free(9, adj9)}")
print(f"CL_Avg_Emin = {res9['CL_Avg_Emin']} ({float(res9['CL_Avg_Emin']):.6f}) < 1/2? {res9['CL_Avg_Emin'] < Fraction(1,2)}")
print(f"CL_Avg_Emax = {res9['CL_Avg_Emax']} ({float(res9['CL_Avg_Emax']):.6f})")
