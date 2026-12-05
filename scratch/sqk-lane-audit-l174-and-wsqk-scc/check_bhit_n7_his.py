from fractions import Fraction
from test_bhit_lp import solve_bhit_lp, is_alpha_le_2, is_sc

# Check the n=7 unconstrained break graph BOTH without HIS and with HIS!
n = 7
arcs7 = [(0,4),(0,6),(1,2),(2,0),(2,3),(2,4),(3,1),(3,4),(3,5),(4,1),(4,2),(4,3),(5,1),(5,2),(5,4),(5,6),(6,4)]
out7 = [0]*n
for u, v in arcs7: out7[u] |= (1 << v)
print("n=7 witness: alpha<=2?", is_alpha_le_2(n, out7), "SC?", is_sc(n, out7))
th_no, wit_no = solve_bhit_lp(n, out7, require_his=False)
th_yes, wit_yes = solve_bhit_lp(n, out7, require_his=True)
print("  Without HIS: exact min B(I*)_hit =", th_no, "wit =", wit_no)
print("  With HIS:    exact min B(I*)_hit =", th_yes, "wit =", wit_yes)

# Also check the n=8 unconstrained break graph!
n8 = 8
arcs8 = [(0,1),(0,3),(1,2),(1,3),(1,5),(2,0),(2,3),(2,4),(3,4),(3,6),(4,1),(5,0),(5,4),(5,7),(6,0),(6,2),(6,7),(7,0)]
out8 = [0]*n8
for u, v in arcs8: out8[u] |= (1 << v)
print("n=8 witness: alpha<=2?", is_alpha_le_2(n8, out8), "SC?", is_sc(n8, out8))
th8_no, wit8_no = solve_bhit_lp(n8, out8, require_his=False)
th8_yes, wit8_yes = solve_bhit_lp(n8, out8, require_his=True)
print("  Without HIS: exact min B(I*)_hit =", th8_no, "wit =", wit8_no)
print("  With HIS:    exact min B(I*)_hit =", th8_yes, "wit =", wit8_yes)
