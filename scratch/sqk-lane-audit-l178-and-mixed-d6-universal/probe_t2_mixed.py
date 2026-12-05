from fractions import Fraction

# 1. Check Delta=7, W1=empty: what can we prove for d+(v) = 5, 6, 7?
print("=== PART 1: Delta=7, W1=empty (delta+ >= 5 already proved!) ===")
# If d+(v) = 5:
#   2|S_init(v)| <= sum_{w in N+(v)} d+(w) <= 35 => |S_init(v)| <= 17.
#   Sharpened Thm 1: |S_init(v)| >= 2 * max_{s in S_init(v)} d+(s) + 5.
#   - If max d+(s) == 7 => |S_init(v)| >= 19 > 17 (IMPOSSIBLE).
#   - If max d+(s) == 6 => |S_init(v)| == 17, so sum d+(w) in {34, 35}, slack <= 1!
#   - If max d+(s) == 5 => |S_init(v)| in {15, 16, 17}, slack <= 5.
# Check: if d+(v) = 5 and |S_init(v)| = 17 (so max d+(s) <= 6, sum d+(w) >= 34):
#   At least 4 of the 5 vertices w in N+(v) have d+(w) = 7, and at most 1 arc out of N+(v) is wasted!
#   So at least 3 vertices w in N+(v) have d+(w) = 7 AND 0 wasted arcs (N+(w) <= S_init(v))!
#   For such a w: every s in N+(w) has d+(s) <= 6!
#   Arc budget at w: 2|S_init(w)| <= sum_{s in N+(w)} d+(s) <= 7*6 = 42 => |S_init(w)| <= 21. (Not a contradiction yet.)

# Check Global Slack for 7-out-regular (delta+ = Delta+ = 7, W1 = empty):
# Let A = {x : d-(x) = 2}, B_low = {x : 3 <= d-(x) <= 13}, B_high = {x : d-(x) >= 14}.
# For x in B_high: x can NEVER be in S_init(v) (since d-(x) - 2 >= 12 > 11 >= sigma(v)),
# so C(x) = sum_{w in N-(x)} d-(w).
# For x in B_low: C(x) >= ((d-(x)-2)/d-(x)) * sum_{w in N-(x)} d-(w).
# Wait: check if a 7-out-regular digraph with W1=empty can have sum sigma(v) <= 11n!
# Let alpha = |A|/n. Then sum_{x in B} d-(x) = (7 - 2*alpha)*n.
# Minimum of sum_{x in B} ((d-(x)-2)/d-(x)) * sum_{w in N-(x)} d-(w):
# Wait: e(B, B) >= 7|B| - 2|A| = (7 - 9*alpha)*n if alpha < 7/9.
# Each arc (w -> x) in e(B, B) has d-(w) >= 3 (gain >= +1 over 2) and weight (d-(x)-2)/d-(x) >= 1/3!
# Let's minimize lower bound over alpha in [0, 1] and d_B = avg in-degree of B:
best_lb = Fraction(100, 1)
best_params = None
for alpha_num in range(0, 100):
    alpha = Fraction(alpha_num, 100)
    if alpha == 1:
        continue
    b_frac = 1 - alpha
    avg_dB = (7 - 2 * alpha) / b_frac
    # Base lower bound: 2 * (7 - 2*alpha - 2*b_frac) = 10
    # Extra from e(B,B) >= max(0, 7 - 9*alpha), each has d-(w) >= 3 (so +1 over 2) * min_w (d-2)/d >= 1/3
    extra_BB = max(Fraction(0), 7 - 9 * alpha) * Fraction(1, 3)
    # If avg_dB >= 14 (say all in B_high), extra is 4 * b_frac
    extra_high = 4 * b_frac if avg_dB >= 14 else Fraction(0)
    lb = 10 + extra_BB + extra_high
    if lb < best_lb:
        best_lb = lb
        best_params = (alpha, avg_dB, extra_BB, extra_high)
print(f"7-out-reg naive global slack LB: {float(best_lb):.4f} ({best_lb}) vs UB 11 at {best_params}")

# 2. Analyze mixed Delta+ <= 6 local constraints!
print("\n=== PART 2: Mixed Delta+ <= 6 Local Constraints (delta+ >= 2) ===")
# For any vertex v with d+(v) = d in {2,3,4,5,6}:
# Let S1 = |S_init(v) cap W1|, S2 = |S_init(v) cap W>=2|, S = S1 + S2.
# Budget: S1 + 2*S2 <= sum_{w in N+(v)} d+(w) <= 6*d.
# Sharpened Thm 1: S >= 2 * max_{s in S_init(v)} d+(s) + 5 >= 9.
# Thm 3.B: S - |U(v)| >= d + 3 => |U(v)| <= S - d - 3.
# Disjoint-Leaf Expansion (Thm 2 at alpha = 1_{W1}):
#   |S_init(v) cap Z0| >= d + 3 - 1[v in W1] >= d + 2.
for d in range(2, 7):
    min_S1 = None
    max_S = 6 * d
    # S = S1 + S2 >= 9, S1 + 2*S2 <= 6*d => S2 <= 6*d - S => S1 = 2*S - (S1 + 2*S2) >= 2*9 - 6*d = 18 - 6*d
    min_S1_for_S9 = max(0, 18 - 6 * d)
    print(f"d+(v)={d}: budget<= {6*d:2d}, S>=9 (or 11 if max d+(s)>=3), min S1(at S=9)={min_S1_for_S9}, Thm3B: S-|U|>={d+3}, DLE: |S cap Z0|>={d+2} ({d+3} if v in W>=2)")

# Wait! Check a vertex v with d+(v) = 2 in mixed Delta+ <= 6!
print("\n=== PART 3: Detailed d+(v) = 2 check at Delta+ <= 6 ===")
# N+(v) = {w1, w2}, d+(w1) <= 6, d+(w2) <= 6, budget <= 12.
# S = S1 + S2 >= 9, S1 + 2*S2 <= 12 => S2 <= 12 - S <= 3, S1 = ell(w1) + ell(w2) >= 2*S - 12 >= 6.
# Also by L173 Thm B (Z*-free): d+(v) = 2 => |U(v)| >= 2!
#Wait: check if |U(v)| >= 2 + Thm 3.B gives S >= 2 + 3 + 2 = 7 (already <= 9).
# Wait: if |U(v)| = u, then S >= max(9, 5 + u) and S1 >= 2*S - 12!
# AND EVERY s in L(w1) has N+(s) <= {v, w2} U U(v) (size 2 + u) and d+(s) >= 2!
# By Lemma B1, {N+(s) : s in L(w1)} is a Sperner family of subsets of {v, w2} U U(v) of size >= 2!
# Wait: if d+(s) >= 3 for ANY s in S_init(v), then S >= 11 => S1 >= 10 => max(ell(w1), ell(w2)) >= 5!
from math import comb
for max_ds in [2, 3]:
    S_lb = 2 * max_ds + 5
    print(f"  If max_{{s in S(v)}} d+(s) = {max_ds} (so S >= {S_lb}):")
    for S in range(S_lb, 13):
        S1_lb = 2 * S - 12
        u_ub = S - 5
        # Max Sperner antichain of subsets of size in [2, max_ds] from ground set of size (2 + u_ub):
        # Wait: if max_ds == 2, all subsets have size exactly 2, so max antichain is comb(2 + u_ub, 2)!
        # If max_ds == 3, subsets have size 2 or 3, max Sperner antichain on m=2+u_ub elements is comb(m, m//2) (or restricted to sizes 2,3).
        m = 2 + u_ub
        max_ac = comb(m, 2) if max_ds == 2 else max(comb(m, 2), comb(m, 3))
        # Since ell(w1) + ell(w2) >= S1_lb, we need 2 * min(6, max_ac) >= S1_lb!
        feasible = (2 * min(6, max_ac) >= S1_lb)
        print(f"    S={S:2d}: S1>={S1_lb:2d}, |U|<={u_ub}, max_AC(m={m})={max_ac:2d}, feasible={feasible}")
