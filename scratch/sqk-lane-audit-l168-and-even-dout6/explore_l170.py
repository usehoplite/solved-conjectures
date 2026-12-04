from fractions import Fraction
from itertools import combinations, product
import math

print("=== 1. EXACT SPERNER CHECK FOR LANE 168 THM 3.A (EVEN n, d+(v)=1) ===")
# Ground set X = U(v) u {v}, |U(v)| = k, |X| = k+1.
# Even without excluding {v}: max antichain on k+1 elements is C(k+1, (k+1)//2).
# With excluding empty and {v}: compute exact max antichain for k=0..4.
def max_antichain_exact(k, forbid_singleton_v=True):
    # Elements 0..k where 0 is v, 1..k are U(v)
    subsets = []
    for r in range(1, k + 2):
        for comb in combinations(range(k + 1), r):
            s = frozenset(comb)
            if forbid_singleton_v and s == frozenset({0}):
                continue
            subsets.append(s)
    # Use Dilworth / max independent set in comparability graph (for k<=4, |subsets|<=31)
    # Wait: for k<=3, |subsets|<=15, exact branch-and-bound is instant.
    n = len(subsets)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if subsets[i] <= subsets[j] or subsets[j] <= subsets[i]:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    best = 0
    def dfs(avail, sz):
        nonlocal best
        if sz + avail.bit_count() <= best:
            return
        if avail == 0:
            best = sz
            return
        lsb = avail & -avail
        i = lsb.bit_length() - 1
        dfs(avail & ~lsb & ~adj[i], sz + 1)
        dfs(avail & ~lsb, sz)
    dfs((1 << n) - 1, 0)
    return best

for k in range(4):
    ac_forbid = max_antichain_exact(k, True)
    ac_allow = max_antichain_exact(k, False)
    sperner = math.comb(k + 1, (k + 1) // 2)
    req_even = k + 4
    req_odd = k + 3
    print(f"k={k}: Sperner={sperner}, ac(no {{v}})={ac_forbid}, ac(allow {{v}})={ac_allow} | even req={req_even} (fail={ac_allow < req_even}), odd req={req_odd}")

print("\n=== 2. EVEN-n ORIENTED d+(v)=2 WITH Delta+<=6 (delta+>=2) SPERNER ANALYSIS ===")
# For d+(v)=2, N+(v)={w1, w2}, |U(v)|=k.
# S_init(v) = A1 u A2 u B:
#   A1: N-(u)={w1}, N+(u) subset U u {v, w2}, |N+(u)|>=2
#   A2: N-(u)={w2}, N+(u) subset U u {v, w1}, |N+(u)|>=2
#   B : N-(u)={w1,w2}, N+(u) subset U u {v}, |N+(u)|>=2
# Constraints: a1+b <= 6, a2+b <= 6, a1+a2+b >= k+5.
def max_antichain_minsize(m, min_sz=2):
    # Max antichain of subsets of [m] of size >= min_sz
    # By LYM inequality, for m>=2 and min_sz<=ceil(m/2), it's C(m, m//2);
    # for m=2, min_sz=2 -> 1; for m=3, min_sz=2 -> 3; for m=4, min_sz=2 -> 6.
    if m < min_sz:
        return 0
    if min_sz <= (m + 1) // 2:
        return math.comb(m, m // 2)
    return math.comb(m, min_sz)

for k in range(0, 8):
    max_a1 = max_antichain_minsize(k + 2, 2)
    max_a2 = max_antichain_minsize(k + 2, 2)
    max_b = max_antichain_minsize(k + 1, 2)
    # Also a1+b <= 6, a2+b <= 6 => max(a1+a2+b) subject to a1<=max_a1, a2<=max_a2, b<=max_b, a1+b<=6, a2+b<=6
    best_s = -1
    best_cfg = None
    for b in range(min(max_b, 6) + 1):
        a1 = min(max_a1, 6 - b)
        a2 = min(max_a2, 6 - b)
        if a1 + a2 + b > best_s:
            best_s = a1 + a2 + b
            best_cfg = (a1, a2, b)
    req = k + 5
    print(f"d+(v)=2, k={k}: max(a1,a2,b)=({max_a1},{max_a2},{max_b}), max|S_init|={best_s} {best_cfg}, req={req}, feasible={best_s >= req}")

print("\n=== 3. EVEN-n ORIENTED Delta+<=6 GENERAL d+(v) in {2..6}: MAX |S_init(v)| BOUND ===")
# For d+(v) = d, |S_init(v)| >= d + 3 + |U(v)| >= d + 3 (and >= 6 for d=2).
# Wait: EVERY u in S_init(v) has N-(u) subset N+(v) (nonempty), so u is an out-neighbor of at least one w in N+(v)!
# Therefore: |S_init(v)| <= sum_{w in N+(v)} d+(w) - (internal arcs in N+(v)) - (double counted in B)!
# Wait: even simpler! Every arc w -> u with w in N+(v) and u in S_init(v) has u in N+(w).
# Let s_k(v) = #{u in S_init(v) : d-(u) = k}.
# Then sum_{k>=1} k * s_k(v) <= sum_{w in N+(v)} d+(w) <= 6 * d+(v)!
for d in range(2, 7):
    req_s = max(6, d + 3) if d == 2 else d + 3
    print(f"d+(v)={d}: req |S_init(v)| >= {req_s}, max sum d+(w) = {6*d}")
