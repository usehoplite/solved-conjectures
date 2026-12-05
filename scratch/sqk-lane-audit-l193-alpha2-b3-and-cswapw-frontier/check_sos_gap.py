import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact

# Check if we can have alpha<=2 digraph H on V = {0, 1} U P_K with (0,1) non-adj,
# weights w > 0, such that:
#  (a) w(N^+[v]) < w(P)/2 for all v in V
#  (b) w(N^+[x]) < w(N^-[x]) for all x in P_K
#  (c) sum_{v in V} w(v) w(N^+[v]) < w(P)^2 / 2
# Notice: if (a) holds, then sum_v w(v) w(N^+[v]) < w(P)^2 / 2 AUTOMATICALLY!
# So the ONLY question is: can (a) and (b) hold simultaneously while w(N^+[{x,y}]) < w(P)/2 for all non-adj {x,y} != {0,1}?
# Wait: even simpler, can (a) hold for ALL v in V (singletons only) when P_K has non-adj pairs?
# Sure, in C_5! In C_5, (a) holds, and sum w(v) w(N^+[v]) = 10 < 12.5!
# What about (a) AND (b) together?

# Let's check C_5 with 0,2 non-adj (u1=0, u2=2), P_K = {1,3,4}:
# Try perturbing weights in C_5: w = [w0, w1, w2, w3, w4]
# Wait: in C_5, 0->1->2->3->4->0.
# N^+[1]={1,2}, N^-[1]={0,1}, so w(N^+[1]) < w(N^-[1]) <=> w2 < w0.
# N^+[3]={3,4}, N^-[3]={2,3}, so w4 < w2.
# N^+[4]={4,0}, N^-[4]={3,4}, so w0 < w3.
# N^+[0]={0,1}, N^+[2]={2,3}.
# Try w0=3, w1=1, w2=2, w3=4, w4=1! Total = 11, half = 5.5.
# Check (a):
# N^+[0]: w0+w1 = 4 < 5.5
# N^+[1]: w1+w2 = 3 < 5.5
# N^+[2]: w2+w3 = 6 > 5.5 (too big!)
# Let's solve LP for (a) and (b) on C_5:
# w0+w1 < S/2, w1+w2 < S/2, w2+w3 < S/2, w3+w4 < S/2, w4+w0 < S/2
# w2 < w0, w4 < w2, w0 < w3  =>  w4 < w2 < w0 < w3.
# Wait: w0 + w3 > w2 + w4? Let's test with LP!
def test_ab_feasible(n, adj, forb_set):
    # Find w >= 0, sum w = 1, maximizing eps s.t.
    # for all v: w(N^+[v]) + eps <= 1/2
    # for all x >= 2: w(N^+[x]) - w(N^-[x]) + eps <= 0
    # (optional) for all non-adj {a,b} not in forb_set: w(N^+[{a,b}]) + eps <= 1/2
    for with_pairs in [False, True]:
        c = [0]*n + [1]
        A_ub = []
        b_ub = []
        # sum w = 1 => sum w <= 1 and -sum w <= -1
        A_ub.append([1]*n + [0]); b_ub.append(1)
        A_ub.append([-1]*n + [0]); b_ub.append(-1)
        for v in range(n):
            row = [0]*n + [1]
            cov = (1 << v) | adj[v]
            for j in range(n):
                if (cov >> j) & 1: row[j] = 1
            A_ub.append(row); b_ub.append(Fraction(1, 2))
        for x in range(2, n):
            row = [0]*n + [1]
            for j in range(n):
                if (adj[x] >> j) & 1: row[j] += 1
                if (adj[j] >> x) & 1: row[j] -= 1
            A_ub.append(row); b_ub.append(0)
        if with_pairs:
            for i in range(n):
                for j in range(i+1, n):
                    if ((adj[i] >> j) & 1) or ((adj[j] >> i) & 1): continue
                    if (i, j) in forb_set: continue
                    row = [0]*n + [1]
                    cov = (1 << i) | (1 << j) | adj[i] | adj[j]
                    for u in range(n):
                        if (cov >> u) & 1: row[u] = 1
                    A_ub.append(row); b_ub.append(Fraction(1, 2))
        st, val, x = solve_lp_exact(c, A_ub, b_ub)
        print(f"  with_pairs={with_pairs}: status={st}, eps={val}, w={x[:n] if x else None}")

# C_5: 0->1->2->3->4->0, forbidden pair (0,2) -> relabel so forbidden is (0,1):
# 0->2->1->3->4->0
adj_c5 = [1<<2, 1<<3, 1<<1, 1<<4, 1<<0]
print("C_5 with forbidden (0,1):")
test_ab_feasible(5, adj_c5, {(0, 1)})
