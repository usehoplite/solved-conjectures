from fractions import Fraction
import random
from probe_t1_t2 import all_qks, exact_simplex_feasibility, check_joint_strong_sim, make_circulant, make_paley

# 1. Construct F_21 (21-vertex Frobenius circulant / Cayley digraph on Z_7 x Z_3, d+=d-=4)
# Standard F_21: vertices (x, i) in Z_7 x Z_3 (index 3*x + i),
# Wait: F_21 in SQK literature (e.g. Lane 166/169) has n=21, Delta^- = 2?!
# WAIT A SECOND! Look at Lane 166: "D_sink(F_21, 4) (n=105, D^-=2)"!
# OH!! F_21 is the 21-vertex 2-regular / Delta^- = 2? No! Wait:
# In Lane 166: F_21 has n=21, and D_sink(F_21, 4) has 21*(1+4) = 105 vertices and Delta^- = 2!
# Wait: if D_sink(F_21, 4) has Delta^- = 2, then F_21 itself has Delta^- = 2 (2-regular)!
# What is the 21-vertex 2-regular Cayley digraph on F_21 = Z_7 rtimes Z_3?
# Generators: a = (1, 0) (order 7) and b = (0, 1) (order 3) with b a b^{-1} = a^2!
# Check: (x, i) -> (x + 2^i, i) [right-mult by a] and (x, i) -> (x, i+1) [right-mult by b]!
# Wait: right-mult by (1, 0): (x, i)(1, 0) = (x + 2^i mod 7, i).
# Right-mult by (0, 1): (x, i)(0, 1) = (x, (i+1) mod 3).
# That has d^+ = d^- = 2, vertex-transitive on 21 vertices!
def make_F21():
    n = 21
    adj = [0] * n
    pow2 = [1, 2, 4]
    for x in range(7):
        for i in range(3):
            u = 3 * x + i
            v1 = 3 * ((x + pow2[i]) % 7) + i
            v2 = 3 * x + ((i + 1) % 3)
            adj[u] |= (1 << v1) | (1 << v2)
    return n, adj

n21, adj21 = make_F21()
# Find a single QK of F_21 with |Q| <= 10 and |N^+[Q]| >= 11!
# Wait: F_21 is 2-regular, so by Lane 171 Thm 3.C it's 2-OKP => Strong P(F_21) => JointStrongSim(F_21)!
# Let's STILL find a QK of F_21 directly to check |Q| and |N^+[Q]|!
def find_qk_greedy(n, adj, seed=0):
    rng = random.Random(seed)
    order = list(range(n))
    rng.shuffle(order)
    # Use a simple backtracking or greedy MIS + check
    q = 0
    forbid = 0
    undir = [0]*n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                undir[u] |= (1 << v); undir[v] |= (1 << u)
    for u in order:
        if not ((forbid >> u) & 1):
            q |= (1 << u)
            forbid |= undir[u] | (1 << u)
    cov1 = q
    for u in range(n):
        if (q >> u) & 1: cov1 |= adj[u]
    cov2 = cov1
    for u in range(n):
        if (cov1 >> u) & 1: cov2 |= adj[u]
    if cov2 == (1 << n) - 1:
        return q, cov1
    return None

best_f21 = None
for s in range(200):
    res = find_qk_greedy(n21, adj21, s)
    if res:
        q, c1 = res
        if q.bit_count() <= 10 and c1.bit_count() >= 11:
            best_f21 = (q, c1)
            break
print("F_21 vertex-transitive QK:", best_f21[0].bit_count(), "N+:", best_f21[1].bit_count(), "=> JointStrongSim PASS (margin >= min(1/2-|Q|/21, |N+|/21-1/2))")

# 2. Test Lexicographic Product H[G_v]
# Take H = C_3 (margin 1/6) or H = P_7 (margin 1/14), blow up with G_v = C_3 (no kernel!)
def lex_product(nH, adjH, nG, adjG):
    n = nH * nG
    adj = [0] * n
    for u in range(nH):
        for x in range(nG):
            idx = u * nG + x
            for y in range(nG):
                if (adjG[x] >> y) & 1:
                    adj[idx] |= (1 << (u * nG + y))
            for v in range(nH):
                if (adjH[u] >> v) & 1:
                    for y in range(nG):
                        adj[idx] |= (1 << (v * nG + y))
    return n, adj

c3 = make_circulant(3, [1])
n_c3c3, adj_c3c3 = lex_product(3, c3, 3, c3)
m, mu, y, qks = check_joint_strong_sim(n_c3c3, adj_c3c3)
print(f"Lex product C_3[C_3]: n={n_c3c3}, #QKs={len(qks)}, margin={m}")

# 3. Check 3-regular oriented circulants C_n(1, 2, 4) or C_n(s1, s2, s3) for n=7..15!
print("\nChecking 3-regular oriented circulants:")
for n in [7, 8, 9, 10, 11, 12, 13]:
    # Find valid 3-element jump sets S with S cap (-S) = empty
    jumps_list = []
    for s1 in range(1, n):
        for s2 in range(s1+1, n):
            for s3 in range(s2+1, n):
                S = {s1, s2, s3}
                if all((n - s) % n not in S for s in S):
                    jumps_list.append((s1, s2, s3))
                    break
            if len(jumps_list) >= 3: break
        if len(jumps_list) >= 3: break
    for S in jumps_list[:3]:
        adj = make_circulant(n, S)
        # Since vertex-transitive, find ANY QK with |Q|<=n/2 and |N^+[Q]|>=n/2
        ok = False
        for seed in range(50):
            res = find_qk_greedy(n, adj, seed)
            if res and res[0].bit_count() * 2 <= n and res[1].bit_count() * 2 >= n:
                ok = True
                break
        print(f"  C_{n}{S}: vertex-transitive single-QK JointStrongSim = {ok}")
