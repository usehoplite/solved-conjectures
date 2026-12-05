from itertools import combinations, permutations
from collections import defaultdict
from fractions import Fraction
import random

def all_qks(n, adj):
    # Return all QKs (as bitmasks) of digraph (n, adj)
    full = (1 << n) - 1
    qks = []
    # For alpha <= 2, only size 1 and 2, but let's be general for small n
    def dfs(start, cur_mask, nplus):
        if cur_mask:
            # check if QK: nplus | N^+(nplus) == full
            reach2 = nplus
            m = nplus
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                reach2 |= adj[u]
                m ^= lsb
            if reach2 == full:
                qks.append((cur_mask, nplus))
        for v in range(start, n):
            # v independent of cur_mask?
            if (adj[v] & cur_mask) == 0:
                # also no arc from cur_mask to v
                ok = True
                m = cur_mask
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    if (adj[u] >> v) & 1:
                        ok = False
                        break
                    m ^= lsb
                if ok:
                    dfs(v + 1, cur_mask | (1 << v), nplus | (1 << v) | adj[v])
    dfs(0, 0, 0)
    return qks

def exact_simplex_wlqk(n, qks):
    # Solve max t s.t. sum_j p_j A_{i,j} >= t for all i in 0..n-1, sum_j p_j = 1, p_j >= 0
    # Equivalent to: min sum_i w_i? No, solve primal:
    # Wait: maximize t s.t. sum_j p_j = 1, t - sum_j A_{i,j} p_j <= 0, p_j >= 0, t >= 0
    # Standard Phase I / Phase II exact Fraction Simplex or dual!
    # Dual: minimize u s.t. sum_i w_i = 1, sum_i A_{i,j} w_i <= u for all j, w_i >= 0.
    # Even easier: normalize u = 1 -> maximize sum_i y_i s.t. sum_i A_{i,j} y_i <= 1 for all j, y_i >= 0!
    # Then t_opt = 1 / (max sum_i y_i)!
    # Because every vertex is in at least one QK's N^+, the LP is bounded and feasible at y = 0!
    m = len(qks)
    # Maximize sum_{i=0}^{n-1} y_i subject to A^T y <= 1, y >= 0
    # Tableau: m rows (constraints) + 1 objective row; n + m + 1 columns (y_0..y_{n-1}, s_0..s_{m-1}, rhs)
    # Using exact Fraction!
    cols = n + m
    T = []
    for j, (qmask, nplus) in enumerate(qks):
        row = [Fraction(1) if ((nplus >> i) & 1) else Fraction(0) for i in range(n)]
        row += [Fraction(1) if k == j else Fraction(0) for k in range(m)]
        row.append(Fraction(1))
        T.append(row)
    # Objective: maximize sum y_i -> minimize -sum y_i
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    T.append(obj)
    basis = [n + j for j in range(m)]

    while True:
        # Bland's rule: first negative in obj
        enter = -1
        for c in range(cols):
            if T[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        # ratio test
        leave = -1
        best_ratio = None
        for r in range(m):
            if T[r][enter] > 0:
                ratio = T[r][cols] / T[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP!"
        # pivot
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(m + 1):
            if r != leave and T[r][enter] != 0:
                fac = T[r][enter]
                T[r] = [T[r][c] - fac * T[leave][c] for c in range(cols + 1)]
        basis[leave] = enter

    opt_sum_y = T[m][cols]
    t_opt = Fraction(1) / opt_sum_y
    # extract worst-case weights w_i = y_i / opt_sum_y
    y = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            y[basis[r]] = T[r][cols]
    w = [yi / opt_sum_y for yi in y]
    return t_opt, w

# Test 1: Check G_9^KR from Lane 259!
g9kr = [384,260,264,258,161,193,145,270,112]
qks_g9 = all_qks(9, g9kr)
t_g9, w_g9 = exact_simplex_wlqk(9, qks_g9)
print(f"G_9^KR: #QKs={len(qks_g9)}, exact t_WLQK = {t_g9} (>{Fraction(10,18)})")

# Test 2: Random Two-Semicomplete S1 u S2 (n=6..10) with sparse/dense bipartite G_bar
rng = random.Random(42)
min_t = Fraction(1)
min_ratio_n = Fraction(10)
for trial in range(100):
    n1 = rng.randint(2, 5)
    n2 = rng.randint(2, 5)
    n = n1 + n2
    adj = [0] * n
    # S1 semicomplete
    for u in range(n1):
        for v in range(u + 1, n1):
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    # S2 semicomplete
    for u in range(n1, n):
        for v in range(u + 1, n):
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    # Cross arcs: with prob p_miss leave non-adjacent
    p_miss = rng.choice([0.3, 0.5, 0.7, 0.9])
    for u in range(n1):
        for v in range(n1, n):
            r = rng.random()
            if r < p_miss:
                continue
            elif r < p_miss + (1 - p_miss) / 2:
                adj[u] |= (1 << v)
            else:
                adj[v] |= (1 << u)
    qks = all_qks(n, adj)
    t_opt, _ = exact_simplex_wlqk(n, qks)
    bound = Fraction(n + 1, 2 * n)
    if t_opt < min_t:
        min_t = t_opt
    if t_opt / bound < min_ratio_n:
        min_ratio_n = t_opt / bound
print(f"100 random S1 u S2 (n=4..10): min t_opt = {min_t}, min t_opt / ((n+1)/(2n)) = {min_ratio_n} ({float(min_ratio_n):.4f})")

# Test 3: Check what happens on K_{m,m} complement (NO arcs between S1 and S2)!
# Wait: if NO arcs between S1 and S2, then every king of S1 + every king of S2 is a QK!
# And coverage is >= (n1+1)/(2n1) on S1 and (n2+1)/(2n2) on S2, so min >= min((n1+1)/(2n1), (n2+1)/(2n2)) > 1/2!
# Wait: for n1=3, n2=3 (n=6), if S1=C3, S2=C3, no cross arcs:
# every QK is {x, y} with x in S1, y in S2, covering 2/3 of S1 and 2/3 of S2 -> t_opt = 2/3!
# What if S1=C3, S2=C3, and ALL arcs go S1->S2 EXCEPT a matching of non-edges?
# Let's test!
adj_c3c3 = [0] * 6
# S1 = {0,1,2} C3: 0->1->2->0; S2 = {3,4,5} C3: 3->4->5->3
adj_c3c3[0] |= (1<<1); adj_c3c3[1] |= (1<<2); adj_c3c3[2] |= (1<<0)
adj_c3c3[3] |= (1<<4); adj_c3c3[4] |= (1<<5); adj_c3c3[5] |= (1<<3)
# S1 -> S2 except 0-3, 1-4, 2-5 non-adjacent
for i in range(3):
    for j in range(3):
        if i != j:
            adj_c3c3[i] |= (1 << (3 + j))
qks_c3c3 = all_qks(6, adj_c3c3)
t_c3c3, _ = exact_simplex_wlqk(6, qks_c3c3)
print(f"C3 -> C3 minus matching (n=6): #QKs={len(qks_c3c3)}, t_opt = {t_c3c3}")

# Test 4: Check the 103 non-bipartite triangle-free n=8 graphs with Delta>=3:
# How many have a 4+4 partition where BOTH halves are triangle-free in G_bar? Wait:
# In D, a 4-vertex oriented digraph is non-OKP iff it contains a directed C_3 (which is a K_3 in D, i.e., an independent set of size 3 in G = D_bar!).
# WAIT A SECOND!
# For an ORIENTED digraph D, a 4-vertex induced subgraph D[A] is OKP iff D[A] has NO directed C_3!
# In particular, if G[A] has NO independent set of size 3 (i.e., alpha(G[A]) <= 2, meaning D[A] has NO triangle at all!),
# then D[A] is GUARANTEED OKP regardless of orientation!!
# Even better: what is the independence number alpha(G[A])?
# If V = A u B (|A|=4, |B|=4) with alpha(G[A]) <= 2 AND alpha(G[B]) <= 2, then D is AUTOMATICALLY Two-OKP for EVERY orientation!!
EOF
