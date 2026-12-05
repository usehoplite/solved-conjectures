import random
from fractions import Fraction
from math import gcd
from explore_t1_t2 import solve_lp_exact
from explore_b3 import get_kings_and_qks, check_jss

# 1. Inspect the exact n=8 (15/31) K2+K1 abstract CE!
adj8 = [176, 12, 120, 193, 10, 218, 19, 86]
n = 8
# Solve dual LP for adj8 (only singletons allowed since tournament minus {(0,1),(0,2)})
c = [0]*n + [1]
A_ub = [[1]*n + [0], [-1]*n + [0]]
b_ub = [1, -1]
for i in range(n):
    row = [0]*n + [1]
    cov = (1 << i) | adj8[i]
    for v in range(n):
        if (cov >> v) & 1: row[v] = 1
    A_ub.append(row); b_ub.append(Fraction(1, 2))
st, eps, sol = solve_lp_exact(c, A_ub, b_ub)
w = sol[:n]
den = 1
for val in w: den = den * val.denominator // gcd(den, val.denominator)
wi = [int(v * den) for v in w]
print(f"n=8 K2+K1 abstract CE: adj8={adj8}")
print(f"  exact dual weights wi={wi}, sum={sum(wi)}, max_v w(N^+[v])={max(sum(wi[v] for v in range(n) if (((1<<i)|adj8[i])>>v)&1) for i in range(n))}/{sum(wi)}")
for i in range(n):
    cov = (1 << i) | adj8[i]
    s = sum(wi[v] for v in range(n) if (cov >> v) & 1)
    out = [v for v in range(n) if (adj8[i] >> v) & 1]
    print(f"  v={i} (w={wi[i]}): N^+={out}, w(N^+[v])={s}")

# Check if this n=8 K2+K1 CE can be embedded into a REAL source-free alpha<=2 digraph with B = {0, 1, 2}!
# Wait: 0 is non-adj to 1,2; 1->2; 3..7 are kings.
# For 0,1,2 to be NON-KINGS, they need non-neighbors k0, k1, k2 in K(D) (with k0 != k1, k0 != k2 since alpha<=2!)
# AND each b in {0,1,2} must fail to 2-reach some z_b!
# Let's build a real n=11 embedding: P = {0..7}, k0 = 8 (non-adj to 0, adj to 1..7), k12 = 9 (non-adj to 1,2, adj to 0,3..7),
# plus z = 10? Let's check what happens to full JSS!
nD = 10
adjD = adj8[:] + [0, 0]
k0, k12 = 8, 9
# k0 non-adj to 0; for 0 to fail to 2-reach k0: k0 -> N^+(0) cap P = {4,5,7} and {1,2,3,6} -> k0!
# Wait: if 1->k0 and 2->k0, does 0 2-reach k0? No, 0 non-adj to 1,2!
# And for 1,2 to fail to 2-reach k12: k12 -> N^+(1) U N^+(2) = {2,3,4,5,6} (wait 1->2,3; 2->3,4,5,6; so k12 -> 3,4,5,6 and 7->k12, 0->k12)!
# Wait: k0 <-> k12 (digon) so both 2-reach everything!
adjD[k0] |= (1 << k12); adjD[k12] |= (1 << k0)
for v in range(1, 8):
    if (adj8[0] >> v) & 1: adjD[k0] |= (1 << v)
    else: adjD[v] |= (1 << k0)
for v in [0, 3, 4, 5, 6, 7]:
    if ((adj8[1] | adj8[2]) >> v) & 1: adjD[k12] |= (1 << v)
    else: adjD[v] |= (1 << k12)
kings, qks = get_kings_and_qks(nD, adjD)
B = [v for v in range(nD) if v not in kings]
sf = all(any((adjD[u] >> v) & 1 for u in range(nD)) for v in range(nD))
t_full = check_jss(nD, adjD, qks)
print(f"\nReal n=10 embedding of n=8 K2+K1 CE: sf={sf}, B={B}, kings={kings}, |qks|={len(qks)}, full JSS t*={t_full}")
# Check which QKs break the wi=[...] dual (with w(k0)=w(k12)=0):
thresh = Fraction(sum(wi), 2)
for Q in qks:
    cov = 0
    for u in Q: cov |= (1 << u) | adjD[u]
    phi = sum(wi[v] for v in range(8) if (cov >> v) & 1)
    if phi >= thresh:
        print(f"  Breaking QK Q={Q}: Phi={phi} >= {thresh}")

# 2. Verify Lane 193 Theorem 2.3 (semicomplete |B|=3 one-way C_3) on 50 exact Fraction instances
#    AND verify the exact restricted (B_P, K_P, v*) LP at |B_P|=3 ALWAYS has t >= 1/2 when every b in B_P has an in-neighbor in K_P!
rng = random.Random(193)
min_t_bp3 = Fraction(1)
for trial in range(200):
    b_cnt = 3
    nP = rng.choice([4, 5, 6, 7, 8])
    adj = [0]*nP
    # C_3 on B_P: 0->1->2->0
    adj[0] |= (1<<1); adj[1] |= (1<<2); adj[2] |= (1<<0)
    # random tournament (with occasional digons) on K_P and between B_P and K_P
    for i in range(b_cnt, nP):
        for j in range(i+1, nP):
            if rng.random() < 0.5: adj[i] |= (1<<j)
            else: adj[j] |= (1<<i)
    for b in range(b_cnt):
        for x in range(b_cnt, nP):
            if rng.random() < 0.5: adj[b] |= (1<<x)
            else: adj[x] |= (1<<b)
        # ensure N^-(b) cap K_P != empty
        if not any((adj[x] >> b) & 1 for x in range(b_cnt, nP)):
            x = rng.randrange(b_cnt, nP)
            adj[b] &= ~(1<<x); adj[x] |= (1<<b)
    # Solve restricted (B_P, K_P, v*) LP
    c = [0]*nP + [1]
    A_ub = [[1]*nP + [0], [1]*b_cnt + [0]*(nP - b_cnt) + [1]]
    b_ub = [1, 1]
    for v in range(nP):
        row = [0]*nP + [1]
        for i in range(nP):
            if i == v or ((adj[i] >> v) & 1): row[i] = -1
        A_ub.append(row); b_ub.append(0)
    st, val, _ = solve_lp_exact(c, A_ub, b_ub)
    if val < min_t_bp3: min_t_bp3 = val
print(f"\nLane 193 Thm 2.3 restricted (B_P, K_P, v*) LP at |B_P|=3 (200 trials, nP=4..8): min_t = {min_t_bp3}")
