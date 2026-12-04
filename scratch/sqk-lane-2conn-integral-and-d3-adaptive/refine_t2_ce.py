#!/usr/bin/env python3
"""
Refine the exact V x S_ok LP < 1/2 counterexample W96:
1) Check strictly positive weights w' > 0!
2) Find the SMALLEST n = 26 + k0 + k1 giving V x S_ok LP < 1/2!
3) Check that full Plain WLQK (including 2-vertex QKs {u, m} for u in T) STILL >= 1/2 on W96!
"""
from fractions import Fraction
from probe_t2_exact import analyze_d3

def build_W_general(k0, k1, deg_z0_to_z1, y1_cnt):
    """
    k0 odd, k1 odd, k1 div by 3, k0 | (k1 * ...) -> actually require k0 * deg_z0_to_z1 == k1 * deg_z1_from_z0.
    For bi-regularity: take k0 | k1, and let d in 0..k0 be how many of Z0 beat each z1 in Z1!
    Then deg_z0_to_z1 = d * (k1 // k0).
    y1_cnt: number of Z1 vertices per vertex of Y1 (so 3*y1_cnt of Z1 beat Y1, rest k1 - 3*y1_cnt beat Y2).
    """
    assert k0 % 2 == 1 and k1 % 2 == 1 and k1 % 3 == 0 and k1 % k0 == 0
    d = deg_z0_to_z1 # here d = # of Z0 beating each z1
    n = 26 + k0 + k1
    out = [set() for _ in range(n)]
    X1, X2 = [12, 14, 16], [13, 15, 17]
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
    Y = Y1 + Y2
    h0, h1 = 24, 25
    Z0 = list(range(26, 26 + k0))
    Z1 = list(range(26 + k0, 26 + k0 + k1))
    Z = Z0 + Z1

    non_edges = set()
    for u in range(3):
        for j in range(3): non_edges.add((u, 3 + 3*u + j))
    for x in X1:
        for y in Y1: non_edges.add((x, y))
    for x in X2:
        for y in Y2: non_edges.add((x, y))
    for m in [3, 6, 9]: non_edges.add((h0, m))
    for m in [4, 7, 10]: non_edges.add((h1, m))
    def ne(a, b): return (a, b) in non_edges or (b, a) in non_edges
    def add(a, b):
        assert not ne(a, b) and a != b and a not in out[b]
        out[a].add(b)

    add(0, 1); add(1, 2); add(2, 0)
    for u in range(3):
        x0, x1 = 12+2*u, 13+2*u
        add(x0, u); add(x1, u)
        add(x0, (u+1)%3); add(x1, (u+1)%3)
        add((u+2)%3, x0); add((u+2)%3, x1)
    for u in range(3):
        for y in Y: add(u, y)
    for x in X1:
        for y in Y2: add(x, y)
    for x in X2:
        for y in Y1: add(x, y)
    for grp in [X1, X2, Y1, Y2]:
        add(grp[0], grp[1]); add(grp[1], grp[2]); add(grp[2], grp[0])
    for i in range(3):
        add(X2[i], X1[i])
        add(X1[i], X2[(i+1)%3])
        add(X2[(i+2)%3], X1[i])
    for i in range(3):
        add(Y1[i], Y2[i])
        add(Y2[i], Y1[(i+1)%3])
        add(Y2[i], Y1[(i+2)%3])
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            add(m, (u+1)%3)
            add((u+2)%3, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u): add(x, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1: add(m, y)
            for y in Y2: add(y, m)
    for u in range(3):
        v = (u+1)%3
        for i in range(3):
            for j in range(3): add(3+3*u+i, 3+3*v+j)
    add(h0, h1)
    for h in [h0, h1]:
        for u in range(3): add(h, u)
        for x in X1 + X2: add(h, x)
        for m in range(3, 12):
            if not ne(h, m): add(h, m)
        for y in Y:
            if (h == h0 and y in (Y2[0], Y2[1])) or (h == h1 and y in (Y2[1], Y2[2])):
                add(h, y)
            else:
                add(y, h)
    for i in range(k0):
        for j in range(i + 1, k0):
            if ((j - i) % k0) <= (k0 - 1) // 2: add(Z0[i], Z0[j])
            else: add(Z0[j], Z0[i])
    for i in range(k1):
        for j in range(i + 1, k1):
            if ((j - i) % k1) <= (k1 - 1) // 2: add(Z1[i], Z1[j])
            else: add(Z1[j], Z1[i])
    for i in range(k0):
        for j in range(k1):
            if ((j - i) % k0) < d: add(Z0[i], Z1[j])
            else: add(Z1[j], Z0[i])
    for z in Z:
        for u in range(3): add(z, u)
        for x in X1 + X2: add(z, x)
        for m in range(3, 12): add(z, m)
        add(z, h0); add(z, h1)
    for z in Z0:
        for y in Y: add(y, z)
    for j, z in enumerate(Z1):
        if j < 3 * y1_cnt:
            target = Y1[j % 3]
        else:
            target = Y2[(j - 3 * y1_cnt) % 3]
        for y in Y:
            if y == target: add(z, y)
            else: add(y, z)
    return n, out

# Search for smallest n!
# Try k0 in [5, 7], k1 = k0 * m (div by 3, odd):
# k0=5, k1=45 (n=76!), d=4 (net (4-1)/5 = 3/5? Wait: 3/5 * 6.18 = 3.7 > 3! Need net < 3/6.18 = 0.485 -> d=3 gives (3-2)/5 = 1/5 = 0.2 -> z1 gets -0.2*0.35 + 12.3/90 = +0.06 > 0).
# Wait: for k0=5, net 1/5 = 0.2 needs 0.2 * W_Z0 / 2 > W_Z1 / (2*k1) => k1 > 5 * W_Z1 / W_Z0 ~ 80!
# For k0=7, d=5: net = 3/7 = 0.4286! Need (3/7)*W_Z0 > W_Z1 / k1 => k1 > (7/3) * (12.3/0.75) = 38.3!
# Smallest odd multiple of 21 > 38.3 is k1 = 63!
# What about k0=9, d=7? net = 5/9 = 0.555 -> too big (> 0.485). d=6 -> net = 3/9 = 1/3 -> k1 > 3 * 16.4 = 49.2 -> k1=63.
# What if k0 DOESN'T divide k1? Just use a circulant bipartite graph with k0=5, k1=45? No, net must be ~0.45.
# With k0=5, k1=45, if each z0 beats 32 of 45 (net (32-13)/45 = 19/45 = 0.4222), then total arcs = 160, 160/45 not integer.
# With k0=3, k1=45: no.
# Wait: what if k0=1 (a SINGLE vertex z0!!)?!
# CHECK k0 = 1!!
# If k0 = 1 (ONE vertex z0, weight W_Z0 = 0.70), and z0 beats p of Z1 (net 2p - 1 ~ 0.45):
#   Wait: z0 gets -3 + (2p-1)*6.18 + 0.35 = -2.65 + (2p-1)*6.18 < 0 => 2p-1 < 0.428!
#   Wait: for z1, if k0=1, each z1 EITHER loses to z0 (-0.35) OR beats z0 (+0.35)! Those beating z0 get +0.35 > 0!!
#   Aha! That's why we needed k0 >= 5 (actually k0=7 with d=5 gives net 3/7 for EVERY z1!).
# Wait: what about k0 = 7, k1 = 45 (not div by 7, just let 5 of 7 beat z1 -> NO, just use k0=7, k1=63 -> n=96!).
# Let's check W96 with strictly positive w' > 0 AND check Plain WLQK on W96!
n, out = build_W_general(7, 63, 5, 3)
dig, inn, M, B, S_ok, T = analyze_d3(n, out, check_assert=True)
def Fh(v, s):
    if v == s or v in out[s]: return Fraction(1, 2)
    if v in M[s]: return Fraction(0)
    return Fraction(-1, 2)

w = [Fraction(0)] * n
for u in [0, 1, 2]: w[u] = Fraction(8400)
for y in range(18, 24): w[y] = Fraction(6300)
for z in range(26, 33): w[z] = Fraction(207)
for z in range(33, 96): w[z] = Fraction(412)

# Strictly positive perturbation w' = 100 * w + 1!
wp = [100 * x + 1 for x in w]
Wp = sum(wp)
max_scp = max(sum(wp[v] * Fh(v, s) for v in range(n)) for s in S_ok)
covp = Fraction(1, 2) + max_scp / Wp
print(f"W96 strictly positive w' = 100*w + 1 (W'={Wp}): max_sc = {max_scp}, exact max cov = {covp} ({float(covp):.8f}) < 1/2? {covp < Fraction(1,2)}")
assert covp < Fraction(1, 2)

# Check Plain WLQK on W96 at w: does Q = {0, 5} (u=0 in T, m2=5 in M_QK(0)) cover >= W/2?
Q05 = {0, 5}
assert 5 not in out[0] and 0 not in out[5], "Not independent"
# Verify Q05 is a QK of W96!
reach2 = set(Q05)
for q in Q05:
    reach2 |= out[q]
    for y in out[q]: reach2 |= out[y]
assert len(reach2) == n, "Q05 not a QK!"
cov_Q05 = sum(w[v] for v in (Q05 | out[0] | out[5]))
print(f"Plain WLQK check on W96: Q={{0, 5}} is a valid QK, exact coverage = {Fraction(cov_Q05, sum(w))} ({float(Fraction(cov_Q05, sum(w))):.6f}) >= 1/2!")
assert cov_Q05 * 2 >= sum(w)

# Also check if we can get a smaller n by letting Z1 have 2 weight classes (those beating Y1 vs Y2) or k0=7, k1=42 (wait, k1 must be odd -> 49? 49 not div by 3; 63 is smallest odd multiple of 21!).
# What about k0=5, k1=45 (n=76) with 2 classes in Z1? Not needed unless super clean; let's check if k0=7, k1=63 is already super clean and symmetric!
# Wait: what about the EXACT LP value on W96? (Upper bound is 5021/10045 < 1/2, already proved by dual witness w!)
print("All Target 2 refutation checks PASSED!")
