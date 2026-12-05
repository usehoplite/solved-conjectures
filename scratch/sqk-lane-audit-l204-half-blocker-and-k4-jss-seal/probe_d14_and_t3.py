#!/usr/bin/env python3
"""Verify exact D14 (K_{1,3}), test 3-blocked-0-covered D15, and audit Thms 3.1 & 3.2."""
from fractions import Fraction
import random

def is_indep(out, S):
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        if out[u] & S:
            return False
        m ^= (1 << u)
    return True

def n_plus_closed(out, S):
    c = S
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        c |= out[u]
        m ^= (1 << u)
    return c

def is_qk(n, out, S):
    if not is_indep(out, S):
        return False
    c1 = n_plus_closed(out, S)
    c2 = n_plus_closed(out, c1)
    return c2 == (1 << n) - 1

def in_masks(n, out):
    inm = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            v = (m & -m).bit_length() - 1
            inm[v] |= (1 << u)
            m ^= (1 << v)
    return inm

def all_qks(n, out):
    inm = in_masks(n, out)
    res = []
    def bt(i, cur, forb):
        if i == n:
            if is_qk(n, out, cur):
                res.append(cur)
            return
        bt(i + 1, cur, forb)
        if not ((forb >> i) & 1):
            bt(i + 1, cur | (1 << i), forb | out[i] | inm[i])
    bt(0, 0, 0)
    return res

def stats(n, out, K_mask=0b1111):
    qks = all_qks(n, out)
    disj = sum(1 for q in qks if (q & K_mask) == 0)
    full = (1 << n) - 1
    covs = [n_plus_closed(out, q) for q in qks]
    sp = 0
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (covs[i] | covs[j]) == full:
                sp += 1
    return len(qks), disj, sp, qks

# 1. Exact D14 (K_{1,3} star!)
def build_D14_K13():
    n = 14
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    k1, k2, k3, k4 = 0, 1, 2, 3
    a12, a13, a14 = 4, 5, 6
    add(a12, k1); add(a12, k2); add(k2, a12)
    add(a13, k1); add(a13, k3); add(k3, a13)
    add(a14, k1); add(a14, k4); add(k4, a14)
    add(a12, a13); add(a13, a14); add(a14, a12)
    for p in range(7, 14):
        add(k1, p)
    for i in range(7):
        for d in (1, 2, 4):
            add(7 + i, 7 + (i + d) % 7)
    return n, out

n14, out14 = build_D14_K13()
nq, nd, nsp, qks14 = stats(n14, out14)
print(f"D14 (K_{{1,3}}): n={n14}, |QKs|={nq}, disj_K={nd}, SP={nsp}")

# 2. Test D15_3blocked on exact D14 (K_{1,3}): add p*=14 with k1->14, P7->14, 14->a12,a13,a14!
def build_D15_3blocked():
    n = 15
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    k1, k2, k3, k4 = 0, 1, 2, 3
    a12, a13, a14 = 4, 5, 6
    add(a12, k1); add(a12, k2); add(k2, a12)
    add(a13, k1); add(a13, k3); add(k3, a13)
    add(a14, k1); add(a14, k4); add(k4, a14)
    add(a12, a13); add(a13, a14); add(a14, a12)
    for p in range(7, 15):
        add(k1, p)
    for i in range(7):
        for d in (1, 2, 4):
            add(7 + i, 7 + (i + d) % 7)
    for i in range(7, 14):
        add(i, 14)
    add(14, a12); add(14, a13); add(14, a14)
    return n, out

n15, out15 = build_D15_3blocked()
nq15, nd15, nsp15, qks15 = stats(n15, out15)
print(f"D15_3blocked (14->a12,a13,a14, P7->14): n={n15}, |QKs|={nq15}, disj_K={nd15}, SP={nsp15}")
# Check ALL leaf 1-kernel bases in D15_3blocked:
for j in (1, 2, 3):
    leaf_qks = [q for q in qks15 if (q & 0b1111) == (1 << j)]
    bases_on_KA = sorted(set(q & 0b1111111 for q in leaf_qks))
    p14_in = sum(1 for q in leaf_qks if (q >> 14) & 1)
    p14_cov = sum(1 for q in leaf_qks if (n_plus_closed(out15, q) >> 14) & 1)
    print(f"  k_{j+1}: {len(leaf_qks)} leaf QKs, bases_on_KA={[bin(b) for b in bases_on_KA]}, p14_in={p14_in}, p14_cov={p14_cov}")
# Check if p14 is 3-blocked-0-covered by EVERY triple of leaf bases (B2, B3, B4) on K U A:
# Wait: in D15_3blocked, is p14 1-covered by P7? YES, P7 -> 14!!
# OH! If I in F_j contains ANY vertex of P7, then I 1-COVERS 14!!
# What if 14 has NO in-neighbors in P7 (only k1 -> 14), and 14 -> P7? Wait: if 14 -> P7, then {14} 1-covers A AND P7 so {14} IS a QK disjoint from K!
# What if 14 -> a12, a13, a14 AND P7 has NO arcs to/from 14? Then 14 is isolated in P1!
# Let's test 14 isolated in P1 (only k1 -> 14 and 14 -> a12, a13, a14)!
def build_D15_3blocked_iso():
    n, out = build_D14_K13()
    out.append(0)
    n = 15
    out[0] |= (1 << 14) # k1 -> 14
    out[14] |= (1 << 4) | (1 << 5) | (1 << 6) # 14 -> a12, a13, a14
    return n, out

n15i, out15i = build_D15_3blocked_iso()
nq15i, nd15i, nsp15i, qks15i = stats(n15i, out15i)
print(f"D15_3blocked_iso (14->a12,a13,a14, no P7<->14): n={n15i}, |QKs|={nq15i}, disj_K={nd15i}, SP={nsp15i}")

# What if 14 -> a12, a13 (ONLY 2 blocked!) and P7 has NO arcs to 14, and 14 -> NOTHING in P7?
# Wait: if 14 has NO arcs to/from P7, then {14, p} for p in P7 IS independent and 1-covers A and P7... wait!
# In D15_3blocked_iso, {14, p} for p in P7 IS a QK disjoint from K!! Let's check!

# What if 14 -> a12, a13, a14 AND 14 has a digon or 14 <- P7? Wait: if P7 -> 14, then 14 IS 1-covered by P7!
# What if 14 -> p0, p1, p2 and p3, p4, p5, p6 -> 14? No, still P7 hits 14 unless 14 -> ALL of P7!
# WAIT A SECOND! If 14 has NO in-neighbors in P7, then ANY vertex of P7 NOT adjacent to 14 can join {14}!
# And if 14 -> a12, a13, a14 AND 14 -> ALL of P7, then {14} ALONE is a QK disjoint from K!
# What if 14 -> a12, a13 (2-blocked!), and 14 -> ALL of P7 (so {14} can't pair with P7), and a14 -> 14? No, then a14 covers 14!
# What if 14 -> a12, a13 (2-blocked!), 14 -> P7 (so 14 is adjacent to all of P7), and 14 is NON-ADJ to a14? Then {14, a14} IS a QK disjoint from K!
print("\n--- Testing 2-blocked-0-covered with P7 -> 14 vs 14 -> P7 ---")
for mode in ["14->a12,a13 + 14->P7", "14->a12,a13 + P7->14", "14->a12,a13,a14 + P7->14"]:
    n, out = build_D14_K13()
    out.append(0)
    n = 15
    out[0] |= (1 << 14)
    if "a14" in mode:
        out[14] |= (1 << 4) | (1 << 5) | (1 << 6)
    else:
        out[14] |= (1 << 4) | (1 << 5)
    if "14->P7" in mode:
        for i in range(7, 14):
            out[14] |= (1 << i)
    else:
        for i in range(7, 14):
            out[i] |= (1 << 14)
    nqm, ndm, nspm, _ = stats(n, out)
    print(f"  {mode}: |QKs|={nqm}, disj_K={ndm}, SP={nspm}")
