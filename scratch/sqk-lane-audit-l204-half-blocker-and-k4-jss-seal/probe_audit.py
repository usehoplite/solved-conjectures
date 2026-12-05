#!/usr/bin/env python3
"""Independent audit script for Lane 204: Lemma 2.0, Theorems 2.1, 3.1, 3.2."""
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
    return len(qks), disj, sp

# ============================================================
# PART 1: Reconstruct D14 (56 QKs, 0 SP)
# ============================================================
print("=== PART 1: Reconstruct exact D14 ===")
n = 14
out = [0] * n
def add(u, v): out[u] |= (1 << v)
k1, k2, k3, k4 = 0, 1, 2, 3
a12, a3, a4 = 4, 5, 6
add(a12, k1)
add(a12, k2); add(k2, a12)
add(a3, k3); add(k3, a3)
add(a4, k4); add(k4, a4)
add(a12, a3); add(a3, a4); add(a4, a12)
for p in range(7, 14):
    add(k1, p)
for i in range(7):
    for d in (1, 2, 4):
        add(7 + i, 7 + (i + d) % 7)

cand_arcs = [(k1, a12), (k1, a3), (k1, a4), (k2, a3), (k2, a4), (k3, a12), (k3, a4), (k4, a12), (k4, a3)]
found_d14 = None
for mask in range(1 << len(cand_arcs)):
    out2 = out[:]
    for idx, (u, v) in enumerate(cand_arcs):
        if (mask >> idx) & 1:
            out2[u] |= (1 << v)
    nq, nd, nsp = stats(n, out2)
    if nsp == 0:
        arcs_used = [cand_arcs[idx] for idx in range(len(cand_arcs)) if (mask >> idx) & 1]
        if found_d14 is None or nq == 56:
            print(f"  SP=0: nq={nq}, nd={nd}, arcs={arcs_used}")
            if nq == 56:
                found_d14 = (out2, arcs_used)
                break

# ============================================================
# PART 2: Test Gap A (source in F_j) and Gap B (blocked P_1) in Theorem 2.1
# ============================================================
print("\n=== PART 2: Gap A and Gap B tests on Theorem 2.1 ===")
outA = [0] * 9
def addA(u, v): outA[u] |= (1 << v)
addA(4, 0)
addA(4, 1); addA(1, 4)
addA(5, 2); addA(2, 5)
addA(6, 3); addA(3, 6)
addA(4, 5); addA(5, 6); addA(6, 4)
addA(0, 7); addA(0, 8)
addA(7, 8)
inA = in_masks(9, outA)
print("  Gap A digraph source-free?", all(inA[v] != 0 for v in range(9)))
B2, B3, B4 = (1<<1)|(1<<6), (1<<2)|(1<<4), (1<<3)|(1<<5)
for name, B in [("B2", B2), ("B3", B3), ("B4", B4)]:
    c1 = n_plus_closed(outA, B)
    c2 = n_plus_closed(outA, c1)
    print(f"  {name}: indep={is_indep(outA, B)}, 2-reaches V\\P1={((c2 & 0x7f) == 0x7f)}, 2-reaches 7={bool((c2>>7)&1)}, 2-reaches 8={bool((c2>>8)&1)}")

outB = [0] * 10
def addB(u, v): outB[u] |= (1 << v)
addB(4, 0)
addB(4, 1); addB(1, 4)
addB(5, 2); addB(2, 5)
addB(6, 3); addB(3, 6)
addB(4, 5); addB(5, 6); addB(6, 4)
for p in (7, 8, 9):
    addB(0, p)
addB(7, 8); addB(8, 9); addB(9, 8)
addB(7, 6) # 7 -> a4, blocked ONLY by B2={k2, a4}!
inB = in_masks(10, outB)
print("\n  Gap B digraph (n=10, 7->a4, 7->8<->9): source-free?", all(inB[v] != 0 for v in range(10)))
any_ext = False
for sub in range(4):
    I = ((sub & 1) << 8) | (((sub >> 1) & 1) << 9)
    if is_qk(10, outB, B2 | I):
        any_ext = True
print(f"  Gap B: does ANY I subseteq F2={{8,9}} make B2 U I a QK of D? {any_ext}")
for p in (7, 8, 9):
    blk = sum(1 for B in (B2, B3, B4) if ((n_plus_closed(outB, B) >> p) & 1) == 0 and (outB[p] & B) != 0)
    cov = sum(1 for B in (B2, B3, B4) if ((n_plus_closed(outB, B) >> p) & 1) == 1)
    print(f"  Gap B vertex {p}: blocked_by={blk}, covered_by={cov}")
