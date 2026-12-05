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
k1, k2, k3, k4 = 0, 1, 2, 3
a12, a3, a4 = 4, 5, 6
base_p7 = [0] * n
for p in range(7, 14):
    base_p7[k1] |= (1 << p)
for i in range(7):
    for d in (1, 2, 4):
        base_p7[7 + i] |= (1 << (7 + (i + d) % 7))
base_p7[a12] |= (1 << k1) | (1 << k2)
base_p7[a3] |= (1 << k3)
base_p7[a4] |= (1 << k4)

all_ka = [(k, a) for k in (0, 1, 2, 3) for a in (4, 5, 6)]
for c3_dir in [0, 1]:
    out0 = base_p7[:]
    if c3_dir == 0:
        out0[a12] |= (1 << a3); out0[a3] |= (1 << a4); out0[a4] |= (1 << a12)
    else:
        out0[a12] |= (1 << a4); out0[a4] |= (1 << a3); out0[a3] |= (1 << a12)
    found = 0
    best_sp = 10**9
    best_info = None
    for mask in range(1 << 12):
        out2 = out0[:]
        covA = 0
        for idx, (k, a) in enumerate(all_ka):
            if (mask >> idx) & 1:
                out2[k] |= (1 << a)
                covA |= (1 << a)
        if covA != ((1 << 4) | (1 << 5) | (1 << 6)):
            continue
        nq, nd, nsp = stats(n, out2)
        if nsp < best_sp:
            best_sp = nsp
            arcs = [all_ka[idx] for idx in range(12) if (mask >> idx) & 1]
            best_info = (nq, nd, nsp, arcs, out2)
        if nsp == 0:
            found += 1
            if found <= 5 or nq == 56:
                arcs = [all_ka[idx] for idx in range(12) if (mask >> idx) & 1]
                print(f"  c3={c3_dir} SP=0: nq={nq}, nd={nd}, arcs={arcs}")
                if nq == 56:
                    break
    print(f"  c3={c3_dir} best_sp={best_sp}, info={best_info[:4]}")
    outb = best_info[4]
    qks = all_qks(n, outb)
    covs = [n_plus_closed(outb, q) for q in qks]
    full = (1 << n) - 1
    for i in range(len(qks)):
        for j in range(i+1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (covs[i] | covs[j]) == full:
                print("    surviving SP:", [u for u in range(n) if (qks[i]>>u)&1], [u for u in range(n) if (qks[j]>>u)&1])
                break
        else:
            continue
        break

# ============================================================
# PART 2: Test Gap A (source in F_j) and Gap B (blocked P_1) in Theorem 2.1
# ============================================================
print("\n=== PART 2: Gap A and Gap B tests on Theorem 2.1 ===")
outA = [0] * 9
def addA(u, v): outA[u] |= (1 << v)
addA(4, 0)
addA(4, 1); addA(1, 5)
addA(5, 2); addA(2, 6)
addA(6, 3); addA(3, 4)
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
for I_name, I_mask in [("{7}", 1<<7), ("{8}", 1<<8), ("{}", 0)]:
    print(f"  Gap A: B2 U {I_name} is_qk={is_qk(9, outA, B2 | I_mask)}")

outB = [0] * 10
def addB(u, v): outB[u] |= (1 << v)
addB(4, 0)
addB(4, 1); addB(1, 5)
addB(5, 2); addB(2, 6)
addB(6, 3); addB(3, 4)
addB(4, 5); addB(5, 6); addB(6, 4)
for p in (7, 8, 9):
    addB(0, p)
addB(7, 8); addB(8, 9); addB(9, 8)
addB(7, 6) # 7 -> a4, blocked ONLY by B2={k2, a4}!
inB = in_masks(10, outB)
print("\n  Gap B digraph (n=10, 7->a4, 7->8<->9): source-free?", all(inB[v] != 0 for v in range(10)))
for name, B in [("B2", B2), ("B3", B3), ("B4", B4)]:
    c1 = n_plus_closed(outB, B)
    c2 = n_plus_closed(outB, c1)
    print(f"  {name}: indep={is_indep(outB, B)}, 2-reaches V\\P1={((c2 & 0x7f) == 0x7f)}")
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
