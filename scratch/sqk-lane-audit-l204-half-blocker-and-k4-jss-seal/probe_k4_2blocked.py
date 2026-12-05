#!/usr/bin/env python3
"""Reconstruct exact D14/D18_ori_SC/D17_disj_ori and test if 2-blocked-0-covered P1 vertices can exist in |K|=4 Strong P CEs."""
import random

def is_independent(out_mask, S_mask):
    m = S_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if out_mask[u] & S_mask:
            return False
        m ^= lsb
    return True

def n_plus_closed(out_mask, S_mask):
    cov = S_mask
    m = S_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        cov |= out_mask[u]
        m ^= lsb
    return cov

def is_qk(n, out_mask, S_mask):
    if not is_independent(out_mask, S_mask):
        return False
    c1 = n_plus_closed(out_mask, S_mask)
    c2 = n_plus_closed(out_mask, c1)
    return c2 == (1 << n) - 1

def all_qks(n, out_mask):
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (out_mask[u] >> v) & 1:
                in_mask[v] |= (1 << u)
    qks = []
    def bt(idx, cur_mask, forbidden):
        if idx == n:
            if is_qk(n, out_mask, cur_mask):
                qks.append(cur_mask)
            return
        bt(idx + 1, cur_mask, forbidden)
        if not ((forbidden >> idx) & 1):
            bt(idx + 1, cur_mask | (1 << idx), forbidden | out_mask[idx] | in_mask[idx])
    bt(0, 0, 0)
    return qks

def count_sp_and_disj(n, out_mask, K_mask):
    qks = all_qks(n, out_mask)
    disj = [q for q in qks if (q & K_mask) == 0]
    sp = 0
    full = (1 << n) - 1
    covs = [n_plus_closed(out_mask, q) for q in qks]
    for i in range(len(qks)):
        qi, ci = qks[i], covs[i]
        for j in range(i + 1, len(qks)):
            if (qi & qks[j]) == 0 and (ci | covs[j]) == full:
                sp += 1
    return len(qks), len(disj), sp

def build_D14_exact():
    """
    D14: n=14, K={0,1,2,3}, A={4(a12), 5(a3), 6(a4)}, P1={7..13}=P7.
    Digons: k2<->a12, k3<->a3, k4<->a4, plus a12->k1, a12->a3->a4->a12, k1->P7.
    Wait: also k2->a3? Let's check with and without!
    """
    n = 14
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    k1, k2, k3, k4 = 0, 1, 2, 3
    a12, a3, a4 = 4, 5, 6
    add(a12, k1)
    add(a12, k2); add(k2, a12)
    add(a3, k3);  add(k3, a3)
    add(a4, k4);  add(k4, a4)
    add(a12, a3); add(a3, a4); add(a4, a12)
    for p in range(7, 14):
        add(k1, p)
    for i in range(7):
        for d in (1, 2, 4):
            add(7 + i, 7 + (i + d) % 7)
    return n, out

n, out = build_D14_exact()
print("D14_exact:", count_sp_and_disj(n, out, 0b1111))

# Test: in D14_exact, what if we add a vertex p=14 (with k1->14, 14->a12, 14->a3, 14->a4)
# AND add a P7-like or 3-cycle in-neighbor structure so {14} doesn't 2-reach all of P1?
# Wait: try P1 = P7 + {14, 15, 16} where 14 -> a12, a3, a4, and P7 -> 14 (all of P7 points to 14!)
# Then {14} does NOT 2-reach P7, AND every vertex of P7 is adjacent to 14 (so no vertex of P7 can join {14}!).
def test_3blocked_p1():
    n = 15
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    k1, k2, k3, k4 = 0, 1, 2, 3
    a12, a3, a4 = 4, 5, 6
    add(a12, k1)
    add(a12, k2); add(k2, a12)
    add(a3, k3);  add(k3, a3)
    add(a4, k4);  add(k4, a4)
    add(a12, a3); add(a3, a4); add(a4, a12)
    for p in range(7, 15):
        add(k1, p)
    # P7 on 7..13
    for i in range(7):
        for d in (1, 2, 4):
            add(7 + i, 7 + (i + d) % 7)
    # vertex 14: all of P7 -> 14, and 14 -> a12, a3, a4!
    for i in range(7, 14):
        add(i, 14)
    add(14, a12)
    add(14, a3)
    add(14, a4)
    return n, out

n15, out15 = test_3blocked_p1()
nqk, ndisj, nsp = count_sp_and_disj(n15, out15, 0b1111)
print(f"D15_3blocked (14 -> a12,a3,a4 and P7 -> 14): n={n15}, |QKs|={nqk}, disj_K={ndisj}, SP_pairs={nsp}")

# Check leaf 1-kernel bases of D15_3blocked!
qks15 = all_qks(n15, out15)
for j in (1, 2, 3):
    # find QKs containing k_j and no other K
    leaf_qks = [q for q in qks15 if (q & 0b1111) == (1 << j)]
    bases = sorted(set(q & 0b1111111 for q in leaf_qks))
    print(f"  k_{j+1} leaf bases (on 0..6): {[bin(b) for b in bases]}")
