#!/usr/bin/env python3
"""Probe for Target 1 (Audit of L204) and Target 2 (|K|=4 2-blocked-0-covered check)."""
from fractions import Fraction
import random

def is_independent(n, out_mask, S_mask):
    m = S_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if out_mask[u] & S_mask:
            return False
        m ^= lsb
    return True

def n_plus_closed(n, out_mask, S_mask):
    cov = S_mask
    m = S_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        cov |= out_mask[u]
        m ^= lsb
    return cov

def is_qk(n, out_mask, S_mask):
    if not is_independent(n, out_mask, S_mask):
        return False
    c1 = n_plus_closed(n, out_mask, S_mask)
    c2 = n_plus_closed(n, out_mask, c1)
    return c2 == (1 << n) - 1

def all_qks(n, out_mask):
    qks = []
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (out_mask[u] >> v) & 1:
                in_mask[v] |= (1 << u)
    def bt(idx, cur_mask, forbidden):
        if idx == n:
            if is_qk(n, out_mask, cur_mask):
                qks.append(cur_mask)
            return
        bt(idx + 1, cur_mask, forbidden)
        if not ((forbidden >> idx) & 1):
            new_forb = forbidden | out_mask[idx] | in_mask[idx]
            bt(idx + 1, cur_mask | (1 << idx), new_forb)
    bt(0, 0, 0)
    return qks

def build_D14(p1_type="P7"):
    if p1_type == "P7":
        n = 14
    elif p1_type == "src_chain":
        n = 9
    else:
        raise ValueError(p1_type)
    out = [0] * n
    def add(u, v):
        assert u != v
        out[u] |= (1 << v)
    k1, k2, k3, k4 = 0, 1, 2, 3
    a12, a3, a4 = 4, 5, 6
    add(a12, k1)
    add(a12, k2)
    add(a3, k3)
    add(a4, k4)
    add(a12, a3)
    add(a3, a4)
    add(a4, a12)
    add(k2, a3)
    add(k3, a4)
    add(k4, a12)
    for p in range(7, n):
        add(k1, p)
    if p1_type == "P7":
        for i in range(7):
            for d in (1, 2, 4):
                add(7 + i, 7 + (i + d) % 7)
    elif p1_type == "src_chain":
        add(7, 8)
    return n, out

def check_strong_p(n, out):
    qks = all_qks(n, out)
    sp = 0
    for i in range(len(qks)):
        q1 = qks[i]
        c1 = n_plus_closed(n, out, q1)
        for j in range(i + 1, len(qks)):
            q2 = qks[j]
            if (q1 & q2) == 0:
                c2 = n_plus_closed(n, out, q2)
                if (c1 | c2) == (1 << n) - 1:
                    sp += 1
    return len(qks), sp

for ptype in ("P7", "src_chain"):
    n, out = build_D14(ptype)
    nqk, nsp = check_strong_p(n, out)
    print(f"D14({ptype}): n={n}, |QKs|={nqk}, SP_pairs={nsp}")

n, out = build_D14("src_chain")
P1 = [7, 8]
for name, B in [("B2={k2,a4}", (1<<1)|(1<<6)), ("B3={k3,a12}", (1<<2)|(1<<4)), ("B4={k4,a3}", (1<<3)|(1<<5))]:
    ind = is_independent(n, out, B)
    c1 = n_plus_closed(n, out, B)
    c2 = n_plus_closed(n, out, c1)
    p1_2reached = [(p, bool((c2 >> p) & 1)) for p in P1]
    print(f"  {name}: indep={ind}, 2-reaches V\\P1={((c2 & 0b1111111)==0b1111111)}, P1_2reached={p1_2reached}")

B2 = (1<<1) | (1<<6)
for I_name, I_mask, prob in [("{7}", 1<<7, Fraction(1,2)), ("{8}", 1<<8, Fraction(1,4)), ("{}", 0, Fraction(1,4))]:
    Q = B2 | I_mask
    print(f"  Naive L2.0 branch B2 U {I_name} (prob {prob}): is_qk={is_qk(n, out, Q)}")
