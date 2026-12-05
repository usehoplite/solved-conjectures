#!/usr/bin/env python3
"""Reconstruct exact D14 (n=14, 56 QKs, 0 SP) and test 2-blocked-0-covered vertices in P1."""
from probe_k4_2blocked import all_qks, count_sp_and_disj, n_plus_closed, is_qk, is_independent

def build_D14_sp0():
    """
    In D14 (n=14, 0 SP):
    K = {0(k1), 1(k2), 2(k3), 3(k4)}
    A = {4(a12), 5(a3), 6(a4)}
    P1 = {7..13} = P7.
    Key: k2 -> a3, a4? Wait: why did D14_exact have SP=60?
    Because {k1, a3} + {k2, ...} or {k1, k2, ...}!
    Let's check what arcs from K to {a12, a3, a4} make SP = 0!
    """
    # K must be out-kernel, so each of {4,5,6} has at least one in-neighbor in K.
    # Also a12->k1, a12->k2, a3->k3, a4->k4, and a12->a3->a4->a12, k1->P7.
    # For {k1, k2, k3, k4} to be independent: no arcs inside K.
    # Search over arcs from {k2, k3, k4} to {a12, a3, a4} (9 bits = 512 configs)
    k1, k2, k3, k4 = 0, 1, 2, 3
    a12, a3, a4 = 4, 5, 6
    n = 14
    base = [0] * n
    base[a12] |= (1<<k1) | (1<<k2) | (1<<a3)
    base[a3]  |= (1<<k3) | (1<<a4)
    base[a4]  |= (1<<k4) | (1<<a12)
    for p in range(7, 14):
        base[k1] |= (1<<p)
    for i in range(7):
        for d in (1, 2, 4):
            base[7 + i] |= (1 << (7 + (i + d) % 7))
    
    pairs = [(k, a) for k in (k2, k3, k4) for a in (a12, a3, a4)]
    found = []
    for mask in range(1 << 9):
        out = base[:]
        for idx, (k, a) in enumerate(pairs):
            if (mask >> idx) & 1:
                out[k] |= (1 << a)
        # check K is out-kernel
        if n_plus_closed(out, 0b1111) != (1 << n) - 1:
            continue
        nqk, ndisj, nsp = count_sp_and_disj(n, out, 0b1111)
        if nsp == 0:
            found.append((mask, nqk, ndisj, nsp, [(k, a) for idx, (k, a) in enumerate(pairs) if (mask >> idx) & 1]))
    print(f"Found {len(found)} configs with SP=0 (out of 512):")
    for item in found[:10]:
        print(" ", item)
    return found

found = build_D14_sp0()
