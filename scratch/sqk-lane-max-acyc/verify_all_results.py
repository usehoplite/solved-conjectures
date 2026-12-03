#!/usr/bin/env python3
"""Exact rational verification of all theorems, examples, and refutations in scratch/sqk-lane-max-acyc."""
from fractions import Fraction
import itertools

def is_acyclic(in_m, mask):
    rem = mask
    while rem:
        src = 0
        tmp = rem
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            tmp ^= lb
            if (in_m[v] & rem) == 0:
                src |= lb
        if not src:
            return False
        rem &= ~src
    return True

def dag_kernel(out_m, in_m, S):
    rem, K = S, 0
    while rem:
        src, tmp = 0, rem
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            tmp ^= lb
            if (in_m[v] & rem) == 0:
                src |= lb
        K |= src
        dom, tmp = src, src
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            tmp ^= lb
            dom |= out_m[v]
        rem &= ~dom
    return K

def closed_out(out_m, K):
    res, tmp = K, K
    while tmp:
        lb = tmp & -tmp
        v = lb.bit_length() - 1
        tmp ^= lb
        res |= out_m[v]
    return res

def get_max_acyc_sets(n, in_m):
    res = []
    def dfs(S, cand, excl):
        vc = 0
        tmp = cand
        while tmp:
            lb = tmp & -tmp
            tmp ^= lb
            if is_acyclic(in_m, S | lb):
                vc |= lb
        if not vc:
            t2 = excl
            while t2:
                lb = t2 & -t2
                t2 ^= lb
                if is_acyclic(in_m, S | lb):
                    return
            res.append(S)
            return
        cc, ce = vc, excl
        while cc:
            lb = cc & -cc
            cc ^= lb
            dfs(S | lb, cc, ce)
            ce |= lb
    dfs(0, (1 << n) - 1, 0)
    return res

def verify_missing_king_T7():
    n = 7
    out_m, in_m = [0]*n, [0]*n
    def add(u, v): out_m[u] |= 1<<v; in_m[v] |= 1<<u
    for i in [1, 2, 3]: add(0, i)
    for i in [4, 5, 6]: add(i, 0)
    add(1, 2); add(2, 3); add(3, 1)
    add(4, 5); add(5, 6); add(6, 4)
    for i in range(3):
        add(1 + i, 4 + i)
        add(4 + i, 1 + (i + 1) % 3)
        add(4 + i, 1 + (i + 2) % 3)
    for u in range(n):
        for v in range(u + 1, n):
            assert ((out_m[u] >> v) & 1) + ((out_m[v] >> u) & 1) == 1
    assert closed_out(out_m, closed_out(out_m, 1 << 0)) == (1 << n) - 1
    sets = get_max_acyc_sets(n, in_m)
    qma = sorted({dag_kernel(out_m, in_m, S) for S in sets})
    assert qma == [1 << 4, 1 << 5, 1 << 6], f"Unexpected Q_maxAcyc: {qma}"
    for v in range(n):
        hits = sum(1 for u in [4, 5, 6] if ((out_m[u] | (1 << u)) >> v) & 1)
        assert hits >= 2
    print("[PASS] Missing-king T_7: v=0 is king, Q_maxAcyc(T_7) = {{4},{5},{6}}, val >= 2/3.")

def verify_single_v_lift_zero():
    n = 4
    out_m, in_m = [0]*n, [0]*n
    def add(u, v): out_m[u] |= 1<<v; in_m[v] |= 1<<u
    add(1, 2); add(1, 3); add(2, 3)
    add(0, 1); add(2, 0); add(3, 0)
    sub_in = [in_m[v] & ~1 for v in range(n)]
    S_prime = 0b1110
    assert is_acyclic(sub_in, S_prime)
    assert not is_acyclic(in_m, S_prime | 1)
    K = dag_kernel(out_m, in_m, S_prime)
    assert K == (1 << 1)
    assert (closed_out(out_m, K) & 1) == 0
    print("[PASS] n=4 tournament single-v lifting obstruction: Lift_0(Q_maxAcyc(T-0)) = {{1}} misses v=0 (val = 0).")

def verify_exp_refutations():
    n = 6
    out_m, in_m = [0]*n, [0]*n
    def add(u, v): out_m[u] |= 1<<v; in_m[v] |= 1<<u
    for i in range(3):
        for j in range(3):
            if i != j: add(i, j)
    for i in range(3):
        add(3 + i, i)
        for j in range(3):
            if j != i: add(j, 3 + i)
        for j in range(i + 1, 3):
            add(3 + j, 3 + i)
    for perm in itertools.permutations([0, 1, 2]):
        S = 0
        for v in list(perm) + [3, 4, 5]:
            if is_acyclic(in_m, S | (1 << v)):
                S |= (1 << v)
        cov = closed_out(out_m, dag_kernel(out_m, in_m, S))
        assert bin(cov & 0b111).count("1") == 1
    print("[PASS] n=6 general digraph ExpHighF refutation: every permutation of A gives exact coverage 1/3.")

if __name__ == "__main__":
    verify_missing_king_T7()
    verify_single_v_lift_zero()
    verify_exp_refutations()
