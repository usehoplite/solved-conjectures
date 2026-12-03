#!/usr/bin/env python3
"""Verify exact refutations of Exp(f)-clock greedy maximal acyclic K(S) on:
1. 6-vertex general digraph (K_3<-> + 3 ordered source-stealers): E -> 1/3 < 1/2.
2. 28-vertex tournament (Paley_7 + 21 ordered source-stealers): E -> 3/7 < 1/2.
"""
from fractions import Fraction
from functools import lru_cache

def is_acyclic(n, in_masks, mask):
    rem = mask
    while rem:
        sources = 0
        tmp = rem
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            tmp ^= lb
            if (in_masks[v] & rem) == 0:
                sources |= lb
        if sources == 0:
            return False
        rem &= ~sources
    return True

def dag_kernel(n, out_masks, in_masks, S):
    rem = S
    K = 0
    while rem:
        sources = 0
        tmp = rem
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            tmp ^= lb
            if (in_masks[v] & rem) == 0:
                sources |= lb
        K |= sources
        dom = sources
        tmp = sources
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            tmp ^= lb
            dom |= out_masks[v]
        rem &= ~dom
    return K

def closed_out(out_masks, K):
    res = K
    tmp = K
    while tmp:
        lb = tmp & -tmp
        v = lb.bit_length() - 1
        tmp ^= lb
        res |= out_masks[v]
    return res

# 1. 6-vertex general digraph: A = {0,1,2} = K_3<->, B = {3,4,5}
def check_n6_general():
    n = 6
    out_m = [0]*n
    in_m = [0]*n
    def add(u, v):
        out_m[u] |= (1 << v)
        in_m[v] |= (1 << u)
    # K_3<-> on {0,1,2}
    for i in range(3):
        for j in range(3):
            if i != j:
                add(i, j)
    # z_0=3, z_1=4, z_2=5:
    # z_i -> i; j -> z_i for j != i; z_j -> z_i for j > i
    for i in range(3):
        add(3 + i, i)
        for j in range(3):
            if j != i:
                add(j, 3 + i)
        for j in range(i + 1, 3):
            add(3 + j, 3 + i)

    # Exact limit as f(0)=f(1)=f(2)=1/3 >> f(3) >> f(4) >> f(5) > 0:
    # First {0,1,2} arrive in uniform random order (6 perms), then 3, then 4, then 5!
    import itertools
    tot = Fraction(0)
    cnt = 0
    for perm in itertools.permutations([0, 1, 2]):
        pi = list(perm) + [3, 4, 5]
        S = 0
        for v in pi:
            if is_acyclic(n, in_m, S | (1 << v)):
                S |= (1 << v)
        K = dag_kernel(n, out_m, in_m, S)
        cov = closed_out(out_m, K)
        w = Fraction(bin(cov & 0b111).count("1"), 3)
        tot += w
        cnt += 1
    print(f"n=6 general digraph (limit E[f(N^+[K(S)])]): {tot/cnt} = {float(tot/cnt):.6f}")

    # Also verify with concrete positive rational weights f = (10^9, 10^9, 10^9, 10^6, 10^3, 1)
    f_raw = [10**9, 10**9, 10**9, 10**6, 10**3, 1]
    f_sum = sum(f_raw)
    f_frac = [Fraction(x, f_sum) for x in f_raw]
    @lru_cache(maxsize=None)
    def dp(P, S):
        if P == (1 << n) - 1:
            cov = closed_out(out_m, dag_kernel(n, out_m, in_m, S))
            return sum(f_frac[v] for v in range(n) if (cov >> v) & 1)
        rem = ((1 << n) - 1) ^ P
        s_rem = sum(f_raw[v] for v in range(n) if (rem >> v) & 1)
        ans = Fraction(0)
        for v in range(n):
            if (rem >> v) & 1:
                S2 = (S | (1 << v)) if is_acyclic(n, in_m, S | (1 << v)) else S
                ans += Fraction(f_raw[v], s_rem) * dp(P | (1 << v), S2)
        return ans
    exact_e = dp(0, 0)
    print(f"n=6 concrete positive weights exact E = {float(exact_e):.8f} (< 0.5: {exact_e < Fraction(1,2)})")

# 2. 28-vertex tournament: A = Paley_7 (0..6), B = {7..27} (21 transitive triangles)
def check_n28_tournament():
    qr = {(x*x) % 7 for x in range(1, 7)}
    P7_out = [0]*7
    for u in range(7):
        for v in range(7):
            if u != v and ((v - u) % 7) in qr:
                P7_out[u] |= (1 << v)
    tris = []
    for a in range(7):
        for b in range(7):
            if (P7_out[a] >> b) & 1:
                for c in range(7):
                    if ((P7_out[a] >> c) & 1) and ((P7_out[b] >> c) & 1):
                        tris.append((1 << a) | (1 << b) | (1 << c))
    assert len(tris) == 21
    n = 28
    out_m = [0]*n
    in_m = [0]*n
    def add(u, v):
        out_m[u] |= (1 << v)
        in_m[v] |= (1 << u)
    for u in range(7):
        for v in range(7):
            if (P7_out[u] >> v) & 1:
                add(u, v)
    for i, tri in enumerate(tris):
        zi = 7 + i
        for a in range(7):
            if (tri >> a) & 1:
                add(zi, a)
            else:
                add(a, zi)
        for j in range(i + 1, 21):
            add(7 + j, zi)

    # Verify it's a valid tournament!
    for u in range(n):
        for v in range(u + 1, n):
            uv = (out_m[u] >> v) & 1
            vu = (out_m[v] >> u) & 1
            assert uv + vu == 1

    # Exact limit over all 7! = 5040 permutations of A followed by 7, 8, ..., 27!
    import itertools
    tot = Fraction(0)
    cnt = 0
    worst = Fraction(1)
    for perm in itertools.permutations(range(7)):
        S = 0
        for v in perm:
            if is_acyclic(n, in_m, S | (1 << v)):
                S |= (1 << v)
        for zi in range(7, 28):
            if is_acyclic(n, in_m, S | (1 << zi)):
                S |= (1 << zi)
        K = dag_kernel(n, out_m, in_m, S)
        cov = closed_out(out_m, K)
        w = Fraction(bin(cov & 0x7F).count("1"), 7)
        tot += w
        if w < worst:
            worst = w
        cnt += 1
    print(f"n=28 tournament (all 7!=5040 perms, limit E[f(N^+[K(S)])]): {tot/cnt} = {float(tot/cnt):.6f} (max/min = {worst})")

if __name__ == "__main__":
    check_n6_general()
    check_n28_tournament()
