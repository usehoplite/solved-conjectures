#!/usr/bin/env python3
from fractions import Fraction
from itertools import combinations, product

# For a vertex v with k = d^-(v) in {1,2,3,4} and in-neighbors p_1, ..., p_k:
# Each p_i has:
#   - d_i = d^+(p_i) in {1, 2} (worst case for d+>=2 is d+=2)
#   - if d_i == 1: is p_i in V_1 (d^-(p_i)=1)? If so, p_i sends -1 to v!
#     Wait: if d^-(p_i) >= 2, what can |A(p_i)| be? Still <= 4!
#   - A(p_i) is a subset of size r_i in {0..4}, with p_i not in A(p_i).
# Let's check for small universe of external vertices (plus {v, p_1..p_k}):
# Notice we only care about how A(p_i) intersect each other and {v, p_1..p_k}!
# Specifically, let's check all (k, (d_i), (r_i)) with maximal overlap of A(p_i) (which maximizes Phi_loc(v))!

def max_phi_for_profile(k, d_tuple, v1_flags, allow_in_Nv=True):
    # Suppose a1(v) = 1 (so v not in union A(p_i)), and we want to maximize:
    #   sum_{i=1}^k |A(p_i)| / d_i - k - |union A(p_i) \ {p_1..p_k}| - sum(v1_flags)
    # For a fixed set of sizes r_i in {0..4}, to MAXIMIZE this we want |union A(p_i) \ {p_1..p_k}| MINIMIZED.
    # Wait: p_i not in A(p_i), and in an oriented graph:
    # Can p_j in A(p_i) AND p_i in A(p_j)?
    # p_j in A(p_i) => p_i in S(p_j) => N^-(p_i) <= N^+(p_j).
    # Let's first ignore oriented constraints on p_j in A(p_i) and just see what's upper-bounded!
    # To minimize |union \ {p_1..p_k}|: put as many elements of A(p_i) as possible into {p_1..p_k} \ {p_i},
    # and overlap all remaining external elements into a single pool {e_1, e_2, e_3, e_4}!
    best = Fraction(-999)
    best_cfg = None
    # Each A(p_i) has r_i_int elements in {p_1..p_k}\{p_i} (at most k-1) and r_i_ext external elements (overlapping from {e_1..e_4})
    # Wait: if allow_in_Nv is True, max overlap puts ALL external elements into {e_1, ..., e_{max r_i_ext}}.
    # So |union \ {p_1..p_k}| = max_i r_i_ext!
    for r_tuple in product(range(5), repeat=k):
        # For each i, to minimize max_i r_i_ext, put min(r_i, k-1) into {p_1..p_k}\{p_i} (if allow_in_Nv)
        if allow_in_Nv:
            r_ext = [max(0, r_tuple[i] - (k - 1)) for i in range(k)]
        else:
            r_ext = list(r_tuple)
        T_inv_min = max(r_ext)
        val = sum(Fraction(r_tuple[i], d_tuple[i]) for i in range(k)) - k - T_inv_min
        val_v1 = val - sum(v1_flags)
        if val_v1 > best:
            best = val_v1
            best_cfg = (r_tuple, T_inv_min, val, val_v1)
    return best, best_cfg

print("=== Check 1: d_i >= 2 (sanity check vs Lane 103) ===")
for k in range(1, 5):
    b, cfg = max_phi_for_profile(k, (2,)*k, (0,)*k, allow_in_Nv=True)
    print(f"k={k}, all d+=2 (unconstrained p_j in A(p_i)): max={b}, cfg={cfg}")

print("\n=== Check 2: Allowing d_i = 1 WITH v1 transfer (-1 per d+=1,d-=1) and NO p_j in A(p_i) ===")
for k in range(1, 5):
    for q in range(1, k + 1):
        d_t = (1,)*q + (2,)*(k-q)
        v1_t = (1,)*q + (0,)*(k-q)
        b, cfg = max_phi_for_profile(k, d_t, v1_t, allow_in_Nv=False)
        print(f"k={k}, q={q} leaves (v1=-1 each, no Nv-hit): max={b}, cfg={cfg}")

print("\n=== Check 3: Allowing d_i = 1 WITH v1 transfer (-1 per d+=1,d-=1) AND Nv-hit ===")
for k in range(1, 5):
    for q in range(1, k + 1):
        d_t = (1,)*q + (2,)*(k-q)
        v1_t = (1,)*q + (0,)*(k-q)
        b, cfg = max_phi_for_profile(k, d_t, v1_t, allow_in_Nv=True)
        print(f"k={k}, q={q} leaves (v1=-1 each, WITH Nv-hit): max={b}, cfg={cfg}")
