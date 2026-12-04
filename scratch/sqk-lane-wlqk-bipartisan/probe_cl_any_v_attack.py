from fractions import Fraction
from itertools import product
from exact_lp import (
    solve_max_min_game, build_blowup
)

adj_t10 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]

print("=== 1. Check T34_A5_CE with exact blowup [1,1,5,5,1,1,5,5,5,5] and search smaller CL1-WLQK < 1/2 ===")


def cl1_wlqk_tournament(n, adj):
    reach = set()
    for u in range(n):
        in_u = [v for v in range(n) if (adj[v] >> u) & 1]
        in_u_mask = sum(1 << v for v in in_u)
        for x in in_u:
            n1 = ((1 << x) | adj[x]) & in_u_mask
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                n2 |= (adj[y] & in_u_mask)
                m ^= lsb
            if n2 == in_u_mask:
                reach.add(x)
    reach_list = sorted(reach)
    non_reach = [v for v in range(n) if v not in reach]
    A = [[Fraction(1) if (v == x or ((adj[x] >> v) & 1)) else Fraction(0) for v in range(n)] for x in reach_list]
    val_cov, mu, w_opt = solve_max_min_game(A)
    return val_cov, non_reach, w_opt


for name, sizes in [
    ("T32 (blowup [1,1,5,5,1,1,5,5,3,5])", [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]),
    ("T34 (blowup [1,1,5,5,1,1,5,5,5,5])", [1, 1, 5, 5, 1, 1, 5, 5, 5, 5]),
    ("T22 (blowup [1,1,3,3,1,1,3,3,3,3])", [1, 1, 3, 3, 1, 1, 3, 3, 3, 3]),
    ("T28 (blowup [1,1,5,3,1,1,5,3,3,5])", [1, 1, 5, 3, 1, 1, 5, 3, 3, 5]),
    ("T30 (blowup [1,1,5,5,1,1,5,3,3,5])", [1, 1, 5, 5, 1, 1, 5, 3, 3, 5]),
]:
    n, adj, _ = build_blowup(10, adj_t10, sizes)
    val_cov, non_reach, w_opt = cl1_wlqk_tournament(n, adj)
    print(f"{name:40s}: n={n:2d}, non_reach={non_reach}, val_CL1_WLQK={val_cov} ({float(val_cov):.6f}) {'< 1/2!!' if val_cov < Fraction(1,2) else ''}")

best_n = 99
active = [2, 3, 6, 7, 8, 9]
for vals in product([1, 3, 5], repeat=6):
    sizes = [1] * 10
    for idx, v in zip(active, vals):
        sizes[idx] = v
    tot = sum(sizes)
    if tot >= best_n:
        continue
    n, adj, _ = build_blowup(10, adj_t10, sizes)
    val_cov, non_reach, _ = cl1_wlqk_tournament(n, adj)
    if val_cov < Fraction(1, 2):
        best_n = tot
        print(f"  NEW SMALLER T10 BLOWUP CE: n={tot}, sizes={sizes}, val_CL1_WLQK={val_cov} ({float(val_cov):.6f}), non_reach={non_reach}")

print("\n=== 2. Bridge Sets of z=12 in T32 for Back-Arc Attack on CL-Any-V ===")
nU, adjU, _ = build_blowup(10, adj_t10, [1, 1, 5, 5, 1, 1, 5, 5, 3, 5])
val_cov32, non_reach32, w_opt32 = cl1_wlqk_tournament(nU, adjU)
z = non_reach32[0]
out_z = [u for u in range(nU) if (adjU[z] >> u) & 1]
in_z = [u for u in range(nU) if (adjU[u] >> z) & 1]
print(f"T32: z={z}, |out_z|={len(out_z)}, |in_z|={len(in_z)}")
bridge_sets = [(w, [u for u in out_z if (adjU[u] >> w) & 1]) for w in in_z]
bridge_sets.sort(key=lambda x: len(x[1]))
print("  Top 5 smallest bridge sets:", bridge_sets[:5])
for i in range(min(10, len(bridge_sets))):
    for j in range(i + 1, min(10, len(bridge_sets))):
        if not (set(bridge_sets[i][1]) & set(bridge_sets[j][1])):
            print(f"  DISJOINT bridge sets found! w1={bridge_sets[i][0]} B1={bridge_sets[i][1]} ; w2={bridge_sets[j][0]} B2={bridge_sets[j][1]}")
            break
    else:
        continue
    break
