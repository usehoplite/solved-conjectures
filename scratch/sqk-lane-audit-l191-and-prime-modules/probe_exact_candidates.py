from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t
from probe_relaxed_hd import solve_relaxed_hd, is_sc

def from_masks(n, masks):
    return [{v for v in range(n) if (masks[u] >> v) & 1} for u in range(n)]

# 1. Check the exact candidates from probe_l192.cpp
cands = [
    ("n5_sc1_v1", 5, [28, 1, 2, 6, 12], 1),
    ("n5_sc0_v3", 5, [12, 21, 0, 2, 1], 3),
    ("n8_sc1_v4", 8, [192, 72, 1, 65, 129, 72, 148, 38], 4),
    ("n8_all_sc1", 8, [80, 160, 3, 128, 14, 144, 20, 80], None),
]
for name, n, masks, v in cands:
    adj = from_masks(n, masks)
    qks = find_qks(n, adj)
    if v is not None:
        val = solve_relaxed_hd(n, qks, v, Fraction(1, 2))
        print(f"{name}: exact relaxed_hd(v={v}) = {val} (#QKs={len(qks)})")
    else:
        vals = [solve_relaxed_hd(n, qks, u, Fraction(1, 2)) for u in range(n)]
        print(f"{name}: exact min_u relaxed_hd(u) = {min(vals)} (#QKs={len(qks)})")

# 2. Check T4+(2->z) for ALL vertices v in relaxed_hd
T4z_adj = [{1, 2}, {2, 3}, {3, 4}, {0}, set()]
qks_t4z = find_qks(5, T4z_adj)
print("\nT4+(2->z) exact relaxed_hd for each v:", [solve_relaxed_hd(5, qks_t4z, v, Fraction(1, 2)) for v in range(5)])

# 3. Check D4 for ALL vertices v in relaxed_hd
D4_adj = [{1, 3}, {2}, {0}, {1}]
qks_d4 = find_qks(4, D4_adj)
print("D4 exact relaxed_hd for each v:", [solve_relaxed_hd(4, qks_d4, v, Fraction(1, 2)) for v in range(4)])

# 4. Check D4[v2 <- H] for ALL 4-vertex source-bearing H (e.g. s -> C3, C3 -> s, s + C3, K2-> + I2, etc.)
H_list = [
    ("K2->", 2, [{1}, set()]),
    ("s+C3", 4, [set(), {2}, {3}, {1}]),
    ("C3->s", 4, [set(), {2, 0}, {3, 0}, {1, 0}]),
    ("s->C3", 4, [{1, 2, 3}, {2}, {3}, {1}]),
    ("s+P7", 8, [set()] + [{(i + d) % 7 + 1 for d in (1, 2, 4)} for i in range(7)]),
]
print("\nD4[v2 <- H] exact JSS:")
for name, nH, adjH in H_list:
    N, adj = substitute(4, D4_adj, 2, nH, adjH)
    qks = find_qks(N, adj)
    t_jss, _ = solve_lp_max_t(N, qks, "jss")
    print(f"  D4[v2 <- {name}] (N={N}, #QKs={len(qks)}): jss = {t_jss}")

# 5. Check D10 (T5 + 5 private vertices from Lane 191)
# Wait: let's construct D10 = regular T5 (circulant C5(1,2)) + 5 private vertices z_i with i -> z_i -> (i+1)?
# No, let's check DMK(P7) first (n=14, #QKs=57)!
P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
dmk_adj = [set() for _ in range(14)]
for i in range(7):
    for j in P7_adj[i]:
        dmk_adj[i].add(j)
    dmk_adj[i].add(7 + i)
    dmk_adj[7 + i].add(i)
qks_dmk = find_qks(14, dmk_adj)
print(f"\nDMK(P7) (n=14, #QKs={len(qks_dmk)}):")
print("  relaxed_hd(v=0 in P7) =", solve_relaxed_hd(14, qks_dmk, 0, Fraction(1, 2)))
print("  relaxed_hd(v=7 in K)  =", solve_relaxed_hd(14, qks_dmk, 7, Fraction(1, 2)))
