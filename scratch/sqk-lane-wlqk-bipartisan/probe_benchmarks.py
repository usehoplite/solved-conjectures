from fractions import Fraction
from exact_lp import (
    solve_max_min_game, enumerate_qks, cl_lift, out_closed, out_two_closed,
    compute_val_wlqk, compute_val_fsqk, compute_bipartisan,
    build_circulant, build_paley, build_blowup, in_mask
)


def check_cl1_and_wlqk(name: str, n: int, adj: list):
    qks = enumerate_qks(n, adj)
    val_w, mu_w, w_w, _ = compute_val_wlqk(n, adj, qks)
    full = (1 << n) - 1
    cl1_set = set()
    for v in range(n):
        rem = full & ~out_closed(n, adj, 1 << v)
        for Qp in enumerate_qks(n, adj, rem):
            cl1_set.add(cl_lift(n, adj, 1 << v, Qp))
    cl1_list = sorted(cl1_set)
    val_cl1, mu_cl1, w_cl1, _ = compute_val_wlqk(n, adj, cl1_list)

    print(f"{name:14s} (n={n:2d}): |Q|={len(qks):4d}, |CL1|={len(cl1_list):4d}, "
          f"val_WLQK={str(val_w):8s} ({float(val_w):.5f}), "
          f"val_CL1={str(val_cl1):8s} ({float(val_cl1):.5f})")
    if val_w <= Fraction(4, 7):
        supp_mu = [(bin(qks[i]).count('1'), [v for v in range(n) if (qks[i] >> v) & 1], str(mu_w[i]))
                   for i in range(len(qks)) if mu_w[i] > 0]
        print(f"   mu* support ({len(supp_mu)} QKs): {supp_mu[:8]}")
        print(f"   w* = {[str(x) for x in w_w]}")


print("=== 1. Benchmark Plain WLQK & 1-Step CL-Inductive WLQK ===")
check_cl1_and_wlqk("C_3", 3, build_circulant(3, [1]))
check_cl1_and_wlqk("C_4", 4, build_circulant(4, [1]))
check_cl1_and_wlqk("C_5", 5, build_circulant(5, [1]))
check_cl1_and_wlqk("C_5(1,2)", 5, build_circulant(5, [1, 2]))
check_cl1_and_wlqk("Paley_7", 7, build_paley(7))

adj_g6_pl1 = [0] * 6
for i in range(3):
    adj_g6_pl1[i] |= (1 << ((i + 1) % 3)) | (1 << (3 + i))
    adj_g6_pl1[3 + i] |= (1 << ((i + 1) % 3))
check_cl1_and_wlqk("G6_PL1", 6, adj_g6_pl1)

adj_t10 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
check_cl1_and_wlqk("T10_Base", 10, adj_t10)
check_cl1_and_wlqk("Paley_11", 11, build_paley(11))

print("\n=== 2. Reconstruct & Verify T32_A5_CE and T34_A5_CE ===")


def in_kings(n, adj):
    res = []
    for z in range(n):
        ok = True
        for u in range(n):
            if u == z or ((adj[u] >> z) & 1):
                continue
            if not any(((adj[u] >> w) & 1) and ((adj[w] >> z) & 1) for w in range(n)):
                ok = False
                break
        if ok:
            res.append(z)
    return res


ik10 = in_kings(10, adj_t10)
print("T10 in_kings:", ik10, "non-in-kings:", [i for i in range(10) if i not in ik10])
n_ik = len(ik10)
sub_adj = [0] * n_ik
for a in range(n_ik):
    for b in range(n_ik):
        if (adj_t10[ik10[a]] >> ik10[b]) & 1:
            sub_adj[a] |= (1 << b)
p_ik = compute_bipartisan(n_ik, sub_adj)
print("p_K on T10[K_in]:", [(ik10[a], str(p_ik[a])) for a in range(n_ik) if p_ik[a] > 0])

sizes32 = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]
n32, adj32, grp32 = build_blowup(10, adj_t10, sizes32)
ik32 = set(in_kings(n32, adj32))
print(f"T32: |U|={n32}, |K_in|={len(ik32)}/{n32}, non-in-kings={[v for v in range(n32) if v not in ik32]}")

pairs_32 = []
for u in range(n32):
    in_u = [v for v in range(n32) if (adj32[v] >> u) & 1]
    in_u_mask = sum(1 << v for v in in_u)
    for x in in_u:
        n1 = ((1 << x) | adj32[x]) & in_u_mask
        n2 = n1
        m = n1
        while m:
            lsb = m & -m
            y = lsb.bit_length() - 1
            n2 |= (adj32[y] & in_u_mask)
            m ^= lsb
        if n2 == in_u_mask:
            pairs_32.append((u, x))

reachable_x = sorted(set(x for (_, x) in pairs_32))
non_reach = [v for v in range(n32) if v not in reachable_x]
print(f"T32: # of (u,x) 2-king lifts = {len(pairs_32)} (expected 284!)")
print(f"T32: |reachable_x| = {len(reachable_x)}/32, non_reachable = {non_reach}")

A_a5 = []
for x in reachable_x:
    row = [Fraction(1) if (v == x or ((adj32[x] >> v) & 1)) else Fraction(0) for v in range(n32)]
    A_a5.append(row)
val_cov, mu_x, w_opt = solve_max_min_game(A_a5)
a5_exact = Fraction(1) - val_cov
supp_w = [v for v in range(n32) if w_opt[v] > 0]
print(f"T32: |supp(w_opt)| = {len(supp_w)} (expected 30!), LP-exact A5-pruned(opt-IS) = {a5_exact} ({float(a5_exact):.6f}) [expected 443/884]")
for z in non_reach:
    cov_z = sum(w_opt[v] for v in range(n32) if v == z or ((adj32[z] >> v) & 1))
    print(f"   Direct lift from non-reachable z={z}: w(F* cap Q) = {Fraction(1) - cov_z} ({float(Fraction(1)-cov_z):.6f}) [expected 72/221]")
