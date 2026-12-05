import random
from fractions import Fraction
from audit_l259 import (
    bits, is_oriented, is_sc, alpha_le_2, n_plus_closed, n_pp_closed,
    all_is, all_qks, exact_lp_min_max
)
from probe_target2 import king_pairs, exact_lp_family

adj8 = [224, 57, 27, 113, 64, 212, 134, 30]
n = 8
qks = all_qks(adj8)
K = king_pairs(adj8)
t_qk, w_qk, mu_qk = exact_lp_family(adj8, qks)
t_K, w_K, mu_K = exact_lp_family(adj8, K)
print(f"Tight n=8: oriented={is_oriented(adj8)}, SC={is_sc(adj8)}, alpha<=2={alpha_le_2(adj8)}")
print(f"  #QKs={len(qks)}, #K={len(K)}")
print(f"  t_qk={t_qk}, w_qk={[str(x) for x in w_qk]}")
print(f"  t_K ={t_K},  w_K ={[str(x) for x in w_K]}")
print("  Support of mu_K:")
for Q, p in zip(K, mu_K):
    if p > 0:
        print(f"    Q={Q}: p={p}, N^+[Q]={bits(n_plus_closed(adj8, Q), n)}")

print("  Gbar edges of adj8:")
edges = []
for i in range(n):
    for j in range(i + 1, n):
        if not ((adj8[i] >> j) & 1) and not ((adj8[j] >> i) & 1):
            edges.append((i, j))
print("   ", edges)

print("\n=== Probing Delta(Gbar) <= 3 non-QK IS-maximizers ===")
rng = random.Random(12345)
non_qk_cases = 0
pi_not_qk = 0
no_dom_m0 = 0
b_x_m0_rescues = 0
b_x_m0_fails = 0

for trial in range(3000):
    n = rng.choice([7, 8, 9, 10])
    gbar = [0] * n
    deg = [0] * n
    all_e = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(all_e)
    for u, v in all_e:
        if deg[u] < 3 and deg[v] < 3 and (gbar[u] & gbar[v]) == 0 and rng.random() < 0.7:
            gbar[u] |= (1 << v)
            gbar[v] |= (1 << u)
            deg[u] += 1
            deg[v] += 1
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if not ((gbar[i] >> j) & 1):
                if rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
    if not is_sc(adj):
        continue
    ws = [[Fraction(1, n)] * n]
    rints = [rng.randint(0, 5) for _ in range(n)]
    if sum(rints) > 0:
        s = sum(rints)
        ws.append([Fraction(x, s) for x in rints])
    iss = all_is(adj)
    qks_set = set(all_qks(adj))
    for w in ws:
        best_cov = max(sum(w[v] for v in bits(n_plus_closed(adj, S), n)) for S in iss)
        max_iss = [S for S in iss if sum(w[v] for v in bits(n_plus_closed(adj, S), n)) == best_cov]
        if any(S in qks_set for S in max_iss):
            continue
        non_qk_cases += 1
        S = max_iss[0]
        U = [v for v in range(n) if not ((n_pp_closed(adj, S) >> v) & 1)]
        u_star = U[0]
        B = [v for v in range(n) if v != u_star and ((gbar[u_star] >> v) & 1)]
        assert len(B) == 3
        all_pi_qk = all(tuple(sorted((u_star, b))) in qks_set for b in B)
        if not all_pi_qk:
            pi_not_qk += 1
        M = [v for v in range(n) if ((n_pp_closed(adj, S) >> v) & 1) and not ((n_plus_closed(adj, S) >> v) & 1)]
        M_minus = [v for v in M if (adj[v] >> u_star) & 1]
        B_mask = sum(1 << b for b in B)
        M0 = [m for m in M_minus if (adj[m] & B_mask) == 0]
        M0_mask = sum(1 << m for m in M0)
        has_dom = (len(M0) == 0) or any(((1 << m) | (adj[m] & M0_mask)) == M0_mask for m in M0)
        if not has_dom:
            no_dom_m0 += 1
            cands = [tuple(sorted((u_star, b))) for b in B]
            for b in B:
                for m in M0:
                    if (gbar[b] >> m) & 1:
                        cands.append(tuple(sorted((b, m))))
            cands = [c for c in cands if c in qks_set]
            if cands and max(sum(w[v] for v in bits(n_plus_closed(adj, c), n)) for c in cands) >= Fraction(1, 2):
                b_x_m0_rescues += 1
            else:
                b_x_m0_fails += 1

print(f"Total non-QK IS-maximizers (Delta<=3): {non_qk_cases}")
print(f"  Some P_i={{u*,b_i}} NOT a QK: {pi_not_qk}")
print(f"  D[M^-_0] has NO out-dominating vertex: {no_dom_m0}")
print(f"    rescued by {{u*}}xB U BxM0: {b_x_m0_rescues}, fails: {b_x_m0_fails}")
