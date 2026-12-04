from fractions import Fraction
from exact_lp import (
    closed_out_nbrs,
    is_oriented,
    is_source_free,
    solve_lp_min_max_game,
)
from probe_noncl_wlqk import all_qks, alpha_le_k, solve_bipartisan


def inspect(name, adj):
    n = len(adj)
    qks = all_qks(n, adj)
    a = 1
    while not alpha_le_k(n, adj, a):
        a += 1
    print(f"\n=== {name} (n={n}, ori={is_oriented(n, adj)}, sf={is_source_free(n, adj)}, alpha={a}, |Q|={len(qks)}) ===")
    m = len(qks)
    n1s = [closed_out_nbrs(n, adj, Q) for Q in qks]
    B = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            sij = 1 if (qks[j] & ~n1s[i]) == 0 else 0
            sji = 1 if (qks[i] & ~n1s[j]) == 0 else 0
            B[i][j] = Fraction(sij - sji)
            B[j][i] = -B[i][j]
    mu = solve_bipartisan(m, B)
    covs = [sum(mu[i] for i in range(m) if (n1s[i] >> v) & 1) for v in range(n)]
    print(f"  B_sub mu support size = {sum(1 for x in mu if x > 0)}, min_cov = {min(covs)} ({float(min(covs)):.6f})")
    print(f"  vertex coverages = {[str(c) for c in covs]}")
    for i in range(m):
        if mu[i] > 0:
            verts = [u for u in range(n) if (qks[i] >> u) & 1]
            print(f"    Q={verts} (mu={mu[i]}): N^+[Q]={[u for u in range(n) if (n1s[i]>>u)&1]}")

    # Check true Plain WLQK value!
    A = [[Fraction(1) if ((n1s[i] >> v) & 1) else Fraction(0) for v in range(n)] for i in range(m)]
    val_wlqk, w_star, mu_star = solve_lp_min_max_game(A)
    print(f"  True Plain WLQK val = {val_wlqk} ({float(val_wlqk):.6f})")

    # Also check B_frac(Q1, Q2) = |Q2 cap N^+[Q1]|/|Q2| - |Q1 cap N^+[Q2]|/|Q1|
    # AND B_n1(Q1, Q2) = |N^+[Q1] \ N^+[Q2]| - |N^+[Q2] \ N^+[Q1]|? No, test B_frac and B_dom_ratio!
    B_frac = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        si = qks[i].bit_count()
        for j in range(i + 1, m):
            sj = qks[j].bit_count()
            fij = Fraction((qks[j] & n1s[i]).bit_count(), sj)
            fji = Fraction((qks[i] & n1s[j]).bit_count(), si)
            B_frac[i][j] = fij - fji
            B_frac[j][i] = -B_frac[i][j]
    mu_f = solve_bipartisan(m, B_frac)
    covs_f = [sum(mu_f[i] for i in range(m) if (n1s[i] >> v) & 1) for v in range(n)]
    print(f"  B_frac min_cov = {min(covs_f)} ({float(min(covs_f)):.6f})")


def main():
    inspect("G9_Bsub_CE (ori)", [268, 385, 42, 162, 199, 130, 296, 64, 28])
    inspect("G11_Bsub_CE (digon)", [248, 1012, 1889, 7, 556, 1285, 1039, 1613, 1621, 491, 460])


if __name__ == "__main__":
    main()
