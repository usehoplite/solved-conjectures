from fractions import Fraction
from check_k2k1_thm31 import kings, unreached, all_qks, generate_remaining_k2k1
from check_k2k1_exact_lp import solve_jss_exact

def main():
    insts = generate_remaining_k2k1(200, seed=42)
    for target_idx in [112, 161, 164]:
        n, adj, b0, b1, b2, ks, U01, U02 = insts[target_idx]
        qks = all_qks(n, adj)
        t_star = solve_jss_exact(n, adj, qks)
        print(f"=== Hard escaper #{target_idx}: n={n}, B=({b0},{b1},{b2}), K={ks}, U01={U01}, U02={U02}, t*={t_star} ===")
        print("  QKs:", qks)
        z1 = U01[0]
        N1 = [k for k in ks if k != z1 and not ((adj[z1] >> k) & 1) and not ((adj[k] >> z1) & 1)]
        A1 = [k for k in ks if (adj[k] >> z1) & 1]
        print(f"  z1={z1}, N1={N1}, A1={A1}")
        for u in range(n):
            outs = [v for v in range(n) if (adj[u] >> v) & 1]
            print(f"    {u} -> {outs}")

if __name__ == "__main__":
    main()
