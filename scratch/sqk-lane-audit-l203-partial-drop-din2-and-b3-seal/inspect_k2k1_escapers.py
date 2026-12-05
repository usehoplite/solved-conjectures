from fractions import Fraction
from check_k2k1_thm31 import kings, unreached, all_qks, generate_remaining_k2k1
from check_k2k1_exact_lp import solve_jss_exact

def main():
    insts = generate_remaining_k2k1(200, seed=42)
    escapers = []
    for idx, (n, adj, b0, b1, b2, ks, U01, U02) in enumerate(insts):
        no_A1_ok = any(
            all(((adj[z1] >> k) & 1) or ((adj[k] >> z1) & 1) for k in ks if k != z1)
            for z1 in U01
        )
        if not no_A1_ok:
            escapers.append((idx, n, adj, b0, b1, b2, ks, U01, U02))
    print(f"Out of {len(insts)} remaining-subcase K2+K1 instances, {len(escapers)} have N1 != empty for ALL z1 in U01.")
    # Check if ANY of these escapers has:
    # (a) N1^+ = {y in N1 : b0 -> y} == empty for some z1 in U01?
    # (b) z1 non-adj b0 (so Q* = {z1, b0} covers N1^+ automatically!)?
    # (c) z2 in U02 with N2 == empty (symmetric!)?
    n1plus_empty_or_z1_nonadj_0 = 0
    z2_n2_empty = 0
    still_hard = []
    for idx, n, adj, b0, b1, b2, ks, U01, U02 in escapers:
        ok_a = False
        for z1 in U01:
            N1 = [k for k in ks if k != z1 and not ((adj[z1] >> k) & 1) and not ((adj[k] >> z1) & 1)]
            N1_plus = [y for y in N1 if (adj[b0] >> y) & 1]
            z1_to_b0 = (adj[z1] >> b0) & 1
            if (not N1_plus) or (not z1_to_b0):
                ok_a = True
                break
        ok_z2 = any(
            all(((adj[z2] >> k) & 1) or ((adj[k] >> z2) & 1) for k in ks if k != z2)
            for z2 in U02
        )
        if ok_a:
            n1plus_empty_or_z1_nonadj_0 += 1
        if ok_z2:
            z2_n2_empty += 1
        if not ok_a:
            still_hard.append((idx, n, adj, b0, b1, b2, ks, U01, U02))
    print(f"  Sealed by N1^+ = empty OR z1 non-adj b0 (using Q*_y={{z1,y}} + P'-SoS): {n1plus_empty_or_z1_nonadj_0}/{len(escapers)}")
    print(f"  Has z2 in U02 with N2 = empty: {z2_n2_empty}/{len(escapers)}")
    print(f"  Still remaining (z1->b0 AND N1^+ != empty for all z1 in U01): {len(still_hard)}/{len(escapers)}")
    for idx, n, adj, b0, b1, b2, ks, U01, U02 in still_hard[:8]:
        print(f"\n  Hard escaper #{idx}: n={n}, B=({b0},{b1},{b2}), K={ks}, U01={U01}, U02={U02}")
        for z1 in U01:
            N1 = [k for k in ks if k != z1 and not ((adj[z1] >> k) & 1) and not ((adj[k] >> z1) & 1)]
            N1_plus = [y for y in N1 if (adj[b0] >> y) & 1]
            A1 = [k for k in ks if (adj[k] >> z1) & 1]
            # check if b0 is non-adj to any k in K
            non_b0 = [k for k in ks if not ((adj[b0] >> k) & 1) and not ((adj[k] >> b0) & 1)]
            print(f"    z1={z1}: N1={N1}, N1+={N1_plus}, A1={A1}, K\\N[b0]={non_b0}, z1->b=({(adj[z1]>>b0)&1},{(adj[z1]>>b1)&1},{(adj[z1]>>b2)&1})")
            # check arcs between N1+ and {b1, b2}
            for y in N1_plus:
                print(f"      y={y} in N1+: b0->y={(adj[b0]>>y)&1}, y->b0={(adj[y]>>b0)&1}, y->b1={(adj[y]>>b1)&1}, b1->y={(adj[b1]>>y)&1}, y->b2={(adj[y]>>b2)&1}, b2->y={(adj[b2]>>y)&1}")

if __name__ == "__main__":
    main()
