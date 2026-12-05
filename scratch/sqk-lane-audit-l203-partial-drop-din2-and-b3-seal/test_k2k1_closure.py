import itertools
import random
from fractions import Fraction
from check_k2k1_thm31 import kings, unreached, alpha_le_2, is_sf, all_qks, generate_remaining_k2k1

def check_b0_and_qks(insts):
    print("=== Auditing P'-SoS QK availability on 60 remaining-subcase K2+K1 instances ===")
    no_qk_1 = 0
    no_qk_2 = 0
    no_vstar_avoid_qk = 0
    for idx, (n, adj, b0, b1, b2, ks, U01, U02) in enumerate(insts):
        qks = all_qks(n, adj)
        q1 = [q for q in qks if b1 in q]
        q2 = [q for q in qks if b2 in q]
        if not q1:
            no_qk_1 += 1
        if not q2:
            no_qk_2 += 1
        # Check if for some v* in K, b1 or b2 has no v*-avoiding QK containing it
        for vstar in ks:
            q1_av = [q for q in q1 if vstar not in q]
            q2_av = [q for q in q2 if vstar not in q]
            if not q1_av or not q2_av:
                no_vstar_avoid_qk += 1
                if no_vstar_avoid_qk <= 3:
                    print(f"  Instance #{idx} (n={n}, B=({b0},{b1},{b2}), K={ks}): v*={vstar} blocks QK for b1(len={len(q1_av)}) or b2(len={len(q2_av)})")
                break
    print(f"Summary: no_qk_1={no_qk_1}, no_qk_2={no_qk_2}, instances with some v* blocking Q_b1 or Q_b2: {no_vstar_avoid_qk}/{len(insts)}")

def check_upgraded_thm31(insts):
    print("\n=== Testing Upgraded Thm 3.1 (dropping A1 <= N^-(b0) via {x, b0}) ===")
    sealed_old = 0
    sealed_no_A1 = 0
    sealed_with_z2 = 0
    still_esc = []
    for idx, (n, adj, b0, b1, b2, ks, U01, U02) in enumerate(insts):
        old_ok = any(
            all(((adj[z1] >> k) & 1) or ((adj[k] >> z1) & 1) for k in ks if k != z1)
            and all((adj[k] >> b0) & 1 for k in ks if (adj[k] >> z1) & 1)
            for z1 in U01
        )
        no_A1_ok = any(
            all(((adj[z1] >> k) & 1) or ((adj[k] >> z1) & 1) for k in ks if k != z1)
            for z1 in U01
        )
        if old_ok:
            sealed_old += 1
        if no_A1_ok:
            sealed_no_A1 += 1
        else:
            still_esc.append((idx, n, adj, b0, b1, b2, ks, U01, U02))
    print(f"Old Thm 3.1 (N1=empty & A1<=N^-(0)): {sealed_old}/{len(insts)}")
    print(f"Upgraded Thm 3.1 (ONLY N1=empty, A1 condition dropped!): {sealed_no_A1}/{len(insts)}")
    print(f"Remaining escapers (N1 != empty for ALL z1 in U01): {len(still_esc)}")
    for idx, n, adj, b0, b1, b2, ks, U01, U02 in still_esc[:10]:
        print(f"  Escaper #{idx}: n={n}, B=({b0},{b1},{b2}), K={ks}, U01={U01}, U02={U02}")
        for z1 in U01:
            N1 = [k for k in ks if k != z1 and not ((adj[z1] >> k) & 1) and not ((adj[k] >> z1) & 1)]
            A1 = [k for k in ks if (adj[k] >> z1) & 1]
            # check b0 -> y for y in N1
            N1_from_0 = [y for y in N1 if (adj[b0] >> y) & 1]
            print(f"    z1={z1}: N1={N1} (from b0: {N1_from_0}), A1={A1}, z1->b=({(adj[z1]>>b0)&1},{(adj[z1]>>b1)&1},{(adj[z1]>>b2)&1})")

if __name__ == "__main__":
    insts = generate_remaining_k2k1(100, seed=42)
    check_b0_and_qks(insts)
    check_upgraded_thm31(insts)
