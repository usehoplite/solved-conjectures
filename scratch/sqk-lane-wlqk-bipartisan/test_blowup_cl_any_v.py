from fractions import Fraction
from exact_lp import solve_max_min_game, build_blowup

# Verify the exact T10 blowup where ALL 7 active vertices (including z=4!) are blown up,
# AND verify the Oriented 3-Cycle Bridge Gadget + B-Tournament refutation of CL-Any-V!
adj_t10 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]

def check_all7_blowup(m_other, m_z):
    # Active vertices of T10 are [2,3,4,6,7,8,9] where 4 is the non-CL1-reachable vertex!
    # Inactive vertices [0,1,5] have size 1.
    sizes = [1, 1, m_other, m_other, m_z, 1, m_other, m_other, m_other, m_other]
    n, adj, grp = build_blowup(10, adj_t10, sizes)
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
    # Instead of solving huge LP for large n, test explicit symmetric weight:
    # In T10, exact asymptotic optimal weight on [2,3,4,6,7,8,9] is from T34_A5_CE (limit 18/35)!
    # Let's compute exact LP on quotient (10 groups) or directly for small n!
    # Wait: for m_other=5, m_z=3, n = 3+30+3 = 36, LP is 33x36 (takes <0.1s!).
    # Even better: use the 10-group quotient weights!
    # Wait: by symmetry of the regular tournament C_m inside each blown-up group, the optimal w is CONSTANT on each group!
    # So the LP ONLY HAS 10 COLUMNS (one per group) and <= 10 ROWS (one per reachable group)!!
    reach_grps = sorted(set(grp[x] for x in reach_list))
    A_q = []
    for g in reach_grps:
        # Pick any rep x in group g
        x = next(v for v in reach_list if grp[v] == g)
        row = []
        for h in range(10):
            # fraction of group h in N^+[x]
            if h == g:
                row.append(Fraction(sizes[g] + 1, 2 * sizes[g]))
            elif (adj_t10[g] >> h) & 1:
                row.append(Fraction(1))
            else:
                row.append(Fraction(0))
        A_q.append(row)
    val_cov, _, W_grp = solve_max_min_game(A_q)
    # Weight of a SINGLE vertex in group 4 (non-reachable group) is W_grp[4] / m_z!
    w_single_z = W_grp[4] / m_z
    gap = Fraction(1, 2) - val_cov
    print(f"m_other={m_other:2d}, m_z={m_z:2d} (nU={n:3d}): non_reach_cnt={len(non_reach)}, "
          f"val_CL1={val_cov} ({float(val_cov):.6f}), gap={gap} ({float(gap):.6f}), "
          f"w(single z_j)={w_single_z} ({float(w_single_z):.6f}), "
          f"val_CL1 + w(single z_j) = {val_cov + w_single_z} ({float(val_cov + w_single_z):.6f}) "
          f"{'< 1/2!! REFUTES CL-Any-V!!' if val_cov + w_single_z < Fraction(1,2) else ''}")

for mo, mz in [(5, 3), (7, 5), (9, 7), (11, 9), (11, 11), (13, 13), (15, 13)]:
    check_all7_blowup(mo, mz)
