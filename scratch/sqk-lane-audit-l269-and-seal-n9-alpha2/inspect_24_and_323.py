from fractions import Fraction
import itertools
from explore import all_qks, exact_wlqk_lp
from probe_all import exact_lp_with_constraint

def inspect_24():
    c_BM = [0, 0, Fraction(1,2), Fraction(1,2), Fraction(1,2), 1, 1, 1]
    aM_reps = [0b000, 0b001, 0b011, 0b111]
    fails_by_aM = {aM: 0 for aM in aM_reps}
    fails_aM0_with_aB = 0
    total_by_aM = {aM: 0 for aM in aM_reps}

    for aM in aM_reps:
        for bm_code in itertools.product((0, 1, 2), repeat=9):
            r1 = bm_code[3:6] + bm_code[6:9] + bm_code[0:3]
            r2 = bm_code[6:9] + bm_code[0:3] + bm_code[3:6]
            if bm_code > r1 or bm_code > r2:
                continue
            if aM in (0b000, 0b111):
                is_min = True
                for db in range(3):
                    for dm in range(3):
                        if db == 0 and dm == 0:
                            continue
                        rot = tuple(bm_code[3*((i+db)%3) + (j+dm)%3] for i in range(3) for j in range(3))
                        if rot < bm_code:
                            is_min = False
                            break
                    if not is_min:
                        break
                if not is_min:
                    continue
            ok_din = True
            for j in range(3):
                in_from_a = (aM >> j) & 1
                in_from_B = sum(1 for i in range(3) if bm_code[3*i + j] == 1)
                if in_from_a + in_from_B == 0:
                    ok_din = False
                    break
            if not ok_din:
                continue
            total_by_aM[aM] += 1
            n = 8
            adj = [0]*n
            adj[0] |= (1 << 1)
            for j in range(3):
                adj[5+j] |= (1 << 0)
                if (aM >> j) & 1:
                    adj[1] |= (1 << (5+j))
            adj[2] |= (1 << 3); adj[3] |= (1 << 4); adj[4] |= (1 << 2)
            adj[5] |= (1 << 6); adj[6] |= (1 << 7); adj[7] |= (1 << 5)
            for i in range(3):
                for j in range(3):
                    c = bm_code[3*i + j]
                    if c == 1:
                        adj[2+i] |= (1 << (5+j))
                    elif c == 2:
                        adj[5+j] |= (1 << (2+i))
            qks = all_qks(n, adj)
            qks_0 = [(q, c) for (q, c) in qks if not ((q >> 1) & 1)]
            t_bm, _, _ = exact_lp_with_constraint(n, qks_0, [(c_BM, Fraction(1, 2))])
            if t_bm < Fraction(1, 2):
                fails_by_aM[aM] += 1
                if aM == 0b000:
                    # Test adding ANY single arc a* -> b0 (since D is SC and a* has no arcs to M^-, A must have an arc to B!)
                    # Check all 3 choices of b_i
                    any_fail = False
                    for bi in range(3):
                        adj_b = list(adj)
                        adj_b[1] |= (1 << (2 + bi))
                        qks_b = [(q, c) for (q, c) in all_qks(n, adj_b) if not ((q >> 1) & 1)]
                        t_b, _, _ = exact_lp_with_constraint(n, qks_b, [(c_BM, Fraction(1, 2))])
                        if t_b < Fraction(1, 2):
                            any_fail = True
                    if any_fail:
                        fails_aM0_with_aB += 1

    print("Total by aM:", {f"{k:03b}": v for k, v in total_by_aM.items()})
    print("Fails under w_u+w_a+w_B/2 >= 1/2 by aM:", {f"{k:03b}": v for k, v in fails_by_aM.items()})
    print("Fails at aM=000 even with one a*->b arc:", fails_aM0_with_aB)

if __name__ == "__main__":
    inspect_24()
