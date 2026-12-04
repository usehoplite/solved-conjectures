from fractions import Fraction
from exact_lp import (
    build_blowup,
    build_t10,
    build_t32,
    closed_out_nbrs,
    is_independent,
    is_oriented,
    is_qk,
    is_source_free,
    solve_lp_min_max_game,
    two_step_out_nbrs,
)
from test_t32_backarcs import min_qk_weight_in_sub, setup_t32


def check_w_zero_on_omitted(name, nU, adjU, omitted_z):
    fullU = (1 << nU) - 1
    cl1 = set()
    for v in range(nU):
        rem = fullU & ~closed_out_nbrs(nU, adjU, 1 << v)
        for x in range(nU):
            if not ((rem >> x) & 1):
                continue
            n1 = (adjU[x] & rem) | (1 << x)
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                n2 |= (adjU[y] & rem)
                m ^= lsb
            if n2 == rem:
                cl1.add(x)
    assert omitted_z not in cl1
    rows = sorted(cl1)
    cols = [u for u in range(nU) if u != omitted_z]
    A = []
    for x in rows:
        n1 = closed_out_nbrs(nU, adjU, 1 << x)
        A.append([Fraction(1) if ((n1 >> u) & 1) else Fraction(0) for u in cols])
    v, w_sub, _ = solve_lp_min_max_game(A)
    print(f"{name} with w({omitted_z})=0: val_CL1_WLQK = {v} ({float(v):.6f})")
    return v, cols, w_sub


def check_pruned_engines_on_D3():
    nU, adjU, w_star, supp = setup_t32()
    nQ = len(supp)
    nD = nU + nQ
    u_to_q = {u: nU + idx for idx, u in enumerate(supp)}
    wD = [Fraction(0)] * nD
    for u, q in u_to_q.items():
        wD[q] = w_star[u]
    adjD = [0] * nD
    for u in range(nU):
        adjD[u] = adjU[u]
    for u, q in u_to_q.items():
        adjD[u] |= (1 << q)
        if u != 12:
            adjD[q] |= (1 << 12)

    fullD = (1 << nD) - 1
    U_mask = (1 << nU) - 1
    Q0_mask = fullD ^ U_mask

    # Check pruned A5 on D3:
    # For u in U, rem = D - N^+[u].
    # For any Q' in Q(H_u), L_{u}(Q') has some x in U (or none) and some Q_sub subseteq Q0.
    # Pruning L_{u}(Q') to a QK F of D: we can keep the same x (or drop it), and keep a subset of Q_sub.
    # In fact, if Q' is a QK of H_u, let's check if ANY QK F of D with w(F) < 1/2 is a subset of L_{u}(Q')!
    # Even better: enumerate ALL minimal QKs of D3 with w(F) <= 1/2!
    # For each x in U (or None): find the best QK of D3 with Q cap U = {x}.
    print("\n--- Checking ALL QKs of D3 with w(F) <= 1/2 ---")
    good_qks = []
    for x in range(nU):
        w_x, q_x = min_qk_weight_in_sub(
            nD, adjD, U_mask, Q0_mask, wD, fullD, must_not_in_U=(U_mask & ~(1 << x))
        )
        if q_x is not None and (q_x & (1 << x)) and w_x <= Fraction(1, 2):
            good_qks.append((x, w_x, q_x))
    print(f"Found {len(good_qks)} U-vertices x with a D3-QK of weight <= 1/2:")
    for x, w_x, q_x in good_qks[:10]:
        print(f"  x={x} (12->x? {(adjU[12]>>x)&1}): w={w_x} ({float(w_x):.6f}), |Q cap Q0|={(q_x & Q0_mask).bit_count()}")

    # Check if ANY of those good QKs is contained in L_{u}(Q') for u in U (pruned A5)
    # Wait: for x in U \ {12}, x IS in Q_CL1(T32), so there exists u in U with x a king of T32 - N^+[u]!
    # In H_u = D3 - N^+[u], since x -> u, u is pruned from L_{u}(Q'), so L_{u}(Q') = Q'.
    # Wait: if q_1 in Q' (because q_1 is not 2-dominated by x in H_u), then Q' contains {x, q_1} U ...,
    # and pruning Q' in D3 drops q_12 (because q_1 -> 12 -> q_12 in D3!), giving weight <= 317/884!
    # Let's explicitly verify whether pruned A5 achieves 317/884 on D3:
    best_pruned_a5 = None
    for u in range(nU):
        rem = fullD & ~closed_out_nbrs(nD, adjD, 1 << u)
        # Take Q' in Q(H_u) containing x from good_qks
        for x, w_x, q_x in good_qks:
            if not ((rem >> x) & 1):
                continue
            # Check if x is a king of T32[rem & U_mask] (or {x} U ... is a QK of H_u)
            # Specifically, form Q'_cand = {x} U (all q in rem & Q0 not 2-dominated by x in H_u)
            # Wait: is Q'_cand a QK of H_u that is a SUPERSET of q_x?
            n1_x = (adjD[x] & rem) | (1 << x)
            n2_x = n1_x
            mm = n1_x
            while mm:
                l2 = mm & -mm
                n2_x |= (adjD[l2.bit_length() - 1] & rem)
                mm ^= l2
            req_Q = (rem & Q0_mask) & ~n2_x
            qp = (1 << x) | req_Q
            if is_independent(nD, adjD, qp):
                # Check if qp is a QK of H_u
                cn1 = qp
                mm = qp
                while mm:
                    l2 = mm & -mm
                    cn1 |= (adjD[l2.bit_length() - 1] & rem)
                    mm ^= l2
                cn2 = cn1
                mm = cn1
                while mm:
                    l2 = mm & -mm
                    cn2 |= (adjD[l2.bit_length() - 1] & rem)
                    mm ^= l2
                if cn2 == rem:
                    # L_{u}(qp) = qp (since x -> u)
                    if (q_x & ~qp) == 0:
                        if best_pruned_a5 is None or w_x < best_pruned_a5:
                            best_pruned_a5 = w_x
    print(f"On D3: A5-pruned (WITH D-pruning!) <= {best_pruned_a5} ({float(best_pruned_a5) if best_pruned_a5 else -1:.6f})")


def main():
    nU, adjU = build_t32()
    check_w_zero_on_omitted("T32", nU, adjU, 12)
    n0, adj0 = build_t10()
    n34, adj34 = build_blowup(n0, adj0, [1, 1, 5, 5, 1, 5, 5, 5, 1, 5])
    # Wait: in T10, part 4 is omitted; let's find omitted in T34 (uniform m=5 on active)
    n34u, adj34u = build_blowup(n0, adj0, [1, 1, 5, 5, 1, 1, 5, 5, 5, 5])
    check_w_zero_on_omitted("T34 (uniform m=5)", n34u, adj34u, 12)
    check_pruned_engines_on_D3()


if __name__ == "__main__":
    main()
