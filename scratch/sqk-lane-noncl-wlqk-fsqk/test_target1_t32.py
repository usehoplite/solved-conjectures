from fractions import Fraction
from exact_lp import (
    build_t32,
    closed_out_nbrs,
    in_mask,
    is_independent,
    is_oriented,
    is_qk,
    is_source_free,
    solve_lp_min_max_game,
    two_step_out_nbrs,
)


def main():
    nU, adjU = build_t32()
    assert nU == 32 and is_oriented(nU, adjU) and is_source_free(nU, adjU)

    fullU = (1 << nU) - 1
    kings = [u for u in range(nU) if two_step_out_nbrs(nU, adjU, 1 << u) == fullU]
    print(f"T32: |U|={nU}, |kings|={len(kings)}")

    cl1_singletons = set()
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
                assert (adjU[x] >> v) & 1
                cl1_singletons.add(x)

    omitted = [u for u in range(nU) if u not in cl1_singletons]
    print(f"|Q_CL1(T32)| = {len(cl1_singletons)}, omitted = {omitted}")
    assert omitted == [12]
    z = 12

    rows = sorted(cl1_singletons)
    A = []
    for x in rows:
        n1 = closed_out_nbrs(nU, adjU, 1 << x)
        A.append([Fraction(1) if ((n1 >> u) & 1) else Fraction(0) for u in range(nU)])
    val_cl1, w_star, _ = solve_lp_min_max_game(A)
    print(f"Exact val_CL1_WLQK(T32) = {val_cl1} ({float(val_cl1):.6f})")
    assert val_cl1 == Fraction(441, 884)
    supp = [u for u in range(nU) if w_star[u] > 0]
    print(f"|supp(w*)| = {len(supp)}, z=12 in supp? {z in supp}")
    n1_z = closed_out_nbrs(nU, adjU, 1 << z)
    w_n1_z = sum(w_star[u] for u in range(nU) if (n1_z >> u) & 1)
    print(f"w*(N^+[12]) = {w_n1_z} ({float(w_n1_z):.6f}), 1 - w*(N^+[12]) = {1 - w_n1_z}")

    in_z = [v for v in range(nU) if (adjU[v] >> z) & 1]
    out_z = [v for v in range(nU) if (adjU[z] >> v) & 1]
    print(f"|N^-(12)| = {len(in_z)}, |N^+(12)| = {len(out_z)}")
    for v in in_z:
        bridges = [b for b in out_z if (adjU[b] >> v) & 1]
        if len(bridges) <= 8:
            print(f"  v={v} (w*={w_star[v]}): bridges from N^+(12) = {bridges}")

    v_block = [v for v in in_z if v in supp][0]
    print(f"\n--- Testing SINGLE back-arc q_{v_block} -> 12 ---")
    nQ = len(supp)
    nD = nU + nQ
    u_to_q = {u: nU + idx for idx, u in enumerate(supp)}
    adjD = [0] * nD
    for u in range(nU):
        adjD[u] = adjU[u]
    for u, q in u_to_q.items():
        adjD[u] |= (1 << q)
    adjD[u_to_q[v_block]] |= (1 << z)

    assert is_oriented(nD, adjD) and is_source_free(nD, adjD)
    fullD = (1 << nD) - 1
    Q0_mask = ((1 << nQ) - 1) << nU
    U_mask = (1 << nU) - 1
    wD = [Fraction(0)] * nD
    for u, q in u_to_q.items():
        wD[q] = w_star[u]

    def weight(mask):
        s = Fraction(0)
        m = mask
        while m:
            lsb = m & -m
            s += wD[lsb.bit_length() - 1]
            m ^= lsb
        return s

    def all_qks_in_sub(sub_mask):
        qks = []
        sub_U = sub_mask & U_mask
        sub_Q = sub_mask & Q0_mask
        m = sub_U
        while m:
            lsb = m & -m
            x = lsb.bit_length() - 1
            m ^= lsb
            n1_x = (adjD[x] & sub_mask) | (1 << x)
            n2_x = n1_x
            mm = n1_x
            while mm:
                l2 = mm & -mm
                y = l2.bit_length() - 1
                n2_x |= (adjD[y] & sub_mask)
                mm ^= l2
            req_Q = sub_Q & ~n2_x
            cand = (1 << x) | req_Q
            if not is_independent(nD, adjD, cand):
                continue
            qb = u_to_q[v_block]
            cands = [cand]
            if ((sub_Q >> qb) & 1) and not ((cand >> qb) & 1):
                c2 = cand | (1 << qb)
                if is_independent(nD, adjD, c2):
                    cands.append(c2)
            for c in cands:
                cn1 = c
                mm = c
                while mm:
                    l2 = mm & -mm
                    y = l2.bit_length() - 1
                    cn1 |= (adjD[y] & sub_mask)
                    mm ^= l2
                cn2 = cn1
                mm = cn1
                while mm:
                    l2 = mm & -mm
                    y = l2.bit_length() - 1
                    cn2 |= (adjD[y] & sub_mask)
                    mm ^= l2
                if cn2 == sub_mask:
                    qks.append(c)
        if sub_Q:
            c = sub_Q
            cn1 = c
            mm = c
            while mm:
                l2 = mm & -mm
                y = l2.bit_length() - 1
                cn1 |= (adjD[y] & sub_mask)
                mm ^= l2
            cn2 = cn1
            mm = cn1
            while mm:
                l2 = mm & -mm
                y = l2.bit_length() - 1
                cn2 |= (adjD[y] & sub_mask)
                mm ^= l2
            if cn2 == sub_mask:
                qks.append(c)
        return qks

    best_2step = None
    num_2step = 0
    for u in range(nU):
        rem = fullD & ~two_step_out_nbrs(nD, adjD, 1 << u)
        qks = all_qks_in_sub(rem)
        for qp in qks:
            F = (1 << u) | qp
            if is_independent(nD, adjD, F):
                assert is_qk(nD, adjD, F)
                num_2step += 1
                val = weight(F)
                if best_2step is None or val < best_2step:
                    best_2step = val
    print(f"D1 Direct-2Step-U: {num_2step} unblocked lifts, best weight = {best_2step} ({float(best_2step):.6f})")

    best_a5 = None
    num_a5 = 0
    for u in range(nU):
        rem = fullD & ~closed_out_nbrs(nD, adjD, 1 << u)
        qks = all_qks_in_sub(rem)
        for qp in qks:
            has_in = any(((adjD[y] >> u) & 1) for y in range(nD) if (qp >> y) & 1)
            F = qp if has_in else (qp | (1 << u))
            assert is_qk(nD, adjD, F)
            num_a5 += 1
            val = weight(F)
            if best_a5 is None or val < best_a5:
                best_a5 = val
    print(f"D1 A5-pruned:      {num_a5} lifts, best weight = {best_a5} ({float(best_a5):.6f})")

    all_D1_qks = all_qks_in_sub(fullD)
    best_true = min(weight(q) for q in all_D1_qks)
    print(f"D1 true min w(Q) over all {len(all_D1_qks)} QKs = {best_true} ({float(best_true):.6f})")

    best_cl_any = best_a5
    for q in range(nU, nD):
        rem = fullD & ~closed_out_nbrs(nD, adjD, 1 << q)
        qks = all_qks_in_sub(rem)
        for qp in qks:
            has_in = any(((adjD[y] >> q) & 1) for y in range(nD) if (qp >> y) & 1)
            F = qp if has_in else (qp | (1 << q))
            assert is_qk(nD, adjD, F)
            val = weight(F)
            if best_cl_any is None or val < best_cl_any:
                best_cl_any = val
    print(f"D1 CL-Any-V:       best weight = {best_cl_any} ({float(best_cl_any):.6f})")


if __name__ == "__main__":
    main()
