from fractions import Fraction
from exact_lp import (
    build_t32,
    closed_out_nbrs,
    is_independent,
    is_oriented,
    is_qk,
    is_source_free,
    solve_lp_min_max_game,
    two_step_out_nbrs,
)


def setup_t32():
    nU, adjU = build_t32()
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
    rows = sorted(cl1)
    A = []
    for x in rows:
        n1 = closed_out_nbrs(nU, adjU, 1 << x)
        A.append([Fraction(1) if ((n1 >> u) & 1) else Fraction(0) for u in range(nU)])
    val_cl1, w_star, _ = solve_lp_min_max_game(A)
    supp = [u for u in range(nU) if w_star[u] > 0]
    return nU, adjU, w_star, supp


def min_qk_weight_in_sub(nD, adjD, U_mask, Q0_mask, wD, sub_mask, forbid_mask=0, must_not_in_U=0):
    sub_U = sub_mask & U_mask
    sub_Q = sub_mask & Q0_mask
    best_w = None
    best_Q = None

    def try_base(x_mask, avail_Q):
        nonlocal best_w, best_Q
        if x_mask:
            x = x_mask.bit_length() - 1
            n1_x = (adjD[x] & sub_mask) | x_mask
            n2_x = n1_x
            mm = n1_x
            while mm:
                l2 = mm & -mm
                y = l2.bit_length() - 1
                n2_x |= (adjD[y] & sub_mask)
                mm ^= l2
            ok_Q = 0
            mm = avail_Q
            while mm:
                l2 = mm & -mm
                q = l2.bit_length() - 1
                if not ((adjD[x] >> q) & 1) and not ((adjD[q] >> x) & 1):
                    ok_Q |= l2
                mm ^= l2
        else:
            n2_x = 0
            ok_Q = avail_Q

        groups = {}
        mm = ok_Q
        while mm:
            l2 = mm & -mm
            q = l2.bit_length() - 1
            out1 = adjD[q] & sub_mask
            if out1 != 0:
                out2 = out1
                m3 = out1
                while m3:
                    l3 = m3 & -m3
                    y = l3.bit_length() - 1
                    out2 |= (adjD[y] & sub_mask)
                    m3 ^= l3
                groups.setdefault(out2, []).append(q)
            mm ^= l2

        g_keys = list(groups.keys())
        k = len(g_keys)
        assert k <= 8, f"Too many active groups: {k}"

        for mask_g in range(1 << k):
            cov = n2_x
            valid = True
            for i in range(k):
                if (mask_g >> i) & 1:
                    cov |= g_keys[i]
            if (sub_U & ~cov) != 0:
                continue
            req_Q = sub_Q & ~cov
            if (req_Q & ~ok_Q) != 0 or (req_Q & forbid_mask) != 0:
                continue
            extra_Q = 0
            for i in range(k):
                if (mask_g >> i) & 1:
                    qs = groups[g_keys[i]]
                    if any((req_Q >> q) & 1 for q in qs):
                        continue
                    allowed = [q for q in qs if not ((forbid_mask >> q) & 1)]
                    if not allowed:
                        valid = False
                        break
                    best_q = min(allowed, key=lambda q: wD[q])
                    extra_Q |= (1 << best_q)
            if not valid:
                continue
            Q_cand = x_mask | req_Q | extra_Q
            if not is_independent(nD, adjD, Q_cand):
                continue
            cn1 = Q_cand
            mm = Q_cand
            while mm:
                l2 = mm & -mm
                cn1 |= (adjD[l2.bit_length() - 1] & sub_mask)
                mm ^= l2
            cn2 = cn1
            mm = cn1
            while mm:
                l2 = mm & -mm
                cn2 |= (adjD[l2.bit_length() - 1] & sub_mask)
                mm ^= l2
            if cn2 != sub_mask:
                continue
            w = Fraction(0)
            mm = Q_cand & Q0_mask
            while mm:
                l2 = mm & -mm
                w += wD[l2.bit_length() - 1]
                mm ^= l2
            if best_w is None or w < best_w:
                best_w = w
                best_Q = Q_cand

    mm = sub_U & ~forbid_mask & ~must_not_in_U
    while mm:
        lsb = mm & -mm
        try_base(lsb, sub_Q)
        mm ^= lsb
    try_base(0, sub_Q)
    return best_w, best_Q


def evaluate_digraph(name, nD, adjD, nU, wD):
    assert is_oriented(nD, adjD), f"{name}: not oriented!"
    assert is_source_free(nD, adjD), f"{name}: not source-free!"
    fullD = (1 << nD) - 1
    U_mask = (1 << nU) - 1
    Q0_mask = fullD ^ U_mask

    true_w, true_Q = min_qk_weight_in_sub(nD, adjD, U_mask, Q0_mask, wD, fullD)
    assert true_Q is not None and is_qk(nD, adjD, true_Q)

    best_2step = None
    cnt_2step = 0
    for u in range(nU):
        rem = fullD & ~two_step_out_nbrs(nD, adjD, 1 << u)
        in_u = 0
        for y in range(nD):
            if (adjD[y] >> u) & 1:
                in_u |= (1 << y)
        w, qp = min_qk_weight_in_sub(nD, adjD, U_mask, Q0_mask, wD, rem, forbid_mask=in_u)
        if qp is not None:
            F = (1 << u) | qp
            assert is_qk(nD, adjD, F)
            cnt_2step += 1
            if best_2step is None or w < best_2step:
                best_2step = w

    best_a5 = None
    for u in range(nU):
        rem = fullD & ~closed_out_nbrs(nD, adjD, 1 << u)
        w, qp = min_qk_weight_in_sub(nD, adjD, U_mask, Q0_mask, wD, rem)
        if qp is not None:
            has_in = any(((adjD[y] >> u) & 1) for y in range(nD) if (qp >> y) & 1)
            F = qp if has_in else (qp | (1 << u))
            assert is_qk(nD, adjD, F)
            if best_a5 is None or w < best_a5:
                best_a5 = w

    best_cl_any = best_a5
    best_cl_q_src = None
    for q in range(nU, nD):
        rem = fullD & ~closed_out_nbrs(nD, adjD, 1 << q)
        u_q_mask = 0
        for y in range(nD):
            if (adjD[y] >> q) & 1:
                u_q_mask |= (1 << y)
        w_b, qp_b = min_qk_weight_in_sub(nD, adjD, U_mask, Q0_mask, wD, rem, forbid_mask=u_q_mask)
        if qp_b is not None:
            F = qp_b | (1 << q)
            assert is_qk(nD, adjD, F)
            tot = w_b + wD[q]
            if best_cl_any is None or tot < best_cl_any:
                best_cl_any = tot
                best_cl_q_src = (q, "added", tot)
        w_a, qp_a = min_qk_weight_in_sub(
            nD, adjD, U_mask, Q0_mask, wD, rem, must_not_in_U=(U_mask & ~u_q_mask)
        )
        if qp_a is not None and (qp_a & u_q_mask):
            assert is_qk(nD, adjD, qp_a)
            if best_cl_any is None or w_a < best_cl_any:
                best_cl_any = w_a
                best_cl_q_src = (q, "pruned", w_a)

    print(f"=== {name} (n={nD}, ori, sf) ===")
    print(f"  true val_FSQK(w*)     = {true_w} ({float(true_w):.6f})")
    print(f"  Direct-2Step-U ({cnt_2step} lifts) = {best_2step} ({float(best_2step) if best_2step is not None else -1:.6f})")
    print(f"  A5-pruned             = {best_a5} ({float(best_a5):.6f})")
    print(f"  Direct-2Step U A5     = {min(x for x in [best_2step, best_a5] if x is not None)}")
    print(f"  CL-Any-V              = {best_cl_any} ({float(best_cl_any):.6f})  [best q-pivot: {best_cl_q_src}]")


def main():
    nU, adjU, w_star, supp = setup_t32()
    print(f"w_star[12] = {w_star[12]}")
    nQ = len(supp)
    nD = nU + nQ
    u_to_q = {u: nU + idx for idx, u in enumerate(supp)}
    wD = [Fraction(0)] * nD
    for u, q in u_to_q.items():
        wD[q] = w_star[u]

    def base_adj():
        adjD = [0] * nD
        for u in range(nU):
            adjD[u] = adjU[u]
        for u, q in u_to_q.items():
            adjD[u] |= (1 << q)
        return adjD

    evaluate_digraph("T32_A5_CE (baseline)", nD, base_adj(), nU, wD)

    adj1 = base_adj()
    adj1[u_to_q[1]] |= (1 << 12)
    evaluate_digraph("D1 (single back-arc q_1 -> 12)", nD, adj1, nU, wD)

    in_12_supp = sorted([v for v in supp if (adjU[v] >> 12) & 1], key=lambda v: w_star[v])
    print("N^-(12) cap supp sorted by w*:", [(v, w_star[v]) for v in in_12_supp[:5]])
    print("max w* in N^-(12):", max((w_star[v], v) for v in in_12_supp), "vs w*(12) =", w_star[12])

    B0 = [2, 3, 4, 5, 6]
    B13 = [14, 15, 16, 17, 18]
    adj2 = base_adj()
    for u, q in u_to_q.items():
        targets = B0 if u not in B0 else B13
        for b in targets:
            adj2[q] |= (1 << b)
    evaluate_digraph("D2 (bridge-destroying q_u -> B0 or B13)", nD, adj2, nU, wD)

    adj3 = base_adj()
    for u, q in u_to_q.items():
        if u != 12:
            adj3[q] |= (1 << 12)
    evaluate_digraph("D3 (all q_u (u!=12) -> 12)", nD, adj3, nU, wD)


if __name__ == "__main__":
    main()
