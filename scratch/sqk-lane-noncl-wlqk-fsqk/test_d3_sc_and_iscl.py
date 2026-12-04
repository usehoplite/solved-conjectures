from fractions import Fraction
from exact_lp import (
    closed_out_nbrs,
    is_independent,
    is_oriented,
    is_qk,
    is_source_free,
    two_step_out_nbrs,
)
from test_t32_backarcs import evaluate_digraph, min_qk_weight_in_sub, setup_t32


def is_strongly_connected(n, adj):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                nxt ^= lsb
        if vis != (1 << n) - 1:
            return False
    return True


def check_is_cl_any_v(name, nD, adjD, nU, wD):
    """
    Check unpruned IS-CL-Any-V: S is ANY nonempty independent set in V(D).
    Since U is a tournament, |S cap U| in {0, 1}.
    Case 1: S = {u} U S_Q (with u in U, S_Q subseteq Q0 \ {q_u}, and no arc between u and S_Q).
      Wait: in D3 / D3_SC, if S_Q contains any q_y (y != 12), then 12 in N^+[S] is deleted!
      And if u in U, then u is in S, and N^+[u] is deleted; if S_Q is nonempty, it deletes 12 (or 0 if S_Q={q_12})
      and deletes S_Q from rem — wait: vertices of S_Q not hit by Q' get ADDED BACK to L_S(Q')!
      Let's check ALL possible distinct deleted sets N^+[S]!
    """
    fullD = (1 << nD) - 1
    U_mask = (1 << nU) - 1
    Q0_mask = fullD ^ U_mask

    # Actually, let's check a super clean mathematical bound for IS-CL-Any-V on D3_SC:
    # Suppose S = S_U U S_Q is an independent set, and Q' in Q(D - N^+[S]).
    # What is L_S(Q')?
    #   L_S(Q') = Q' U {s in S : N^-(s) cap Q' = empty}.
    # For any q_y in S_Q: its ONLY in-neighbor in D is y in U!
    # So q_y is omitted from L_S(Q') ONLY if y in Q'!
    # Since |Q' cap U| <= 1, AT MOST ONE vertex of S_Q can be omitted from L_S(Q')!!
    # WAIT A SECOND! If q_y in S_Q is omitted (because y in Q'), then Q' cap U = {y},
    # and EVERY OTHER q_z in S_Q \ {q_y} is ADDED BACK to L_S(Q')!
    # Now let's check EVERY possible S with |S_Q| <= 2 and also reason about |S_Q| >= 3:
    # If S_Q contains ANY q_w (w != 12), then 12 in N^+[S] is DELETED from H = D - N^+[S]!
    # Once 12 is deleted from H, q_w -> 12 -> q_12 is GONE in H!
    # Wait: if y in Q' cap U (y != 12), then for EVERY z in supp \ {y} not in N^+_H[y]:
    #   either q_z in S_Q (so q_z is ADDED BACK to L_S(Q')!),
    #   or q_z in H \ N^{++}_H[y] (so q_z MUST be in Q'!).
    # Therefore, L_S(Q') cap Q0 CONTAINS {q_z : z in supp \ N^+_{T32}[y]}!!
    # Wait: is that ALWAYS true?!
    # Let's check!!
    # Suppose 12 is deleted from H (which happens whenever S_Q has any q_w with w != 12, OR S_U = {u} with u = 12 or u -> 12).
    # In D3_SC, the ONLY out-arcs from Q0 are q_w -> 12 (w != 12) and q_12 -> 0.
    # Since 0 not in supp (no q_0!), q_12 -> 0 NEVER 2-dominates ANY vertex of Q0!
    # And since 12 is DELETED from H, q_w -> 12 NEVER 2-dominates ANY vertex of Q0 in H!
    # Therefore, in H = D - N^+[S], NO vertex of Q0 can 2-dominate ANY OTHER vertex of Q0!!
    # Hence for ANY Q' in Q(H):
    #   - If Q' cap U = empty: Q' MUST contain ALL of H cap Q0, and L_S(Q') contains ALL of Q0 \ {q_u : u in S_U}!
    #     Wait: |S_U| <= 1, so L_S(Q') misses at most ONE q_u (weight <= 63/442), so weight >= 1 - 63/442 = 379/442 >> 1/2!
    #   - If Q' cap U = {y} (where y != 12 since 12 not in H):
    #     Which q_z (z in supp) can be MISSING from L_S(Q')?
    #     Only if:
    #       (i) q_z in N^+_D[S] \ S (i.e. S_U = {z}, so z in S_U, wait: since y in H = D - N^+[S], y not in N^+[z], so y -> z, hence z in N^+_{T32}[y]!!), OR
    #       (ii) q_z in S_Q and y -> q_z (i.e. z = y, so z in N^+_{T32}[y]!!), OR
    #       (iii) q_z in H and y 2-dominates q_z in H (i.e. z in N^+_H[y] subseteq N^+_{T32}[y]!!).
    #     IN ALL THREE CASES, z in N^+_{T32}[y]!!
    #     THEREFORE: L_S(Q') cap Q0 SUPSET {q_z : z in supp \ N^+_{T32}[y]}!!
    #     SO w(L_S(Q')) >= 1 - w*(N^+_{T32}[y]) >= 1 - 441/884 = 443/884 > 1/2!!
    #
    # OH!! MY!! GOD!! WHAT A 5-LINE PROOF!!
    # What if 12 is NOT deleted from H?!
    # Then S_Q subseteq {q_12} AND (S_U = empty OR S_U = {u} with 12 -> u)!
    # That's ONLY 64 possible independent sets S (32 with S_Q=empty + 32 with S_Q={q_12})!
    # Let's exhaustively check ALL of those <= 64 independent sets S in Python right now!
    u_to_q = {}
    for q in range(nU, nD):
        for u in range(nU):
            if (adjD[u] >> q) & 1:
                u_to_q[u] = q
                break
    q12 = u_to_q[12]

    best_w = None
    best_info = None
    # Test all S with S_Q subseteq {q_12} and |S_U| <= 1
    cand_S = [1 << q12]
    for u in range(nU):
        cand_S.append(1 << u)
        s2 = (1 << u) | (1 << q12)
        if is_independent(nD, adjD, s2):
            cand_S.append(s2)

    for S in cand_S:
        rem = fullD & ~closed_out_nbrs(nD, adjD, S)
        # If 12 not in rem, our theorem already proves >= 443/884, but let's compute exact anyway!
        # For each S, enumerate the exact minimum weight of L_S(Q') over ALL Q' in Q(rem)!
        # Notice: L_S(Q') = Q' U {s in S : N^-(s) cap Q' = empty}.
        # Since S has at most 1 vertex in Q0 (namely q_12), its Q0-weight is:
        #   - w(Q') if q_12 not in S, or if q_12 in S and 12 in Q'
        #   - w(Q') + w(q_12) if q_12 in S and 12 not in Q'.
        if not ((S >> q12) & 1):
            w, qp = min_qk_weight_in_sub(nD, adjD, U_mask, Q0_mask, wD, rem)
            if qp is not None:
                # Verify L_S(qp)
                F = qp
                m = S
                while m:
                    lsb = m & -m
                    s = lsb.bit_length() - 1
                    if not any(((adjD[y] >> s) & 1) for y in range(nD) if (qp >> y) & 1):
                        F |= lsb
                    m ^= lsb
                assert is_qk(nD, adjD, F)
                if best_w is None or w < best_w:
                    best_w = w
                    best_info = (S, w)
        else:
            # Case A: 12 not in Q' => q_12 added back
            w_b, qp_b = min_qk_weight_in_sub(nD, adjD, U_mask, Q0_mask, wD, rem, forbid_mask=(1 << 12))
            if qp_b is not None:
                tot = w_b + wD[q12]
                if best_w is None or tot < best_w:
                    best_w = tot
                    best_info = (S, "q12_added", tot)
            # Case B: 12 in Q' => q_12 pruned
            w_a, qp_a = min_qk_weight_in_sub(
                nD, adjD, U_mask, Q0_mask, wD, rem, must_not_in_U=(U_mask & ~(1 << 12))
            )
            if qp_a is not None and ((qp_a >> 12) & 1):
                if best_w is None or w_a < best_w:
                    best_w = w_a
                    best_info = (S, "q12_pruned", w_a)
    print(f"  IS-CL-Any-V (unpruned, ALL IS S subseteq V): exact min = {best_w} ({float(best_w):.6f})  [info={best_info}]")
    assert best_w == Fraction(443, 884)


def main():
    nU, adjU, w_star, supp = setup_t32()
    nQ = len(supp)
    nD = nU + nQ
    u_to_q = {u: nU + idx for idx, u in enumerate(supp)}
    wD = [Fraction(0)] * nD
    for u, q in u_to_q.items():
        wD[q] = w_star[u]

    # Build D3_SC: T32_A5_CE + q_u -> 12 (for all u != 12) + q_12 -> 0 (where 0 not in supp!)
    assert 0 not in supp
    adj_sc = [0] * nD
    for u in range(nU):
        adj_sc[u] = adjU[u]
    for u, q in u_to_q.items():
        adj_sc[u] |= (1 << q)
        if u != 12:
            adj_sc[q] |= (1 << 12)
        else:
            adj_sc[q] |= (1 << 0)

    assert is_oriented(nD, adj_sc)
    assert is_source_free(nD, adj_sc)
    assert is_strongly_connected(nD, adj_sc)
    print("D3_SC verified: n=62, ORIENTED, SOURCE-FREE, SINK-FREE, STRONGLY CONNECTED!")
    evaluate_digraph("D3_SC (strongly connected, ori, sf, sink-free)", nD, adj_sc, nU, wD)
    check_is_cl_any_v("D3_SC", nD, adj_sc, nU, wD)


if __name__ == "__main__":
    main()
