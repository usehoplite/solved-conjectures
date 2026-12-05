import random
from probe_targets import make_graph, all_qks, solve_fsp_mw

def test_v_plus_sf_sp():
    """Test D = {0} U H where H is SF Strong-P (e.g. Two-KP), specifically forcing Case 3:
       v in N+2[Q1] \ N+2[Q2] and v -> Q2."""
    rng = random.Random(2026)
    fails_d2 = 0
    fails_fsp = 0
    case3_count = 0
    min_fsp = 999.0
    for t in range(200):
        n = rng.randint(6, 10)
        # Build H = {1..n-1} as Two-KP and SF
        a_sz = rng.randint(2, n - 3)
        A = list(range(1, 1 + a_sz))
        B = list(range(1 + a_sz, n))
        edges = []
        for grp in (A, B):
            for i in range(len(grp)):
                for j in range(i + 1, len(grp)):
                    if rng.random() < 0.55:
                        edges.append((grp[i], grp[j]))
        for u in A:
            for v in B:
                if rng.random() < 0.45: edges.append((u, v))
                if rng.random() < 0.45: edges.append((v, u))
        # Ensure H is SF
        out_h, in_h = make_graph(n, edges)
        for v in range(1, n):
            if in_h[v] == 0:
                # add arc from other color class
                src_pool = B if v in A else A
                u = rng.choice(src_pool)
                edges.append((u, v))
                out_h[u] |= 1 << v
                in_h[v] |= 1 << u
        # Find a Strong-P pair (Q1, Q2) of H
        # Shift H to 0..n-2
        h_edges = [(u - 1, v - 1) for u, v in edges]
        oh, ih = make_graph(n - 1, h_edges)
        hqks = all_qks(n - 1, oh, ih)
        sp_pair = None
        full_h = (1 << (n - 1)) - 1
        for i in range(len(hqks)):
            for j in range(i + 1, len(hqks)):
                if (hqks[i][0] & hqks[j][0]) == 0 and (hqks[i][1] | hqks[j][1]) == full_h:
                    sp_pair = (hqks[i], hqks[j])
                    break
            if sp_pair: break
        if not sp_pair:
            continue
        (q1, n1_1), (q2, n1_2) = sp_pair
        # Force Case 3: v=0 has in-neighbors ONLY in H \ N+H[Q2], and out-neighbors in Q2
        cand_in = [u + 1 for u in range(n - 1) if not (n1_2 & (1 << u))]
        cand_q2 = [u + 1 for u in range(n - 1) if (q2 & (1 << u))]
        if not cand_in or not cand_q2:
            continue
        case3_count += 1
        for u in cand_in:
            if rng.random() < 0.7:
                edges.append((u, 0))
        edges.append((cand_in[0], 0))
        edges.append((0, cand_q2[0]))
        for u in range(1, n):
            if rng.random() < 0.25:
                edges.append((0, u))
        out_m, in_m = make_graph(n, edges)
        qks = all_qks(n, out_m, in_m)
        d2 = any((qks[i][0] & qks[j][0]) == 0 for i in range(len(qks)) for j in range(i+1, len(qks)))
        if not d2:
            fails_d2 += 1
        m, _ = solve_fsp_mw(n, qks, 1200)
        min_fsp = min(min_fsp, m)
        if m < -1e-4:
            fails_fsp += 1
        # Also check if there's ALWAYS a QK disjoint from Q1!
        q1_shifted = q1 << 1
        has_disj_q1 = any((q & q1_shifted) == 0 for q, _ in qks)
        if not has_disj_q1:
            print("NO QK DISJOINT FROM Q1! n=", n)
    print(f"Case 3 ({case3_count} trials): fails_D2={fails_d2}, fails_FSP={fails_fsp}, min_FSP_margin={min_fsp:+.4f}")

test_v_plus_sf_sp()
