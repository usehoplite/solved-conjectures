#!/usr/bin/env python3
from fractions import Fraction
import random
from probe_blocked_alpha2 import all_qks, closed_out, maximal_qk_covs, exact_fh_lp, is_alpha_le2, blocked_info
from inspect_4col_and_h10 import solve_dh_py

def build_true_h10(rng):
    """
    n = 10, alpha <= 2, source-free, in-domination-free, 0 blocked and failing 1-out-coveredness!
    0 -> P={1,2,3} (C_3: 1->2->3->1)
    W={4,5,6} -> 0
    M={7,8,9} nonadjacent to 0 (C_3: 7->8->9->7)
    4 nonadjacent to P={1,2,3} (so 4 blocks 0!).
    For 4 NOT to in-dominate 0: need some u in M with u -> 4!
    Wait: if u -> 4, then 4 in N+[u], so {0, u} DOES 2-dominate 4!
    So to prevent {0, u} from being a QK, we need TWO blockers (say 4 and 5!) nonadjacent to P?
    Wait: if 4 and 5 are BOTH nonadjacent to P, can 4 and 5 be adjacent? Yes (4->5 or 5->4), and alpha<=2 still holds!
    And if 7 -> 4 (so 4 not indom 0) and 4 -> 8, 4 -> 9; while 8 -> 5 and 5 -> 7, 5 -> 9;
    and 9 -> 6 and 6 -> 7, 6 -> 8 (with 6 ALSO a blocker of 0: nonadjacent to P)!
    CHECK THAT!!
    If 4, 5, 6 are ALL nonadjacent to P={1,2,3}, and {4,5,6} is a C_3 (4->5->6->4), then:
      - Is alpha(D) <= 2?
        0 is nonadj to M={7,8,9} (a C_3, clique!).
        P={1,2,3} is nonadj to W={4,5,6} (a C_3, clique!), and P is a C_3 (clique!).
        Every vertex in M is adjacent to every vertex in P U W!
        CHECK: any independent set of size 3?
        - Containing 0: must pick 2 from M, impossible (M is a triangle)!
        - Not containing 0: every pair in P is adjacent, every pair in W is adjacent, every pair in M is adjacent,
          every M-P pair is adjacent, every M-W pair is adjacent!
          ONLY non-edges are P-W! So max independent set is size 2!!
      - Check blockers of 0: W={4,5,6} -> 0, and NO arcs P -> W (they are nonadjacent!).
        So ALL THREE of {4,5,6} block 0!
      - Now orient M vs W:
        7 -> 4, 4 -> 8, 4 -> 9
        8 -> 5, 5 -> 7, 5 -> 9
        9 -> 6, 6 -> 7, 6 -> 8
        Wait: does 7 2-dominate 6? 7 -> 8 -> 5, 7 -> 4 -> 5, so 7 reaches {4, 5}, NOT 6!!
        WAIT A SECOND! What if P -> M (so M has no arcs to P)?
        Then N++[7] = {7, 8, 9, 4, 5} DOES NOT CONTAIN 6!!
        N++[8] = {7, 8, 9, 5, 6} DOES NOT CONTAIN 4!!
        N++[9] = {7, 8, 9, 6, 4} DOES NOT CONTAIN 5!!
      - OMG!! NONE of {0, 7}, {0, 8}, {0, 9} IS A QUASI-KERNEL!!
      - SO 0 IS COMPLETELY OUTSIDE union(Q(D))!!
      - AND NO w in W={4,5,6} beats ANY vertex of P={1,2,3}!!
      - SO 0 FAILS 1-OUT-COVEREDNESS AND BIPARTISAN-COVEREDNESS!!
    """
    n = 10
    out = [0] * n
    # 0 -> {1,2,3}, {4,5,6} -> 0
    for p in (1, 2, 3): out[0] |= (1 << p)
    for w in (4, 5, 6): out[w] |= (1 << 0)
    # P = C_3: 1->2->3->1
    out[1] |= (1 << 2); out[2] |= (1 << 3); out[3] |= (1 << 1)
    # W = C_3: 4->5->6->4
    out[4] |= (1 << 5); out[5] |= (1 << 6); out[6] |= (1 << 4)
    # M = C_3: 7->8->9->7
    out[7] |= (1 << 8); out[8] |= (1 << 9); out[9] |= (1 << 7)
    # M vs W:
    out[7] |= (1 << 4); out[4] |= (1 << 8) | (1 << 9)
    out[8] |= (1 << 5); out[5] |= (1 << 7) | (1 << 9)
    out[9] |= (1 << 6); out[6] |= (1 << 7) | (1 << 8)
    # P -> M:
    for p in (1, 2, 3):
        for u in (7, 8, 9):
            out[p] |= (1 << u)
    return out

def bipartite_1kernel(n, out, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    if k == 0: return 0
    out_sub = [0] * k
    in_sub = [0] * k
    for i in range(k):
        for j in range(k):
            if (out[verts[i]] >> verts[j]) & 1:
                out_sub[i] |= (1 << j)
                in_sub[j] |= (1 << i)
    all_m = (1 << k) - 1
    ans = [None]
    def dfs(idx, q, forb, cov):
        if cov == all_m:
            ans[0] = q
            return True
        for v in range(idx, k):
            if (forb >> v) & 1: continue
            if dfs(v + 1, q | (1 << v), forb | out_sub[v] | in_sub[v] | (1 << v), cov | out_sub[v] | (1 << v)):
                return True
        return False
    ok = dfs(0, 0, 0, 0)
    assert ok
    res = 0
    for i in range(k):
        if (ans[0] >> i) & 1: res |= (1 << verts[i])
    return res

def main():
    # 1. Test our hand-constructed H10*!
    out = build_true_h10(random.Random(1))
    n = 10
    assert is_alpha_le2(n, out), "Not alpha<=2!"
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_m[v] |= (1 << u)
    sf = all(in_m[v] != 0 for v in range(n))
    indom = any(((out[w] >> v) & 1) and ((in_m[w] & ~in_m[v]) == 0) for w in range(n) for v in range(n))
    qks = all_qks(n, out)
    uq = 0
    for q in qks: uq |= q
    outside = [v for v in range(n) if not ((uq >> v) & 1)]
    max_covs, cov_to_q = maximal_qk_covs(n, out)
    req0 = out[0] | 1
    cov1_0 = any((m & req0) == req0 for m in max_covs)
    dh = solve_dh_py(n, max_covs)
    val, mu = exact_fh_lp(n, max_covs)
    print(f"=== Hand-built symmetric H10* (n=10, alpha=2) ===")
    print(f"  sf={sf}, indom={indom}, |Q(D)|={len(qks)}, outside_QK={outside}, 0_1out_covered={cov1_0}")
    print(f"  DH exists: {dh is not None}, exact val_FH = {val}")
    print("  All QKs of H10*:", [[v for v in range(n) if (q >> v) & 1] for q in qks])
    if dh:
        for v in range(n):
            qv = [u for u in range(n) if (cov_to_q[dh[v]] >> u) & 1]
            cov = [u for u in range(n) if (dh[v] >> u) & 1]
            print(f"  DH v={v}: Q_v={qv}, N+[Q_v]={cov}")
    print("  Exact FH mu[0]:", [([u for u in range(n) if (cov_to_q[m] >> u) & 1], str(p)) for m, p in mu[0].items()])

    # 2. Test 12-QK explicit Reverse-Lifted family on 100 random source-free 4-colorable digraphs (n=8)
    rng = random.Random(2026)
    dh12_ok = 0
    fh12_ok = 0
    trials = 100
    for _ in range(trials):
        n4 = 8
        col = [i % 4 for i in range(n4)]
        while True:
            o4 = [0] * n4
            for i in range(n4):
                for j in range(i + 1, n4):
                    if col[i] == col[j]: continue
                    r = rng.random()
                    if r < 0.42: o4[i] |= (1 << j)
                    elif r < 0.84: o4[j] |= (1 << i)
            in4 = [0] * n4
            for u in range(n4):
                for v in range(n4):
                    if (o4[u] >> v) & 1: in4[v] |= (1 << u)
            if all(in4[v] != 0 for v in range(n4)): break
        # Build the 12 explicit Reverse-Lifted QKs: for each c in 0..3, R = V \ N+[C_c],
        # for each pair (a, b) in {0..3}\{c}, take K_{ab} on R cap (C_a U C_b) (if it's a QK of D[R]!) and RL with C_c.
        # Actually, take ALL 6 bipartite 1-kernels K_{ij} on D[C_i U C_j] and RL from R_{ij} = V \ N+[K_{ij}]!
        fam_covs = set()
        all_m = (1 << n4) - 1
        for c in range(4):
            C = sum(1 << v for v in range(n4) if col[v] == c)
            R = all_m & ~closed_out(o4, C)
            rem_cols = [j for j in range(4) if j != c]
            # If D[R] has sources, peel them first (just for quick test, take 3 pairs if sf)
            # Better: compute all 3 pairs on R and if QK of D[R], lift!
            for idx in range(3):
                a, b = rem_cols[idx], rem_cols[(idx + 1) % 3]
                m_ab = sum(1 << v for v in range(n4) if ((R >> v) & 1) and col[v] in (a, b))
                kab = bipartite_1kernel(n4, o4, m_ab)
                # Check if kab is a QK of D[R] (2-dominates R)
                n1 = closed_out(o4, kab) & R
                n2 = closed_out(o4, n1) & R
                if n2 == R:
                    open_out_k = closed_out(o4, kab) & ~kab
                    qtilde = kab | (C & ~open_out_k)
                    fam_covs.add(closed_out(o4, qtilde))
        # Also add the 6 bipartite-pair RL QKs: K_{ij} on C_i U C_j, then K'_{ij} on R = V \ N+[K_{ij}], then lift!
        for i in range(4):
            for j in range(i + 1, 4):
                m_ij = sum(1 << v for v in range(n4) if col[v] in (i, j))
                kij = bipartite_1kernel(n4, o4, m_ij)
                R = all_m & ~closed_out(o4, kij)
                kR = bipartite_1kernel(n4, o4, R)
                open_out_kR = closed_out(o4, kR) & ~kR
                qtilde = kR | (kij & ~open_out_kR)
                fam_covs.add(closed_out(o4, qtilde))
        fam_list = sorted(fam_covs, key=lambda m: -m.bit_count())
        if all(any((m >> x) & 1 for m in fam_list) for x in range(n4)):
            if solve_dh_py(n4, fam_list) is not None:
                dh12_ok += 1
            v12, _ = exact_fh_lp(n4, fam_list)
            if v12 >= 1:
                fh12_ok += 1
    print(f"\n4-colorable n=8 explicit RL-bipartite family (100 trials): DH={dh12_ok}/100, FH={fh12_ok}/100")

if __name__ == "__main__":
    main()
