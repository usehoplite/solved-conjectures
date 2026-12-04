#!/usr/bin/env python3
"""
Comprehensive exact-Fraction verification suite for Lane: Dual-LP IS-Support FSQK.
Verifies all theorems (Target 1), exact algorithmic refutations (Target 2),
and exact worst-case dual weights / tightest val_FSQK witnesses (Target 3).
"""

import random
from fractions import Fraction
from itertools import combinations
from sqk_exact import (
    out_adj, in_adj, is_source_free, is_indep, dom2, is_qk,
    enumerate_qks, solve_fsqk_exact, build_paley7_plus, build_lane47_21v_c7
)


def out_set(mask, adj):
    res = 0
    m = mask
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res


def cl_lift(S, Qp, adj):
    return Qp | (S & ~out_set(Qp, adj))


def is_oriented(n, adj):
    radj = in_adj(n, adj)
    return all((adj[u] & radj[u]) == 0 for u in range(n))


def is_indom_free(n, adj):
    radj = in_adj(n, adj)
    for u in range(n):
        for v in range(n):
            if u != v and (radj[u] & ~radj[v]) == 0:
                return False
    return True


def chromatic_number(n, adj):
    radj = in_adj(n, adj)
    undir = [adj[u] | radj[u] for u in range(n)]
    for k in range(1, n + 1):
        col = [-1] * n
        def dfs(idx):
            if idx == n:
                return True
            used = 0
            m = undir[idx]
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                if col[v] >= 0:
                    used |= (1 << col[v])
                m ^= lsb
            for c in range(k):
                if not ((used >> c) & 1):
                    col[idx] = c
                    if dfs(idx + 1):
                        return True
            col[idx] = -1
            return False
        if dfs(0):
            return k
    return n


def weight_of(mask, w):
    s = Fraction(0)
    for v, wt in w.items():
        if (mask >> v) & 1:
            s += wt
    return s


def end_prune_Q(n, adj, F, Q, w):
    all_mask = (1 << n) - 1
    fq = [q for q in Q if (F >> q) & 1]
    fq.sort(key=lambda q: w[q], reverse=True)
    for q in fq:
        cand = F & ~(1 << q)
        if dom2(cand, adj, all_mask) == all_mask:
            F = cand
    return F


def run_cl_algo_exact(n, adj, sub, Qmask, w, mode):
    if sub == 0:
        return 0
    U = sub & ~Qmask
    if U == 0:
        return sub
    verts = [v for v in range(n) if (U >> v) & 1]
    if mode == "A1a":
        best_u = max(verts, key=lambda u: (weight_of(adj[u] & Qmask & sub, w), (adj[u] & sub).bit_count(), -u))
        S = 1 << best_u
    elif mode == "A2":
        best_u = max(verts, key=lambda u: (weight_of(dom2(1 << u, adj, sub) & Qmask & sub, w), dom2(1 << u, adj, sub).bit_count(), -u))
        S = 1 << best_u
    elif mode == "A1b":
        best_S = 1 << verts[0]
        best_key = (Fraction(-1), 0)
        for r in range(1, len(verts) + 1):
            for comb in combinations(verts, r):
                Sm = 0
                for u in comb:
                    Sm |= (1 << u)
                if is_indep(Sm, adj):
                    key = (weight_of(out_set(Sm, adj) & Qmask & sub, w), -r)
                    if key > best_key:
                        best_key = key
                        best_S = Sm
        S = best_S
    else:
        raise ValueError(mode)
    next_sub = sub & ~(S | (out_set(S, adj) & sub))
    Qp = run_cl_algo_exact(n, adj, next_sub, Qmask, w, mode)
    return cl_lift(S, Qp, adj)


def run_a4c_exact(n, adj, Q, w):
    all_mask = (1 << n) - 1
    Qmask = sum(1 << q for q in Q)
    rem = all_mask & ~(Qmask | out_set(Qmask, adj))
    qsub = enumerate_qks(n, adj, rem)
    best_F, cur_w = None, Fraction(2)
    for qp in qsub:
        cand = end_prune_Q(n, adj, cl_lift(Qmask, qp, adj), Q, w)
        cw = weight_of(cand, w)
        if cw < cur_w:
            cur_w, best_F = cw, cand
    F = best_F
    radj = in_adj(n, adj)
    while True:
        improved = False
        best_F, best_w = F, cur_w
        for u in range(n):
            if (F >> u) & 1:
                continue
            base = (F & ~(adj[u] | radj[u])) | (1 << u)
            rsub = all_mask & ~(base | out_set(base, adj))
            for qp in enumerate_qks(n, adj, rsub):
                F2 = end_prune_Q(n, adj, cl_lift(base, qp, adj), Q, w)
                assert is_qk(F2, n, adj)
                w2 = weight_of(F2, w)
                if w2 < best_w:
                    best_w, best_F, improved = w2, F2, True
        F, cur_w = best_F, best_w
        if not improved:
            break
    return cur_w, F


def eval_a5_opt_is(n, adj, Q, w, prune=True):
    """Min over ALL non-empty IS S subseteq V\\Q and ALL Q' in Q(D - N+[S]) of w(F cap Q)."""
    all_mask = (1 << n) - 1
    Qmask = sum(1 << q for q in Q)
    U = [v for v in range(n) if not ((Qmask >> v) & 1)]
    best = Fraction(2)
    for r in range(1, len(U) + 1):
        for comb in combinations(U, r):
            Sm = sum(1 << u for u in comb)
            if not is_indep(Sm, adj):
                continue
            sub = all_mask & ~(Sm | out_set(Sm, adj))
            for qp in enumerate_qks(n, adj, sub):
                F_raw = cl_lift(Sm, qp, adj)
                assert is_qk(F_raw, n, adj)
                if not prune:
                    wt = weight_of(F_raw, w)
                    if wt < best:
                        best = wt
                else:
                    # Optimal subset pruning over ALL subsets of F_raw cap Q
                    fq = [q for q in Q if (F_raw >> q) & 1]
                    base = F_raw & ~Qmask
                    k = len(fq)
                    for m in range(1 << k):
                        cand = base
                        cw = Fraction(0)
                        for i in range(k):
                            if (m >> i) & 1:
                                cand |= (1 << fq[i])
                                cw += w[fq[i]]
                        if cw < best and dom2(cand, adj, all_mask) == all_mask:
                            best = cw
    return best


# =====================================================================
# SUITE 1: Target 1 — Generalized Set-Pivot CL Lemma & Reductions
# =====================================================================
def suite1():
    rng = random.Random(20261204)
    checked_lifts = 0
    checked_unblocked = 0
    # Exhaustive on n=3 (64 digraphs) + 200 random digraphs on n=5..7 (incl. digons)
    test_graphs = []
    # All 64 loopless digraphs on n=3
    pairs3 = [(u, v) for u in range(3) for v in range(3) if u != v]
    for mask in range(1 << 6):
        arcs = [pairs3[i] for i in range(6) if (mask >> i) & 1]
        test_graphs.append((3, out_adj(3, arcs)))
    for _ in range(200):
        n = rng.choice([5, 6, 7])
        dig = rng.choice([False, True])
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if dig:
                    if rng.random() < 0.35:
                        arcs.append((u, v))
                    if rng.random() < 0.35:
                        arcs.append((v, u))
                else:
                    r = rng.random()
                    if r < 0.3:
                        arcs.append((u, v))
                    elif r < 0.6:
                        arcs.append((v, u))
        test_graphs.append((n, out_adj(n, arcs)))

    for n, adj in test_graphs:
        all_mask = (1 << n) - 1
        radj = in_adj(n, adj)
        # Sample independent sets S (all for n=3, up to 15 random for n>=5)
        indep_sets = [m for m in range(1, 1 << n) if is_indep(m, adj)]
        if len(indep_sets) > 15:
            indep_sets = rng.sample(indep_sets, 15)
        for S in indep_sets:
            outS = out_set(S, adj)
            sub = all_mask & ~(S | outS)
            qks_sub = enumerate_qks(n, adj, sub)
            for qp in qks_sub[:5]:
                F = cl_lift(S, qp, adj)
                assert is_qk(F, n, adj), "Lemma 1 failed!"
                assert (F & outS) == 0, "Lemma 1 avoidance failed!"
                checked_lifts += 1
            # Theorem 1C: if N-(S) subseteq N++[S], then Q' U S in Q(D) for all Q' in Q(D - N++[S])
            inS = 0
            m = S
            while m:
                lsb = m & -m
                inS |= radj[lsb.bit_length() - 1]
                m ^= lsb
            d2S = dom2(S, adj, all_mask)
            if (inS & ~d2S) == 0:
                rem2 = all_mask & ~d2S
                for qp in enumerate_qks(n, adj, rem2)[:5]:
                    F2 = qp | S
                    assert is_qk(F2, n, adj), "Theorem 1C failed!"
                    assert (F2 & (d2S & ~S)) == 0
                    checked_unblocked += 1

    # Verify Theorem 1F (Peeled-vs-Avoided Balance) on Paley_7^+
    n, adj, Q = build_paley7_plus()
    all_mask = (1 << n) - 1
    Qmask = sum(1 << q for q in Q)
    radj = in_adj(n, adj)
    rem = all_mask & ~((1 << 0) | adj[0])
    q_peeled = 0
    while rem:
        Z = 0
        for v in range(n):
            if ((rem >> v) & 1) and (radj[v] & rem) == 0:
                Z |= (1 << v)
        if Z == 0:
            break
        q_peeled |= (Z & Qmask)
        rem &= ~(Z | out_set(Z, adj))
    q_rem = rem & Qmask
    q_avoid = Qmask & ~(q_peeled | q_rem)
    assert q_peeled.bit_count() == 3 and q_avoid.bit_count() == 1 and q_rem.bit_count() == 3
    print(f"[PASS 1] Target 1 verified: Lemma 1 ({checked_lifts} lifts), Thm 1C ({checked_unblocked} unblocked 2-balls), Thm 1F Paley_7^+ balance (peeled=3/7 > avoided=1/7).")


# =====================================================================
# SUITE 2: Target 2 — Exact Fraction Refutations of A1..A5
# =====================================================================
def suite2():
    # 2a. G6_A5: 6-vertex digon universal CL killer (uniform w = (1/3)^3, exact 2/3 > 1/2)
    G6_arcs = [(0,1),(0,2),(0,4),(1,0),(1,2),(1,5),(2,0),(2,1),(2,3),(3,1),(3,2),(4,2),(5,0),(5,1)]
    adj6 = out_adj(6, G6_arcs)
    Q6 = [3, 4, 5]
    w6 = {3: Fraction(1, 3), 4: Fraction(1, 3), 5: Fraction(1, 3)}
    assert is_source_free(6, adj6)
    qks6 = enumerate_qks(6, adj6)
    val6_Q, _, _ = solve_fsqk_exact(Q6, qks6)
    assert val6_Q == 0
    val_a5_g6 = eval_a5_opt_is(6, adj6, Q6, w6, prune=True)
    assert val_a5_g6 == Fraction(2, 3), f"Expected 2/3, got {val_a5_g6}"
    # Also explicitly check A1a, A2, A1b on G6_A5
    for mode in ["A1a", "A2", "A1b"]:
        F = end_prune_Q(6, adj6, run_cl_algo_exact(6, adj6, (1 << 6) - 1, sum(1 << q for q in Q6), w6, mode), Q6, w6)
        assert weight_of(F, w6) == Fraction(2, 3)

    # 2b. Oriented A2 (2-ball CL + end-prune) at n=5: exact 5/9 > 1/2
    A2_arcs = [(0,1),(0,2),(0,3),(2,1),(2,4),(3,1),(3,2),(4,0)]
    adj_a2 = out_adj(5, A2_arcs)
    Q_a2 = [3, 4]
    w_a2 = {3: Fraction(4, 9), 4: Fraction(5, 9)}
    assert is_source_free(5, adj_a2) and is_oriented(5, adj_a2)
    F_a2 = end_prune_Q(5, adj_a2, run_cl_algo_exact(5, adj_a2, (1 << 5) - 1, sum(1 << q for q in Q_a2), w_a2, "A2"), Q_a2, w_a2)
    assert is_qk(F_a2, 5, adj_a2) and weight_of(F_a2, w_a2) == Fraction(5, 9)

    # 2c. Oriented A1a (1-ball CL + end-prune) at n=6: exact 3/5 > 1/2
    A1a_arcs = [(0,1),(0,3),(1,5),(2,0),(2,1),(2,4),(3,2),(4,0),(4,1),(5,0)]
    adj_a1a = out_adj(6, A1a_arcs)
    Q_a1a = [3, 4, 5]
    w_a1a = {3: Fraction(1, 5), 4: Fraction(2, 5), 5: Fraction(2, 5)}
    assert is_source_free(6, adj_a1a) and is_oriented(6, adj_a1a)
    F_a1a = end_prune_Q(6, adj_a1a, run_cl_algo_exact(6, adj_a1a, (1 << 6) - 1, sum(1 << q for q in Q_a1a), w_a1a, "A1a"), Q_a1a, w_a1a)
    assert is_qk(F_a1a, 6, adj_a1a) and weight_of(F_a1a, w_a1a) == Fraction(3, 5)

    # 2d. Oriented A1b (IS-1-ball CL + end-prune) at n=6: exact 11/20 > 1/2
    A1b_arcs = [(0,1),(0,4),(1,5),(2,0),(2,1),(2,3),(3,1),(4,0),(4,2),(5,0),(5,1)]
    adj_a1b = out_adj(6, A1b_arcs)
    Q_a1b = [3, 4, 5]
    w_a1b = {3: Fraction(9, 20), 4: Fraction(5, 20), 5: Fraction(6, 20)}
    assert is_source_free(6, adj_a1b) and is_oriented(6, adj_a1b)
    F_a1b = end_prune_Q(6, adj_a1b, run_cl_algo_exact(6, adj_a1b, (1 << 6) - 1, sum(1 << q for q in Q_a1b), w_a1b, "A1b"), Q_a1b, w_a1b)
    assert is_qk(F_a1b, 6, adj_a1b) and weight_of(F_a1b, w_a1b) == Fraction(11, 20)

    # 2e. Oriented A4c (exact 1-swap QK Local Search with optimal CL repair + end-prune) at n=6: exact 3/5 > 1/2
    A4c_arcs = [(0,4),(1,5),(2,0),(2,1),(2,3),(3,0),(3,1),(4,2),(5,2)]
    adj_a4c = out_adj(6, A4c_arcs)
    Q_a4c = [3, 4, 5]
    w_a4c = {3: Fraction(2, 5), 4: Fraction(7, 20), 5: Fraction(5, 20)}
    assert is_source_free(6, adj_a4c) and is_oriented(6, adj_a4c)
    w_ls, F_ls = run_a4c_exact(6, adj_a4c, Q_a4c, w_a4c)
    assert is_qk(F_ls, 6, adj_a4c) and w_ls == Fraction(3, 5)

    # 2f. Oriented A5-unpruned(opt-IS) on Paley_7^+ (n=14, uniform w=(1/7)^7): exact 4/7 > 1/2
    np7, adjp7, Qp7 = build_paley7_plus()
    wp7 = {q: Fraction(1, 7) for q in Qp7}
    val_p7_unp = eval_a5_opt_is(np7, adjp7, Qp7, wp7, prune=False)
    assert val_p7_unp == Fraction(4, 7), f"Expected 4/7, got {val_p7_unp}"

    print("[PASS 2] Target 2 exact Fraction refutations verified:")
    print("   G6_A5 (n=6, digons, unif): A5-pruned(opt-IS) = 2/3 > 1/2 (refutes A1a, A1b, A2, A3-peel, A5-pruned; val_Q=0)")
    print("   Oriented witnesses: A2=5/9 (n=5), A1a=3/5 (n=6), A1b=11/20 (n=6), A4c-exact-LS=3/5 (n=6), A5-unpruned=4/7 (Paley_7^+, n=14)")


# =====================================================================
# SUITE 3: Target 3 — Exact Worst-Case Dual Weights w* & Tightest val_FSQK
# =====================================================================
def suite3():
    def build_H_plus(m, arcs):
        return 2 * m, out_adj(2 * m, list(arcs) + [(u, m + u) for u in range(m)]), list(range(m, 2 * m))

    # 3a. Paley_7^+ and RegT_9^+
    n_p7, adj_p7, Q_p7 = build_paley7_plus()
    val_p7, _, w_p7 = solve_fsqk_exact(Q_p7, enumerate_qks(n_p7, adj_p7))
    assert val_p7 == Fraction(3, 7) and all(w_p7[q] == Fraction(1, 7) for q in Q_p7)

    reg9_arcs = [(i, (i + d) % 9) for i in range(9) for d in [1, 2, 3, 4]]
    n_r9, adj_r9, Q_r9 = build_H_plus(9, reg9_arcs)
    val_r9, _, w_r9 = solve_fsqk_exact(Q_r9, enumerate_qks(n_r9, adj_r9))
    assert val_r9 == Fraction(4, 9) and all(w_r9[q] == Fraction(1, 9) for q in Q_r9)

    # 3b. SA-found T9^+ (7/16), T10^+ (23/52), 5-col K_{2,2,2,2,1}^+ (2/5), Lane47 21v C_7 (2/7)
    T9_arcs = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(1,6),(2,4),(2,6),(2,7),(2,8),(3,2),(3,4),(3,5),(3,7),(4,1),(4,7),(4,8),(5,0),(5,2),(5,4),(5,6),(5,7),(6,0),(6,3),(6,4),(6,8),(7,0),(7,1),(7,6),(7,8),(8,0),(8,1),(8,3),(8,5)]
    T10_arcs = [(0,3),(0,4),(0,7),(0,8),(1,0),(1,4),(1,6),(1,8),(1,9),(2,0),(2,1),(2,4),(2,6),(2,9),(3,1),(3,2),(3,5),(3,9),(4,3),(4,7),(4,8),(4,9),(5,0),(5,1),(5,2),(5,4),(5,8),(6,0),(6,3),(6,4),(6,5),(7,1),(7,2),(7,3),(7,5),(7,6),(8,2),(8,3),(8,6),(8,7),(8,9),(9,0),(9,5),(9,6),(9,7)]
    H5_arcs = [(0,4),(0,5),(0,6),(0,7),(1,3),(1,4),(2,0),(2,1),(2,4),(2,5),(2,7),(3,0),(3,7),(4,3),(4,6),(4,7),(4,8),(5,1),(5,3),(6,1),(6,2),(6,3),(6,5),(6,8),(7,1),(7,5),(8,0),(8,1),(8,2),(8,3),(8,5),(8,7)]

    for name, m, arcs, exp_val in [
        ("T9^+", 9, T9_arcs, Fraction(7, 16)),
        ("T10^+", 10, T10_arcs, Fraction(23, 52)),
        ("5col_K22221^+", 9, H5_arcs, Fraction(2, 5)),
    ]:
        n, adj, Q = build_H_plus(m, arcs)
        qks = enumerate_qks(n, adj)
        v_all, _, _ = solve_fsqk_exact(list(range(n)), qks)
        v_Q, _, _ = solve_fsqk_exact(Q, qks)
        assert v_all == exp_val and v_Q == exp_val, f"{name}: got {v_all}, {v_Q}"

    n21, adj21, Q21 = build_lane47_21v_c7()
    qks21 = enumerate_qks(n21, adj21)
    v21_all, _, _ = solve_fsqk_exact(list(range(n21)), qks21)
    v21_Q, _, _ = solve_fsqk_exact(Q21, qks21)
    assert v21_all == Fraction(2, 7) and v21_Q == Fraction(2, 7)

    # 3c. G9_tight & G10_tight: oriented, sf, indom-free, chi=5 achieving EXACT val_FSQK = 1/2
    #     while max_{Q IS} val_FSQK(D; Q) = 0!
    G9_arcs = [(0,1),(1,2),(1,5),(1,8),(2,5),(2,6),(2,7),(3,0),(3,6),(4,0),(4,1),(4,2),(4,7),(5,4),(5,8),(6,1),(6,4),(6,5),(7,5),(8,3)]
    G10_arcs = [(0,2),(0,4),(0,6),(0,9),(1,0),(1,2),(1,3),(1,4),(1,7),(1,9),(2,3),(3,0),(3,5),(3,7),(4,3),(4,6),(4,7),(4,9),(5,0),(5,4),(6,8),(7,0),(7,5),(7,9),(8,1),(9,2),(9,5),(9,6)]
    for name, n, arcs, supp_pair in [
        ("G9_tight", 9, G9_arcs, (3, 8)),
        ("G10_tight", 10, G10_arcs, (6, 8)),
    ]:
        adj = out_adj(n, arcs)
        assert is_source_free(n, adj) and is_oriented(n, adj) and is_indom_free(n, adj)
        assert chromatic_number(n, adj) == 5
        qks = enumerate_qks(n, adj)
        val, _, w = solve_fsqk_exact(list(range(n)), qks)
        assert val == Fraction(1, 2)
        assert w[supp_pair[0]] == Fraction(1, 2) and w[supp_pair[1]] == Fraction(1, 2)
        # Verify EVERY independent set Q has val_FSQK(D; Q) == 0 (i.e. some QK avoids Q completely)
        for mask in range(1, 1 << n):
            if is_indep(mask, adj):
                assert any((F & mask) == 0 for F in qks), f"{name}: IS {mask} not avoided!"

    print("[PASS 3] Target 3 exact Fraction primal=dual verified:")
    print("   IS-supported H^+: Paley_7^+=3/7, RegT_9^+=4/9, T9^+=7/16, T10^+=23/52, 5col=2/5, Lane47-21v=2/7")
    print("   Exact 1/2 on sf+oriented+indomF+chi=5: G9_tight (n=9) & G10_tight (n=10), BOTH with non-IS arc w*=(1/2,1/2) & val_IS=0!")


if __name__ == "__main__":
    suite1()
    suite2()
    suite3()
    print("\nALL 3 EXACT-FRACTION VERIFICATION SUITES PASSED!")
