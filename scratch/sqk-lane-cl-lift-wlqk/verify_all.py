#!/usr/bin/env python3
"""
Self-contained exact Fraction verification suite for Lane: Chvatal-Lovasz Lifted Expectation WLQK.
Verifies:
  1. 1-Line p_x <= 1/2 Lemma (algebraic + exact LP check on random digraphs with p_x^* <= 1/2).
  2. Target 1 Refutation: exact p_x^* = 1 for all x on C_3[1, E_2, 1] (n=4, alpha=2) and
     C_3[E_k, E_k, E_k] for k=1,2,3 (n=3,6,9, alpha=1,2,3, sf+indom-free).
  3. Target 2 Nuclear No-Go Theorem: exact Fraction verification of T15^indom (n=15 sf+indom-free
     tournament, strictly positive w>0) where EVERY vertex x has val_WLQK(H_x, Q_bad_x) >= 1/2
     (refuting Modified-Weight Black-Box CL-Lift, CL_Max_Emin, CL_Avg_Emin, CL_Max_Dmin, and
     every convex combination sum_x lambda(x) L_x(mu'_x)).
  4. Smallest exact Fraction counterexamples (with strictly positive w>0 where applicable):
     - T9 (n=9 sf+indom-free tournament, w>0): CL_Max_Emin = 2452/5003 < 1/2, CL_Avg_Emin < 1/2
     - T13 (n=13 sf+indom-free tournament, w>0): CL_Max_Emin = 24941/50007 < 1/2
     - G8_Dmin (n=8 alpha=3 sf+indom-free, w>0): CL_Max_Dmin = 4679/10001 < 1/2
     - G9_AvgEmin (n=9 alpha=3 sf+indom-free, w>0): CL_Avg_Emin = 88548439/199960002 < 1/2
     - G6_AvgEmax (n=6 alpha=2 sf): CL_Avg_Emax = 21688651/50000000 < 1/2
     - G7_AvgDmax (n=7 alpha=2 sf): CL_Avg_Dmax = 21070951/50000000 < 1/2
"""

from fractions import Fraction
import random
import sys
sys.path.insert(0, "scratch/sqk-lane-cl-lift-wlqk")

from cl_lift_exact import (
    cl_lift_exact_analysis, enumerate_qks, induced_subgraph,
    closed_out_mask, exact_simplex_min, is_source_free, is_indom_free,
    independence_number
)


def is_tournament(n, adj):
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            if (((adj[u] >> v) & 1) + ((adj[v] >> u) & 1)) != 1:
                return False
    return True


def verify_p_half_lemma_samples():
    """Verify the 1-Line p_x <= 1/2 Lemma on 30 random digraphs (including digons) where min_x p_x^* <= 1/2."""
    rng = random.Random(2026)
    checked = 0
    for trial in range(200):
        if checked >= 30:
            break
        n = rng.choice([4, 5, 6])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    adj[u] |= (1 << v)
        full = (1 << n) - 1
        in_mask = [0] * n
        for u in range(n):
            for v in range(n):
                if (adj[u] >> v) & 1:
                    in_mask[v] |= (1 << u)
        # Find a vertex x with p_x^* <= 1/2 and explicitly construct L_x(mu'_x)
        for x in range(n):
            hx = full & ~(adj[x] | (1 << x))
            k, sa, ov = induced_subgraph(n, adj, hx)
            if k == 0:
                # L_x(empty) = {x} covers all of V
                assert (adj[x] | (1 << x)) == full
                checked += 1
                break
            qs = enumerate_qks(k, sa)
            mq = len(qs)
            sc = [closed_out_mask(sa, q) for q in qs]
            hits = []
            lifted_cov = []
            for sq in qs:
                oq = 0
                for i in range(k):
                    if (sq >> i) & 1:
                        oq |= (1 << ov[i])
                hit = 1 if (oq & in_mask[x]) != 0 else 0
                hits.append(Fraction(hit))
                lifted = oq if hit else (oq | (1 << x))
                lifted_cov.append(closed_out_mask(adj, lifted))
            A_ge = [[Fraction(1) if ((sc[q] >> i) & 1) else Fraction(0) for q in range(mq)] for i in range(k)]
            val_p, mu = exact_simplex_min(hits, A_ge, [Fraction(1, 2)] * k, [[Fraction(1)] * mq], [Fraction(1)])
            if val_p is not None and val_p <= Fraction(1, 2):
                # Verify mu is a valid WLQK distribution on H_x
                assert sum(mu) == 1
                assert all(v >= 0 for v in mu)
                # Verify L_x(mu) covers EVERY vertex v in V(H) with prob >= 1/2, and x with prob 1
                for v in range(n):
                    cov_v = sum(mu[q] for q in range(mq) if (lifted_cov[q] >> v) & 1)
                    assert cov_v >= Fraction(1, 2), f"v={v} cov={cov_v}"
                    if v == x:
                        assert cov_v == Fraction(1), f"x={x} cov={cov_v}"
                checked += 1
                break
    assert checked == 30
    print(f"[PASS] 1-Line p_x <= 1/2 Lemma verified explicitly on {checked} digraphs (including digons).")


def verify_target1_refutations():
    # 1. C_3[1, E_2, 1] (n=4, alpha=2, sf, indom-free)
    adj4 = [10, 4, 1, 4]
    assert is_source_free(4, adj4) and is_indom_free(4, adj4) and independence_number(4, adj4) == 2
    r4 = cl_lift_exact_analysis(4, adj4)
    assert r4["min_p_star"] == Fraction(1)
    assert all(p == Fraction(1) for p in r4["p_star"])
    print("[PASS] C_3[1, E_2, 1] (n=4, alpha=2, sf+indom-free): p_x^* = 1 for all x.")

    # 2. C_3[E_k, E_k, E_k] for k=1,2,3
    for k in [1, 2, 3]:
        n = 3 * k
        adj = [0] * n
        for p in range(3):
            nxt = (p + 1) % 3
            for i in range(k):
                u = p * k + i
                for j in range(k):
                    adj[u] |= (1 << (nxt * k + j))
        assert is_source_free(n, adj) and is_indom_free(n, adj) and independence_number(n, adj) == k
        r = cl_lift_exact_analysis(n, adj)
        assert r["min_p_star"] == Fraction(1)
        assert all(p == Fraction(1) for p in r["p_star"])
        print(f"[PASS] C_3[E_{k}, E_{k}, E_{k}] (n={n}, alpha={k}, sf+indom-free): p_x^* = 1 for all x.")


def verify_bad_wlqk_certificate(name, n, adj, w, require_indom=True):
    assert is_tournament(n, adj)
    assert is_source_free(n, adj)
    if require_indom:
        assert is_indom_free(n, adj)
    assert all(v > 0 for v in w) and sum(w) == 1

    full = (1 << n) - 1
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_mask[v] |= (1 << u)

    # For every x, find an EXPLICIT distribution mu'_x supported ONLY on Q_bad_x
    # covering every z in V(H_x) with prob >= 1/2, and check E[w(N^+[L_x(Q')])] < 1/2!
    max_exp = Fraction(0)
    for x in range(n):
        hx = full & ~(adj[x] | (1 << x))
        k, sa, ov = induced_subgraph(n, adj, hx)
        assert k > 0
        qs = enumerate_qks(k, sa)
        bad_sc = []
        bad_lv = []
        for sq in qs:
            oq = 0
            for i in range(k):
                if (sq >> i) & 1:
                    oq |= (1 << ov[i])
            hit = (oq & in_mask[x]) != 0
            lifted = oq if hit else (oq | (1 << x))
            lcov = closed_out_mask(adj, lifted)
            lv = sum(w[v] for v in range(n) if (lcov >> v) & 1)
            if lv < Fraction(1, 2):
                bad_sc.append(closed_out_mask(sa, sq))
                bad_lv.append(lv)
        mq = len(bad_sc)
        assert mq > 0, f"x={x} has no bad QKs"
        A_ge = [[Fraction(1) if ((bad_sc[q] >> i) & 1) else Fraction(0) for q in range(mq)] for i in range(k)]
        val, mu = exact_simplex_min([Fraction(0)] * mq, A_ge, [Fraction(1, 2)] * k, [[Fraction(1)] * mq], [Fraction(1)])
        assert val is not None, f"x={x}: Q_bad_x does not support WLQK on H_x!"
        # Independent check of mu
        assert sum(mu) == 1 and all(v >= 0 for v in mu)
        for i in range(k):
            cov_i = sum(mu[q] for q in range(mq) if (bad_sc[q] >> i) & 1)
            assert cov_i >= Fraction(1, 2), f"x={x}, i={i}: cov={cov_i}"
        exp_x = sum(mu[q] * bad_lv[q] for q in range(mq))
        assert exp_x < Fraction(1, 2)
        if exp_x > max_exp:
            max_exp = exp_x

    res = cl_lift_exact_analysis(n, adj, w)
    assert res["CL_Max_Emin"] < Fraction(1, 2)
    assert res["CL_Avg_Emin"] < Fraction(1, 2)
    assert res["CL_Max_Dmin"] < Fraction(1, 2)
    print(
        f"[PASS] {name} (n={n}, tourn, sf=True, indom={is_indom_free(n, adj)}, w>0): "
        f"EVERY x has explicit WLQK mu'_x supported 100% on Q_bad_x! "
        f"max_x E_bad={max_exp} ({float(max_exp):.6f}) < 1/2, "
        f"CL_Max_Emin={res['CL_Max_Emin']} ({float(res['CL_Max_Emin']):.6f}), "
        f"CL_Max_Dmin={res['CL_Max_Dmin']} ({float(res['CL_Max_Dmin']):.6f})"
    )


def verify_all_counterexamples():
    # 1. Nuclear No-Go Certificate: T15^indom (sf=True, indom=True, w>0)
    adj15_indom = [5438,5940,29680,26262,15776,13768,25371,8771,6792,23601,14788,239,26824,19203,3507]
    w15_ints = [4329,1,14373,12467,1,17171,7368,4839,1,16119,1469,21859,1,1,1]
    w15_indom = [Fraction(v, sum(w15_ints)) for v in w15_ints]
    verify_bad_wlqk_certificate("T15^indom", 15, adj15_indom, w15_indom, require_indom=True)

    # 2. Smallest CL_Max_Emin counterexample: T9 (n=9 sf+indom-free tournament, w>0)
    adj9 = [212,157,168,401,324,91,398,304,39]
    w9_pos = [Fraction(v, 5003) for v in [1, 600, 1, 200, 1, 700, 800, 1500, 1200]]
    assert is_tournament(9, adj9) and is_source_free(9, adj9) and is_indom_free(9, adj9)
    r9 = cl_lift_exact_analysis(9, adj9, w9_pos)
    assert r9["CL_Max_Emin"] == Fraction(2452, 5003) < Fraction(1, 2)
    assert r9["CL_Avg_Emin"] < Fraction(1, 2)
    print(f"[PASS] T9 (n=9 tourn, sf+indom-free, w>0): CL_Max_Emin = {r9['CL_Max_Emin']} ({float(r9['CL_Max_Emin']):.6f}) < 1/2, CL_Avg_Emin = {r9['CL_Avg_Emin']} ({float(r9['CL_Avg_Emin']):.6f}) < 1/2.")

    # 3. T13 (n=13 sf+indom-free tournament, w>0)
    adj13 = [1512,4249,3747,6372,6157,1618,5526,7216,702,1243,6426,4963,805]
    w13_ints = [6780,1,15920,15650,8050,1,10650,1,1,14100,8230,18150,2480]
    w13_pos = [Fraction(v, sum(w13_ints)) for v in w13_ints]
    assert is_tournament(13, adj13) and is_source_free(13, adj13) and is_indom_free(13, adj13)
    r13 = cl_lift_exact_analysis(13, adj13, w13_pos)
    assert r13["CL_Max_Emin"] == Fraction(24941, 50007) < Fraction(1, 2)
    print(f"[PASS] T13 (n=13 tourn, sf+indom-free, w>0): CL_Max_Emin = {r13['CL_Max_Emin']} ({float(r13['CL_Max_Emin']):.6f}) < 1/2.")

    # 4. G8_Dmin (n=8, alpha=3, sf+indom-free, w>0)
    adj8 = [32,77,48,192,193,26,161,6]
    w8_ints = [275,1349,2082,1,1985,926,972,2411]
    w8_pos = [Fraction(v, sum(w8_ints)) for v in w8_ints]
    assert is_source_free(8, adj8) and is_indom_free(8, adj8) and independence_number(8, adj8) == 3
    r8 = cl_lift_exact_analysis(8, adj8, w8_pos)
    assert r8["CL_Max_Dmin"] == Fraction(4679, 10001) < Fraction(1, 2)
    print(f"[PASS] G8_Dmin (n=8, alpha=3, sf+indom-free, w>0): CL_Max_Dmin = {r8['CL_Max_Dmin']} ({float(r8['CL_Max_Dmin']):.6f}) < 1/2.")

    # 5. G9_AvgEmin (n=9, alpha=3, sf+indom-free, w>0)
    adj9_nt = [162,80,267,48,100,198,393,284,1]
    w9_nt_ints = [39,1287,1992,56,46,2648,1829,2056,46]
    w9_nt = [Fraction(v, sum(w9_nt_ints)) for v in w9_nt_ints]
    assert is_source_free(9, adj9_nt) and is_indom_free(9, adj9_nt) and independence_number(9, adj9_nt) == 3
    r9_nt = cl_lift_exact_analysis(9, adj9_nt, w9_nt)
    assert r9_nt["CL_Avg_Emin"] == Fraction(88548439, 199960002) < Fraction(1, 2)
    print(f"[PASS] G9_AvgEmin (n=9, alpha=3, sf+indom-free, w>0): CL_Avg_Emin = {r9_nt['CL_Avg_Emin']} ({float(r9_nt['CL_Avg_Emin']):.6f}) < 1/2.")

    # 6. G6_AvgEmax (n=6, alpha=2, sf)
    adj6 = [42,49,34,6,13,25]
    w6 = [Fraction(v, 10000) for v in [4021,3620,0,0,0,2359]]
    assert is_source_free(6, adj6) and independence_number(6, adj6) == 2
    r6 = cl_lift_exact_analysis(6, adj6, w6)
    assert r6["CL_Avg_Emax"] == Fraction(21688651, 50000000) < Fraction(1, 2)
    print(f"[PASS] G6_AvgEmax (n=6, alpha=2, sf): CL_Avg_Emax = {r6['CL_Avg_Emax']} ({float(r6['CL_Avg_Emax']):.6f}) < 1/2.")

    # 7. G7_AvgDmax (n=7, alpha=2, sf)
    adj7 = [110,52,27,87,33,8,52]
    w7 = [Fraction(v, 10000) for v in [1562,0,3259,4682,365,0,132]]
    assert is_source_free(7, adj7) and independence_number(7, adj7) == 2
    r7 = cl_lift_exact_analysis(7, adj7, w7)
    assert r7["CL_Avg_Dmax"] == Fraction(21070951, 50000000) < Fraction(1, 2)
    print(f"[PASS] G7_AvgDmax (n=7, alpha=2, sf): CL_Avg_Dmax = {r7['CL_Avg_Dmax']} ({float(r7['CL_Avg_Dmax']):.6f}) < 1/2.")


if __name__ == "__main__":
    verify_p_half_lemma_samples()
    verify_target1_refutations()
    verify_all_counterexamples()
    print("\nALL EXACT FRACTION CHECKS PASSED!")
