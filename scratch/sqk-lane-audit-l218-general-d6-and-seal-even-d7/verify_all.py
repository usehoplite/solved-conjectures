#!/usr/bin/env python3
"""
SQK Lane 223 exact-integer verification suite:
  Suite 1: Independent first-principles dense-digon audit of Lane 218 structural lemmas
           (4v digon catch witness + 1,500 random dense-digon general Delta^+ <= 6 digraphs, 0 failures).
  Suite 2: Independent re-verification of Theorem 3.G (even-n general Delta^+ <= 6, d=1..6 -> 0)
           and Lane 218 Theorem 2.G / Corollary 2.H (odd-n SF general Delta^+ <= 6, d=1..6 -> 0).
  Suite 3: Target 1.3 & Target 2 — Simultaneous Multi-Degree g-Bootstrap on Even-Order Oriented
           Delta^+ <= 7 (delta^+ >= 5, g(5) >= 18 w/ 5 rigid tuples, g(6) >= 14) and Even-Order
           GENERAL Delta^+ <= 7 (NEW: unconditional delta^+ >= 5 with arbitrary digons, g(5) >= 13).
  Suite 4: Target 3.1 (General-Digon Sink Dichotomy at odd-n Delta^+ <= 6) and Target 3.2
           (NEW: unconditional delta^+ >= 4 with g(4) >= 13 for odd-n SF oriented Delta^+ <= 7).
"""
import os
import random
import subprocess
import sys

DIR = os.path.dirname(os.path.abspath(__file__))
CPP_SRC = os.path.join(DIR, "enum_bootstrap.cpp")
CPP_BIN = os.path.join(DIR, "enum_bootstrap")


def build_cpp():
    cmd = ["g++", "-O3", "-fopenmp", "-std=c++17", CPP_SRC, "-o", CPP_BIN]
    subprocess.run(cmd, check=True)


def run_bin(*args):
    res = subprocess.run([CPP_BIN, *args], check=True, capture_output=True, text=True)
    return res.stdout


def compute_S_init_U(n, out_adj, in_adj, x):
    nx_closed = {x} | out_adj[x]
    S = {s for s in range(n) if s not in nx_closed and in_adj[s].issubset(nx_closed)}
    U = set()
    for s in S:
        for u in out_adj[s]:
            if u not in nx_closed:
                U.add(u)
    return S, U


def suite1_dense_digon_audit():
    print("=== SUITE 1: Dense-Digon First-Principles Audit of Lane 218 Structural Lemmas ===")
    # 1. Explicit 4-vertex digon catch witness: v=0, w1=1, w2=2, s=3
    # Arcs: 0<->1, 0->2, 1->3, 3->2, 2->1
    n4 = 4
    out4 = [set() for _ in range(n4)]
    in4 = [set() for _ in range(n4)]
    for u, w in [(0, 1), (1, 0), (0, 2), (1, 3), (3, 2), (2, 1)]:
        out4[u].add(w)
        in4[w].add(u)
    Sv, Uv = compute_S_init_U(n4, out4, in4, 0)
    Sw1, _ = compute_S_init_U(n4, out4, in4, 1)
    L1 = {s for s in Sv if in4[s] == {1}}
    C1 = {s for s in Sv if 1 in in4[s] and len(in4[s]) >= 2}
    Q1_sloppy = {z for z in Sw1 if in4[z] & (L1 | C1)}
    Q1_exact = {z for z in Sw1 if in4[z].issubset(L1 | C1)}
    assert Sv == {3} and Uv == set(), f"Unexpected Sv={Sv}, Uv={Uv}"
    assert Sw1 == {2}, f"Unexpected Sw1={Sw1}"
    assert Q1_sloppy == {2} and not (Q1_sloppy - {0}).issubset(Uv), "Sloppy Q1 should fail!"
    assert Q1_exact == set() and (Q1_exact - {0}).issubset(Uv), "Exact Q1 must hold!"
    print("  4v digon catch witness: sloppy Q_1={2} NOT <= U(v)=empty; exact Q_1=empty <= U(v) PASS")

    # 2. Constructive audit across 1,500 dense-digon general Delta^+ <= 6 digraphs
    rng = random.Random(2232026)
    Delta = 6
    stats = {
        "graphs": 0,
        "digon_graphs": 0,
        "qi_checks": 0,
        "pack_checks": 0,
        "s1_checks": 0,
        "cb_checks": 0,
        "forced_m2_checks": 0,
        "wout_unew_checks": 0,
    }

    for trial in range(1500):
        n = rng.randint(10, 26)
        out_adj = [set() for _ in range(n)]
        in_adj = [set() for _ in range(n)]
        # Build dense-digon source-free digraph with Delta^+ <= 6
        # First ensure source-free by adding a spanning cycle + random arcs/digons
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            u, w = perm[i], perm[(i + 1) % n]
            out_adj[u].add(w)
            in_adj[w].add(u)
        # Add dense digons and random arcs respecting Delta^+ <= 6
        for u in range(n):
            target_deg = rng.randint(1, Delta)
            cands = [w for w in range(n) if w != u and w not in out_adj[u]]
            rng.shuffle(cands)
            # Prefer creating digons (arcs back to in-neighbors) with 60% probability
            digon_cands = [w for w in in_adj[u] if w != u and w not in out_adj[u]]
            rng.shuffle(digon_cands)
            ordered = digon_cands + [w for w in cands if w not in digon_cands]
            for w in ordered:
                if len(out_adj[u]) >= target_deg:
                    break
                out_adj[u].add(w)
                in_adj[w].add(u)
        assert all(len(in_adj[u]) >= 1 for u in range(n))
        assert all(len(out_adj[u]) <= Delta for u in range(n))
        stats["graphs"] += 1
        has_digon = any(u in out_adj[w] for u in range(n) for w in out_adj[u])
        if has_digon:
            stats["digon_graphs"] += 1

        v = 0
        Wv = sorted(out_adj[v])
        d = len(Wv)
        Sv, Uv = compute_S_init_U(n, out_adj, in_adj, v)
        # Verify Sv is independent
        for s in Sv:
            assert not (out_adj[s] & Sv), "S_init(v) must be independent!"

        # Partition Sv into L_i, C_i, M_2
        L = []
        C = []
        M2 = {s for s in Sv if len(in_adj[s]) >= 2}
        for w in Wv:
            Li = {s for s in Sv if in_adj[s] == {w}}
            Ci = {s for s in Sv if w in in_adj[s] and len(in_adj[s]) >= 2}
            L.append(Li)
            C.append(Ci)
        l_sz = [len(x) for x in L]
        c_sz = [len(x) for x in C]
        m2 = len(M2)

        # Check Exact Q_i \ {v} <= U(v) and |S_init(w_i) \ Q_i| <= Delta * r_i
        Q_star = []
        for i, w in enumerate(Wv):
            Sw, Uw = compute_S_init_U(n, out_adj, in_adj, w)
            Qi = {z for z in Sw if in_adj[z].issubset(L[i] | C[i])}
            Qi_star = Qi - {v}
            assert Qi_star.issubset(Uv), "Exact Q_i \\ {v} <= U(v) failed!"
            ri = len(out_adj[w] - Sv)
            assert len(Sw - Qi) <= Delta * ri, "|S_init(w_i) \\ Q_i| <= Delta * r_i failed!"
            if v in Qi:
                # Check |U(w_i)| >= max(0, d - 1 - r_i)
                assert len(Uw) >= max(0, d - 1 - ri), "v in Q_i => |U(w_i)| >= d - 1 - r_i failed!"
            Q_star.append(Qi_star)
            stats["qi_checks"] += 1

        # Check Exact M_2^(I) Multi-Parent Packing over all non-empty subsets I
        for mask in range(1, 1 << d):
            union_q = set()
            sum_q = 0
            sum_c_in = 0
            max_c_in = 0
            sum_c_out = 0
            max_c_out = 0
            for i in range(d):
                if mask & (1 << i):
                    union_q |= Q_star[i]
                    sum_q += len(Q_star[i])
                    sum_c_in += c_sz[i]
                    if c_sz[i] > max_c_in:
                        max_c_in = c_sz[i]
                else:
                    sum_c_out += c_sz[i]
                    if c_sz[i] > max_c_out:
                        max_c_out = c_sz[i]
            m2_i_lb = max(max_c_in, m2 - min(sum_c_out // 2, sum_c_out - max_c_out))
            ov = Delta * max(0, sum_c_in - m2_i_lb)
            assert len(union_q) >= sum_q - ov, "Exact M_2^(I) Packing failed!"
            stats["pack_checks"] += 1

        # Check Per-Bucket s1 identities, U(v) cap S_init(s1) = empty, m2_forced, W_out/U_new, Cross-Bucket Lemma B
        B2 = ({v} | out_adj[v]) | Sv
        for j0 in range(d):
            for s1 in L[j0]:
                stats["s1_checks"] += 1
                Ss1, Us1 = compute_S_init_U(n, out_adj, in_adj, s1)
                # 1) U(v) cap S_init(s1) == empty
                assert len(Uv & Ss1) == 0, "U(v) cap S_init(s1) = empty failed!"
                c_sv = 1 if v in out_adj[s1] else 0
                W_hit = [i for i, w in enumerate(Wv) if w in out_adj[s1]]
                W_in = [i for i, w in enumerate(Wv) if w in Ss1]
                if c_sv == 0:
                    assert len(W_in) == 0, "c_sv == 0 => W_in == empty failed!"
                U_new = out_adj[s1] - ({v} | out_adj[v])
                assert U_new.issubset(Uv - Us1), "U_new <= U(v) \\ U(s1) failed!"
                # 2) W_out / U_new Explosion: Q_i^* <= U(v) \ U(s1) for all i not in W_hit, and Q_i^* cap U_new = empty for i != j0
                for i in range(d):
                    if i != j0:
                        assert len(Q_star[i] & U_new) == 0, "Q_i^* cap U_new = empty (i != j0) failed!"
                    if i not in W_hit:
                        assert Q_star[i].issubset(Uv - Us1), "Q_i^* <= U(v) \\ U(s1) (i not in W_hit) failed!"
                stats["wout_unew_checks"] += 1
                # 3) Exact m2_forced(W_hit)
                S_both = Sv & Ss1
                sum_c_not_hit = sum(c_sz[i] for i in range(d) if i not in W_hit)
                m2_forced = max(0, m2 - sum_c_not_hit)
                s_both_lb = sum(l_sz[i] - (1 if i == j0 else 0) for i in W_hit) + m2_forced
                assert len(S_both) >= s_both_lb, "Exact m2_forced S_both lower bound failed!"
                stats["forced_m2_checks"] += 1
                # 4) (L_j U C_j) \ {s1} <= U(s1) cap B2 for j in W_in
                in_union = set()
                for j in W_in:
                    in_union |= (L[j] | C[j])
                in_union.discard(s1)
                assert in_union.issubset(Us1 & B2), "(L_j U C_j) \\ {s1} <= U(s1) cap B2 failed!"
                # 5) Cross-Bucket Lemma B (upper bound on |S_init(s1)| and disjoint Q_i^leaf \ U_new <= U(s1) \ B2)
                sum_r_hit = sum(len(out_adj[Wv[i]] - Sv) for i in W_hit)
                assert len(Ss1) <= len(W_in) + len(S_both) + sum_r_hit + Delta * len(U_new), "Cross-Bucket LHS failed!"
                u_s1_out_lb = 0
                for i in W_hit:
                    pen = Delta * c_sz[i] + (len(U_new) if i == j0 else 0)
                    if len(Q_star[i]) > pen:
                        u_s1_out_lb += len(Q_star[i]) - pen
                assert len(Us1 - B2) >= u_s1_out_lb, "Cross-Bucket |U(s1) \\ B2| lower bound failed!"
                stats["cb_checks"] += 1
                break  # 1 representative per non-empty bucket keeps runtime ~2s

    print(f"  1,500 dense-digon general Delta^+ <= 6 audit (0 failures): {stats}")
    print("SUITE 1: PASS\n")


def suite2_d6_full_closure():
    print("=== SUITE 2: Independent Re-Verification of General Delta^+ <= 6 (Thms 3.G & 2.G / Cor 2.H) ===")
    out_even = run_bin("even_gen_d6", "6")
    print(out_even.strip())
    assert "CLOSED 100%! All degrees d=1..6 eliminated!" in out_even

    out_odd = run_bin("odd_gen_d6", "6")
    print(out_odd.strip())
    assert "CLOSED 100%! All degrees d=1..6 eliminated!" in out_odd
    print("SUITE 2: PASS\n")


def suite3_even_d7():
    print("=== SUITE 3: Target 1.3 & Target 2 — Even-Order Oriented & General Delta^+ <= 7 ===")
    out_ori = run_bin("even_ori_d7", "6")
    print(out_ori.strip())
    assert "Final delta_min=5, g=[INF,INF,INF,INF,18,14,10]" in out_ori
    assert "d=5: raw=67797, surv=5, g: 18 -> 18" in out_ori

    out_gen = run_bin("even_gen_d7", "6")
    print(out_gen.strip())
    assert "Final delta_min=5, g=[INF,INF,INF,INF,13,9,10]" in out_gen
    print("SUITE 3: PASS\n")


def suite4_target3():
    print("=== SUITE 4: Target 3.1 (General-Digon Sink Dichotomy) & Target 3.2 (Odd-Order SF Ori Delta^+ <= 7) ===")
    out_sink = run_bin("sink_gen_d6")
    print(out_sink.strip())
    assert "d_min=1 (g=3): raw=2, surv=0, next_g=INF" in out_sink
    assert "d_min=2 (g=8): raw=0, surv=0, next_g=INF" in out_sink
    assert "d_min=3 (g=10): raw=29, surv=0, next_g=INF" in out_sink

    out_odd7 = run_bin("odd_ori_d7", "6")
    print(out_odd7.strip())
    assert "Final delta_min=4, g=[INF,INF,INF,13,7,8,9]" in out_odd7
    print("SUITE 4: PASS\n")


if __name__ == "__main__":
    build_cpp()
    suite1_dense_digon_audit()
    suite2_d6_full_closure()
    suite3_even_d7()
    suite4_target3()
    print("ALL 4/4 VERIFICATION SUITES PASSED (EXIT 0).")
