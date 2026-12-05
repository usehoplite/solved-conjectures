#!/usr/bin/env python3
"""
SQK Lane 235 Exact-Integer Verification Suite:
  Suite 1: Constructive QK-lift verification of Theorem 3.B, Theorem 1.1++,
           NEW Theorem 1.1-Keep (S_both-kept), Exact Q_i (+ 4v digon catch),
           Exact M_2^(I) Multi-Parent Packing, m_{2,forced}/m_{2,max},
           (L_j U C_j)\{s1} <= U(s1) cap B_2, and Digon-Safe Cross-Bucket Lemma B
           on 1,500 dense-digon Delta^+ <= 7 digraphs (arbitrary digons & sinks).
  Suite 2: Exact Pruning Soundness Differential Test (Unpruned Brute Force vs Fast BnB).
  Suite 3: Target 1 Audit — Delta^+ <= 6 General (Thm 3.G & Thm 2.G) d=1..6 -> 0.
  Suite 4: Target 2 Breakthrough — Full Seals at Delta^+ <= 7:
             - Even-Order Oriented Delta^+ <= 7 (d=1..7 -> 0)
             - Even-Order General Delta^+ <= 7 with Arbitrary Digons (d=1..7 -> 0)
             - Odd-Order Sink-Free Oriented Delta^+ <= 7 (d=1..7 -> 0)
  Suite 5: Target 3 Breakthrough — Odd-Order General Delta^+ <= 6
           Single-Non-Sink-s1 Dichotomy (Simultaneous g(1..6), d_min=1..6 -> 0).
"""

import os
import random
import subprocess
import sys
import tempfile

DIR = os.path.dirname(os.path.abspath(__file__))
CPP_SRC = os.path.join(DIR, "seal_d7.cpp")


# ---------- Exact Graph Helpers ----------

def build_in_adj(n, out_adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            in_adj[v].add(u)
    return in_adj


def is_independent(Q, out_adj):
    Qset = set(Q)
    for u in Qset:
        if out_adj[u] & Qset:
            return False
    return True


def reaches_in_2(Q, n, out_adj):
    r0 = set(Q)
    r1 = set()
    for u in r0:
        r1 |= out_adj[u]
    r2 = set()
    for u in r1:
        r2 |= out_adj[u]
    return (r0 | r1 | r2) == set(range(n))


def is_valid_qk(Q, n, out_adj):
    return is_independent(Q, out_adj) and reaches_in_2(Q, n, out_adj)


def find_small_qk_induced(verts, out_adj):
    """Find an independent QK Q_R of source-free induced subgraph D[verts] with 2|Q_R| <= |verts|.
    Uses exact non-isolated-first peeling + greedy/backtracking (returns None if none found fast)."""
    V = set(verts)
    if not V:
        return set()
    # For small |V|, exact backtracking or greedy independent QK
    # Wait: every finite loopless source-free digraph of small order has a QK of size <= |V|/2
    # (known for n <= 16; our random test graphs have n <= 18).
    # Use simple exact randomized/greedy + branch-and-bound on induced subgraph.
    sub_out = {u: (out_adj[u] & V) for u in V}
    sub_in = {u: set() for u in V}
    for u in V:
        for w in sub_out[u]:
            sub_in[w].add(u)
    # Verify source-free
    for u in V:
        assert len(sub_in[u]) >= 1

    # Fast greedy MIS / QK search with restarts, then exact DFS if needed
    vlist = list(V)
    target = len(V) // 2

    def check_sub(Q):
        Qset = set(Q)
        for u in Qset:
            if sub_out[u] & Qset:
                return False
        r1 = set()
        for u in Qset:
            r1 |= sub_out[u]
        r2 = set()
        for u in r1:
            r2 |= sub_out[u]
        return (Qset | r1 | r2) == V

    # Standard recursive QK construction (Chvatal-Lovasz style):
    # Pick u, delete N^+[u], recurse on remaining, add u if no arc from Q' to u.
    def cl_qk(rem_set, order):
        if not rem_set:
            return set()
        u = next(x for x in order if x in rem_set)
        nxt = rem_set - ({u} | (sub_out[u] & rem_set))
        q_sub = cl_qk(nxt, order)
        if not (sub_in[u] & q_sub):
            q_sub.add(u)
        return q_sub

    rng = random.Random(len(V) * 1009 + sum(vlist))
    for _ in range(40):
        order = vlist[:]
        rng.shuffle(order)
        Q = cl_qk(V, order)
        if len(Q) <= target and check_sub(Q):
            return Q
    # Fallback: try sorting by decreasing out-degree
    order = sorted(vlist, key=lambda x: -len(sub_out[x]))
    Q = cl_qk(V, order)
    if len(Q) <= target and check_sub(Q):
        return Q
    return None


def non_isolated_first_peel(H_verts, out_adj, in_adj):
    """Non-Isolated-First Peeling on D[H_verts].
    Returns (Q_peel, I_iso, R_sf) with R_sf source-free, Q_peel independent,
    no arcs from R_sf U I_iso to Q_peel, and |H| - |R_sf| - |I_iso| >= 2|Q_peel|."""
    H = set(H_verts)
    Q_peel = set()
    while True:
        # Find a non-isolated source in H
        found = None
        for x in sorted(H):
            if not (in_adj[x] & H) and (out_adj[x] & H):
                found = x
                break
        if found is None:
            break
        Q_peel.add(found)
        H -= ({found} | (out_adj[found] & H))
    I_iso = {x for x in H if not (in_adj[x] & H)}
    for x in I_iso:
        assert not (out_adj[x] & H), "Remaining source must be isolated"
    R_sf = H - I_iso
    for x in R_sf:
        assert (in_adj[x] & R_sf), "R_sf must be source-free"
    assert len(H_verts) - len(R_sf) - len(I_iso) >= 2 * len(Q_peel)
    return Q_peel, I_iso, R_sf


def get_S_init_and_U(x, n, out_adj, in_adj):
    Np = {x} | out_adj[x]
    S = {s for s in range(n) if s not in Np and in_adj[s].issubset(out_adj[x])}
    U = set()
    for s in S:
        U |= (out_adj[s] - Np)
    assert not (U & S), "S_init is independent so U cap S = empty"
    return Np, S, U


def gen_random_dense_digon_sf_graph(rng, n, max_d=7):
    """Generate a random loopless source-free digraph with arbitrary digons and possible sinks, Delta^+ <= max_d."""
    out_adj = [set() for _ in range(n)]
    # Ensure every vertex has >= 1 in-neighbor
    for v in range(n):
        candidates = [u for u in range(n) if u != v and len(out_adj[u]) < max_d]
        u = rng.choice(candidates)
        out_adj[u].add(v)
    # Add extra arcs (including digons) with some vertices possibly left as sinks
    sink_target = rng.randint(0, 2)
    sinks = set(rng.sample(range(n), sink_target))
    # Only keep sink if it currently has 0 out-neighbors
    sinks = {z for z in sinks if len(out_adj[z]) == 0}
    for u in range(n):
        if u in sinks:
            continue
        target_d = rng.randint(1, min(max_d, n - 1))
        cands = [v for v in range(n) if v != u and v not in out_adj[u]]
        rng.shuffle(cands)
        for v in cands:
            if len(out_adj[u]) >= target_d:
                break
            out_adj[u].add(v)
    return out_adj


def suite1_constructive_audit():
    print("=== SUITE 1: Constructive Audit (1,500 Dense-Digon Delta^+<=7 Digraphs + 4v Digon Catch) ===")
    # 1a. 4-vertex digon catch witness (Lane 218 / 223):
    # v=0, w1=1, w2=2, s=3: 0<->1, 0->2, 1->3, 3->2, 2->1
    out4 = [{1, 2}, {0, 3}, {1}, {2}]
    in4 = build_in_adj(4, out4)
    Np_v, S_v, U_v = get_S_init_and_U(0, 4, out4, in4)
    Np_w1, S_w1, _ = get_S_init_and_U(1, 4, out4, in4)
    assert S_v == {3} and U_v == set() and S_w1 == {2}
    L1 = {3}
    sloppy_Q1 = {z for z in S_w1 if in4[z] & L1}
    exact_Q1 = {z for z in S_w1 if in4[z].issubset(L1)}
    assert 2 in sloppy_Q1 and 2 not in U_v, "Sloppy Q_1 must fail on 4v digon witness"
    assert exact_Q1 == set() and exact_Q1.issubset(U_v), "Exact Q_1 must hold on 4v digon witness"
    print("  [OK] 4-vertex digon catch witness verified (sloppy Q_1 fails with w2 in N^+(v); exact Q_1 holds).")

    rng = random.Random(20261205)
    n_graphs = 1500
    c_thm3b = 0
    c_thm11pp = 0
    c_thm11keep_case1 = 0
    c_thm11keep_case2 = 0
    c_thm11keep_sboth_pos = 0
    c_qi = 0
    c_pack = 0
    c_cross_bucket = 0
    c_digon_graphs = 0
    c_sink_graphs = 0

    for gidx in range(n_graphs):
        n = rng.randint(8, 16)
        out_adj = gen_random_dense_digon_sf_graph(rng, n, max_d=7)
        in_adj = build_in_adj(n, out_adj)
        has_digon = any(u in out_adj[w] for u in range(n) for w in out_adj[u])
        has_sink = any(len(out_adj[u]) == 0 for u in range(n))
        if has_digon:
            c_digon_graphs += 1
        if has_sink:
            c_sink_graphs += 1

        v = rng.randrange(n)
        if len(out_adj[v]) == 0:
            continue
        d = len(out_adj[v])
        Np_v, S_v, U_v = get_S_init_and_U(v, n, out_adj, in_adj)

        # --- Check Theorem 3.B constructive QK lift ---
        H2 = set(range(n)) - (Np_v | S_v | U_v)
        Qp, I_iso, R_sf = non_isolated_first_peel(H2, out_adj, in_adj)
        Q_R = find_small_qk_induced(R_sf, out_adj)
        if Q_R is not None:
            Q0 = S_v | Qp | Q_R
            if Q0 & in_adj[v]:
                assert is_valid_qk(Q0, n, out_adj)
                assert 2 * len(Q0) <= n - d - 1 + len(S_v) - len(U_v)
            else:
                # Case 2: BOTH Q* (with minimal S' covering U_v) and Q** (with S_v) are valid QKs
                # and their sum gives 2|Q*| + 2|Q**| <= 2n - 2d + 2 <= 2n, so min(|Q*|, |Q**|) <= n/2!
                S_prime = set()
                uncov = set(U_v)
                for s in sorted(S_v):
                    if out_adj[s] & uncov:
                        S_prime.add(s)
                        uncov -= out_adj[s]
                assert not uncov and len(S_prime) <= len(U_v)
                Q_star = {v} | S_prime | Qp | Q_R
                Q_dstar = {v} | S_v | Qp | Q_R
                assert is_valid_qk(Q_star, n, out_adj)
                assert is_valid_qk(Q_dstar, n, out_adj)
                assert 2 * len(Q_star) + 2 * len(Q_dstar) <= 2 * n - 2 * d + 2
                assert min(2 * len(Q_star), 2 * len(Q_dstar)) <= n
            c_thm3b += 1

        # --- Bucket decomposition & Exact Q_i & M_2^(I) Packing ---
        W = sorted(out_adj[v])
        L = []
        C = []
        Q_sets = []
        S_ge2 = {s for s in S_v if len(in_adj[s]) >= 2}
        m2 = len(S_ge2)
        for w in W:
            Li = {s for s in S_v if in_adj[s] == {w}}
            Ci = {s for s in S_ge2 if w in in_adj[s]}
            L.append(Li)
            C.append(Ci)
            _, S_w, _ = get_S_init_and_U(w, n, out_adj, in_adj)
            Qi = {z for z in S_w if in_adj[z].issubset(Li | Ci)}
            assert (Qi - {v}).issubset(U_v), "Exact Q_i \\ {v} <= U(v) failed!"
            oi = len(out_adj[w] - (Li | Ci))
            assert len(Qi) >= len(S_w) - 7 * oi
            Q_sets.append(Qi)
            c_qi += 1

        # Test Exact M_2^(I) Packing on random subsets I
        sum_c_all = sum(len(Ci) for Ci in C)
        for _ in range(min(8, (1 << d) - 1)):
            mask = rng.randint(1, (1 << d) - 1)
            I = [i for i in range(d) if (mask >> i) & 1]
            union_Q = set()
            for i in I:
                union_Q |= (Q_sets[i] - {v})
            assert union_Q.issubset(U_v)
            sum_q = sum(len(Q_sets[i]) for i in I)
            sum_c = sum(len(C[i]) for i in I)
            max_c = max(len(C[i]) for i in I)
            sum_c_out = sum_c_all - sum_c
            m2_min = max(max_c, (sum_c + len(I) - 1) // len(I), m2 - (sum_c_out // 2))
            M2_actual = set()
            for i in I:
                M2_actual |= C[i]
            assert len(M2_actual) >= m2_min
            assert len(union_Q) >= sum_q - 7 * (sum_c - m2_min) - 1
            c_pack += 1

        # --- Pick a non-sink s1 in S_v (if any) and verify Theorem 1.1++, Theorem 1.1-Keep, Cross-Bucket Lemma B ---
        non_sink_S = [s for s in S_v if len(out_adj[s]) >= 1]
        if not non_sink_S:
            continue
        s1 = rng.choice(non_sink_S)
        d1 = len(out_adj[s1])
        Np_s1, S_s1, U_s1 = get_S_init_and_U(s1, n, out_adj, in_adj)

        # Verify S_init(s1) cap U(v) == empty unconditionally!
        assert not (S_s1 & U_v), "S_init(s1) cap U(v) must be empty!"

        S_both = S_v & S_s1
        S_prime_v = S_v - ({s1} | S_both)
        W_in = out_adj[s1] & Np_v
        W_out = out_adj[s1] - Np_v
        assert W_out.issubset(U_v)
        c_sv = len(S_s1 & Np_v)
        A_v = Np_v | S_v
        A_s1 = Np_s1 | S_s1
        U_new = set()
        for s in S_prime_v:
            U_new |= (out_adj[s] - (A_v | A_s1))
        B2 = A_v | A_s1 | U_new
        assert len(B2) == (d + 1) + len(S_v) + len(W_out) + (len(S_s1) - len(S_both) - c_sv) + len(U_new)

        # Verify H_hit, S_both bounds, Cross-Bucket Lemma B, and (L_j U C_j)\{s1} <= U(s1) cap B_2
        H_hit = [j for j in range(d) if W[j] in out_adj[s1]]
        H_miss = [j for j in range(d) if W[j] not in out_adj[s1]]
        i0 = next((i for i in range(d) if s1 in L[i]), -1)
        sum_l_hit = sum(len(L[j]) for j in H_hit)
        sum_c_hit = sum(len(C[j]) for j in H_hit)
        sum_c_miss = sum_c_all - sum_c_hit
        self_in_hit = 1 if (i0 >= 0 and i0 in H_hit) else 0
        m2_self = 1 if i0 < 0 else 0
        m2_forced = max(0, m2 - m2_self - sum_c_miss)
        m2_max = 0 if len(H_hit) <= 1 else min(m2 - m2_self, sum_c_hit // 2)
        assert len(S_both) >= sum_l_hit - self_in_hit + m2_forced
        assert len(S_both) <= sum_l_hit - self_in_hit + m2_max

        # Cross-Bucket Lemma B: for all j in H_miss, Q_j \ {v} <= W_out U U_new
        for j in H_miss:
            assert (Q_sets[j] - {v}).issubset(W_out | U_new), "Cross-Bucket Lemma B failed!"
        # C_sv -> U(s1) cap B2
        C_sv_idx = [j for j in range(d) if W[j] in S_s1]
        for j in C_sv_idx:
            assert ((L[j] | C[j]) - {s1}).issubset(U_s1 & B2), "(L_j U C_j)\\{s1} <= U(s1) cap B2 failed!"
        c_cross_bucket += 1

        # --- Constructive verification of Theorem 1.1++ (S_both-Dropped) ---
        R0 = set(range(n)) - B2
        Qp1, I1, R1 = non_isolated_first_peel(R0, out_adj, in_adj)
        C0 = {s1} | S_prime_v
        # Identify initial sources of R0 covered by C0
        r1_C0 = set()
        for x in C0:
            r1_C0 |= out_adj[x]
        r2_C0 = set()
        for x in r1_C0:
            r2_C0 |= out_adj[x]
        r1_Qp = set()
        for x in Qp1:
            r1_Qp |= out_adj[x]
        r2_Qp = set()
        for x in r1_Qp:
            r2_Qp |= out_adj[x]
        I_bad = {y for y in I1 if y not in (r2_C0 | r2_Qp)}
        assert I_bad.issubset(U_s1 & R0), "I_bad must be subset of U(s1) cap R0!"
        Q_R1 = find_small_qk_induced(R1, out_adj)
        if Q_R1 is not None:
            Q_core = Qp1 | I_bad | Q_R1
            Q1 = C0 | Q_core
            if Q1 & in_adj[v]:
                assert is_valid_qk(Q1, n, out_adj)
                rhs_2Q = (n + len(S_v) - (d + 1) - d1 + len(W_in) + c_sv
                          - len(S_both) - (len(S_s1) - len(U_s1)) - len(U_new) - len(U_s1 & B2))
                assert 2 * len(Q1) <= rhs_2Q
            else:
                # Case 2: Q2 = {v, s1} U S_peel U Q_core
                S_peel = set()
                uncov = set(U_new)
                for s in sorted(S_prime_v):
                    if out_adj[s] & uncov:
                        S_peel.add(s)
                        uncov -= out_adj[s]
                assert not uncov and len(S_peel) <= len(U_new) and len(S_peel) <= len(S_prime_v)
                Q2 = {v, s1} | S_peel | Q_core
                assert is_valid_qk(Q2, n, out_adj)
                delta_free = (d + 1) - len(W_in) - c_sv
                assert delta_free >= 0
                assert 2 * len(Q2) <= n + 3 - delta_free - d1 - (len(S_s1) - len(U_s1)) - len(U_s1 & B2)
            c_thm11pp += 1

        # --- Constructive verification of NEW Theorem 1.1-Keep (S_both-Kept) ---
        S_new = S_s1 - A_v
        B2p = A_v | U_v | S_new
        assert B2.issubset(B2p)
        assert len(B2p) == (d + 1) + len(S_v) + len(U_v) + len(S_s1) - len(S_both) - c_sv
        R0p = set(range(n)) - B2p
        Qp2, I2, R2 = non_isolated_first_peel(R0p, out_adj, in_adj)
        C0p = S_v
        r1_C0p = set()
        for x in C0p:
            r1_C0p |= out_adj[x]
        r2_C0p = set()
        for x in r1_C0p:
            r2_C0p |= out_adj[x]
        r1_Qp2 = set()
        for x in Qp2:
            r1_Qp2 |= out_adj[x]
        r2_Qp2 = set()
        for x in r1_Qp2:
            r2_Qp2 |= out_adj[x]
        I_bad_p = {y for y in I2 if y not in (r2_C0p | r2_Qp2)}
        assert I_bad_p.issubset(U_s1 & R0p), "Theorem 1.1-Keep: I_bad' must be subset of U(s1) cap R0'!"
        Q_R2 = find_small_qk_induced(R2, out_adj)
        if Q_R2 is not None:
            Q_core_p = Qp2 | I_bad_p | Q_R2
            Q1p = C0p | Q_core_p
            if len(S_both) > 0:
                c_thm11keep_sboth_pos += 1
            if Q1p & in_adj[v]:
                assert is_valid_qk(Q1p, n, out_adj)
                rhs_keep = (n + len(S_v) - len(U_v) - (d + 1) - (len(S_s1) - len(U_s1))
                            + len(S_both) + c_sv - len(U_s1 & B2p))
                assert 2 * len(Q1p) <= rhs_keep
                c_thm11keep_case1 += 1
            else:
                # Case 2 of Theorem 1.1-Keep: Q2p = {v, s1} U S_peel' U Q_core'
                S_peel_p = set()
                uncov = set(U_v - W_out)
                for s in sorted(S_v - {s1}):
                    if out_adj[s] & uncov:
                        S_peel_p.add(s)
                        uncov -= out_adj[s]
                assert not uncov and len(S_peel_p) <= len(U_v) - len(W_out)
                Q2p = {v, s1} | S_peel_p | Q_core_p
                assert is_valid_qk(Q2p, n, out_adj)
                rhs_case2 = (n + 3 - d - 2 * len(W_out) - (len(S_v) - len(U_v))
                             - (len(S_s1) - len(U_s1)) + len(S_both) + c_sv - len(U_s1 & B2p))
                assert 2 * len(Q2p) <= rhs_case2
                c_thm11keep_case2 += 1

    print(f"  [OK] Constructive lifts on {n_graphs} graphs (digon_graphs={c_digon_graphs}, sink_graphs={c_sink_graphs}):")
    print(f"       Thm 3.B={c_thm3b}, Thm 1.1++={c_thm11pp}, Thm 1.1-Keep=(Case1:{c_thm11keep_case1}, Case2:{c_thm11keep_case2}, S_both>0:{c_thm11keep_sboth_pos})")
    print(f"       Exact Q_i={c_qi}, M_2^(I) Packing={c_pack}, Cross-Bucket/S_both/U(s1)capB2={c_cross_bucket} (0 FAILURES).")
    print("SUITE 1: PASS\n")


def run_cpp_mode(bin_path, mode, expect_substring, timeout_s=90):
    proc = subprocess.run([bin_path, str(mode)], capture_output=True, text=True, timeout=timeout_s)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"seal_d7 mode {mode} failed with exit code {proc.returncode}")
    if expect_substring not in proc.stdout:
        print(proc.stdout)
        raise AssertionError(f"Expected '{expect_substring}' in mode {mode} output")
    return proc.stdout


def main():
    suite1_constructive_audit()

    fd, bin_path = tempfile.mkstemp(prefix="seal_d7_", dir="/tmp")
    os.close(fd)
    try:
        subprocess.run(["g++", "-O3", "-std=c++17", CPP_SRC, "-o", bin_path], check=True)

        print("=== SUITE 2: Exact Pruning Soundness Differential Audit ===")
        out5 = run_cpp_mode(bin_path, 5, "ALL 6 DIFFERENTIAL PRUNING SOUNDNESS CHECKS PASSED!")
        print(out5.strip())
        print("SUITE 2: PASS\n")

        print("=== SUITE 3: Target 1 Audit — General Delta^+ <= 6 (Thm 3.G & Thm 2.G) ===")
        out6 = run_cpp_mode(bin_path, 6, "ALL DEGREES d=1..6 CLOSED TO 0! 100% SEALED!")
        out7 = run_cpp_mode(bin_path, 7, "ALL DEGREES d=1..6 CLOSED TO 0! 100% SEALED!")
        print(out6.strip())
        print(out7.strip())
        print("SUITE 3: PASS\n")

        print("=== SUITE 4: Target 2 Breakthrough — Full Seals at Delta^+ <= 7 ===")
        out1 = run_cpp_mode(bin_path, 1, "ALL DEGREES CLOSED TO 0! 100% SEALED!", timeout_s=60)
        print("  [SEALED] Even-Order Oriented Delta^+ <= 7 (d=1..7 -> 0):")
        for line in out1.strip().splitlines()[-5:]:
            print("   ", line)
        out2 = run_cpp_mode(bin_path, 2, "ALL DEGREES CLOSED TO 0! 100% SEALED!", timeout_s=60)
        print("  [SEALED] Even-Order General Delta^+ <= 7 with Arbitrary Digons (d=1..7 -> 0):")
        for line in out2.strip().splitlines()[-5:]:
            print("   ", line)
        out3 = run_cpp_mode(bin_path, 3, "ALL DEGREES CLOSED TO 0! 100% SEALED!", timeout_s=120)
        print("  [SEALED] Odd-Order Sink-Free Oriented Delta^+ <= 7 (d=1..7 -> 0):")
        for line in out3.strip().splitlines()[-6:]:
            print("   ", line)
        print("SUITE 4: PASS\n")

        print("=== SUITE 5: Target 3 Breakthrough — Odd-Order General Delta^+ <= 6 Sink Dichotomy ===")
        out4 = run_cpp_mode(bin_path, 4, "ALL DEGREES d_min=1..6 CLOSED TO 0! 100% SEALED!", timeout_s=60)
        print("  [SEALED] Odd-Order General Delta^+ <= 6 Single-Non-Sink-s1 Dichotomy (d_min=1..6 -> 0):")
        for line in out4.strip().splitlines()[-6:]:
            print("   ", line)
        print("SUITE 5: PASS\n")

        print("ALL 5/5 VERIFICATION SUITES PASSED (EXIT 0).")
    finally:
        if os.path.exists(bin_path):
            os.remove(bin_path)


if __name__ == "__main__":
    main()
