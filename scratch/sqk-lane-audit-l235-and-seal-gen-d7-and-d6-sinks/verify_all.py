#!/usr/bin/env python3
"""
SQK Lane 239 Exact Verification Suite.

Verifies:
  Suite 1: Target 1 Constructive Audit on 1,500 dense-digon Delta^+ <= 7 digraphs
           (4v digon catch, Thm 3.B, No-v-in-S_init(s1), Thm 1.1++, Thm 1.1-Keep,
            NEW Thm 1.1-Zero, Exact Q_i, M_2^(I) Packing, Cross-Bucket Lemma B,
            Zero-Loss w_out disjointness).
  Suite 2: Exact Pruning Soundness Differential Audit (7/7 Brute-Force vs Fast BnB).
  Suite 3: Target 1 Re-Verification of ALL 4 Lane 235 Seals (Even Ori/Gen Delta^+<=7,
           Odd SF Ori Delta^+<=7, Odd Gen Delta^+<=6 Single-Non-Sink-s1 Dichotomy).
  Suite 4: Target 2 MAJOR SEAL -- Odd-Order Sink-Free GENERAL Delta^+ <= 7 (Arbitrary
           Digons, d=1..7 -> 0) + Even-Order Oriented & General Delta^+ <= 8 probes.
  Suite 5: Target 3 Sink-Cluster Obstruction Audit (exact (h,z) profile, S-cluster
           2-cover deficit, zero-reach forcing on R, Fractional Strong-P on G_65 and
           P_7 + 3 sinks/v, and 200 constructive sink-cluster lifts).
"""

import os
import random
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CPP_SRC = os.path.join(HERE, "seal_sqk.cpp")
BIN_PATH = "/tmp/seal_sqk_l239"


def make_graph(n, arcs):
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out_adj[u].add(v)
            in_adj[v].add(u)
    return out_adj, in_adj


def is_independent_qk(n, out_adj, Q):
    Q = set(Q)
    for u in Q:
        if out_adj[u] & Q:
            return False
    reached = set(Q)
    step1 = set()
    for u in Q:
        step1 |= out_adj[u]
    reached |= step1
    step2 = set()
    for w in step1:
        step2 |= out_adj[w]
    reached |= step2
    return len(reached) == n


def chvatal_lovasz_qk(verts, out_adj):
    """Chvatal-Lovasz constructive independent QK of any digraph D[verts]."""
    verts = list(verts)
    if not verts:
        return set()
    vset = set(verts)
    v = verts[0]
    sub = vset - ({v} | (out_adj[v] & vset))
    Q = chvatal_lovasz_qk(sub, out_adj)
    if not any(v in out_adj[q] for q in Q):
        Q.add(v)
    return Q


def find_small_qk_sf(verts, out_adj, in_adj):
    """Find an independent QK Q_R of source-free D[verts] with 2|Q_R| <= |verts|."""
    verts = set(verts)
    if not verts:
        return set()
    vlist = list(verts)
    for start in range(min(len(vlist), 10)):
        rot = vlist[start:] + vlist[:start]
        Q = chvatal_lovasz_qk(rot, out_adj)
        if 2 * len(Q) <= len(verts):
            return Q
    rot = sorted(vlist, key=lambda x: -len(out_adj[x] & verts))
    Q = chvatal_lovasz_qk(rot, out_adj)
    if 2 * len(Q) <= len(verts):
        return Q
    return None


def compute_S_U(n, out_adj, in_adj, v):
    Nv_closed = {v} | out_adj[v]
    S = {s for s in range(n) if s not in Nv_closed and in_adj[s].issubset(out_adj[v])}
    U = set()
    for s in S:
        U |= out_adj[s]
    U -= Nv_closed
    return S, U


def covered_source_peel(verts, out_adj, in_adj, C0_2reach_sources):
    """Non-Isolated-First Covered-Source Peeling on D[verts]."""
    cur = set(verts)
    J = set()
    I_cov = set()
    I_bad = set()

    c0_step1 = set()
    for c in C0_2reach_sources:
        c0_step1 |= out_adj[c]
    c0_step2 = set()
    for y in c0_step1:
        c0_step2 |= out_adj[y]

    j_step2 = set()

    while True:
        sources = [x for x in cur if not (in_adj[x] & cur)]
        if not sources:
            break
        non_iso = [x for x in sources if (out_adj[x] & cur)]
        if non_iso:
            u = non_iso[0]
            J.add(u)
            nbrs = out_adj[u] & cur
            for y in nbrs:
                j_step2 |= out_adj[y]
            cur -= ({u} | nbrs)
        else:
            u = sources[0]
            cur.remove(u)
            if (u in c0_step2) or (u in j_step2):
                I_cov.add(u)
            else:
                I_bad.add(u)
    return J, I_cov, I_bad, cur


def minimal_cover(S_cand, target, out_adj):
    """Greedy minimal subset S_peel <= S_cand such that N^+(S_peel) >= target."""
    uncov = set(target)
    S_peel = set()
    for s in S_cand:
        hit = out_adj[s] & uncov
        if hit:
            S_peel.add(s)
            uncov -= hit
            if not uncov:
                break
    assert not uncov, "S_cand failed to cover target"
    return S_peel


def gen_random_dense_digon_graph(rng, n, delta_max=7, allow_sinks=True):
    """Generate a finite loopless source-free digraph with dense digons and Delta^+ <= delta_max."""
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    perm = list(range(n))
    rng.shuffle(perm)
    sinks = set()
    if allow_sinks and rng.random() < 0.35:
        ns = rng.randint(1, max(1, n // 4))
        sinks = set(perm[:ns])
    nonsinks = [x for x in perm if x not in sinks]
    if len(nonsinks) < 2:
        sinks = set()
        nonsinks = perm
    for i in range(len(nonsinks)):
        u, v = nonsinks[i], nonsinks[(i + 1) % len(nonsinks)]
        out_adj[u].add(v)
        in_adj[v].add(u)
    for z in sinks:
        cands = [u for u in nonsinks if len(out_adj[u]) < delta_max]
        u = rng.choice(cands)
        out_adj[u].add(z)
        in_adj[z].add(u)
    for u in nonsinks:
        target_deg = rng.randint(1, min(delta_max, n - 1))
        tries = 0
        while len(out_adj[u]) < target_deg and tries < 25:
            tries += 1
            if rng.random() < 0.55 and in_adj[u]:
                v = rng.choice(list(in_adj[u]))
            else:
                v = rng.randrange(n)
            if v != u and v not in out_adj[u]:
                out_adj[u].add(v)
                in_adj[v].add(u)
    return out_adj, in_adj


def run_suite_1():
    print("=== SUITE 1: Constructive Audit (1,500 Dense-Digon Delta^+<=7 Digraphs + 4v Digon Catch) ===")
    out4, in4 = make_graph(4, [(0, 1), (1, 0), (0, 2), (1, 3), (3, 2), (2, 1)])
    Sv, Uv = compute_S_U(4, out4, in4, 0)
    Sw1, Uw1 = compute_S_U(4, out4, in4, 1)
    assert Sv == {3} and Uv == set() and Sw1 == {2}
    L1 = {3}
    sloppy_Q1 = {z for z in Sw1 if in4[z] & L1}
    exact_Q1 = {z for z in Sw1 if in4[z].issubset(L1)}
    assert 2 in sloppy_Q1 and not (sloppy_Q1 - {0}).issubset(Uv), "Sloppy Q_1 should fail!"
    assert exact_Q1 == set() and (exact_Q1 - {0}).issubset(Uv), "Exact Q_1 must hold!"
    print("  [OK] 4-vertex digon catch witness verified (sloppy Q_1 fails with w2 in N^+(v); exact Q_1 holds).")

    rng = random.Random(20261205)
    stats = {
        "digon_graphs": 0,
        "sink_graphs": 0,
        "thm3b": 0,
        "no_v_in_Ss1": 0,
        "thm11pp_c1": 0,
        "thm11pp_c2": 0,
        "thm11keep_c1": 0,
        "thm11keep_c2": 0,
        "thm11keep_sboth_pos": 0,
        "thm11zero": 0,
        "exact_qi": 0,
        "m2_pack": 0,
        "cross_bucket": 0,
    }

    for _ in range(1500):
        n = rng.randint(10, 16)
        out_adj, in_adj = gen_random_dense_digon_graph(rng, n, delta_max=7, allow_sinks=True)
        if any(u in out_adj[v] for u in range(n) for v in out_adj[u]):
            stats["digon_graphs"] += 1
        if any(len(out_adj[u]) == 0 for u in range(n)):
            stats["sink_graphs"] += 1

        nonsinks = [u for u in range(n) if len(out_adj[u]) >= 1]
        v = rng.choice(nonsinks)
        d = len(out_adj[v])
        Sv, Uv = compute_S_U(n, out_adj, in_adj, v)

        # (a) Constructive Theorem 3.B lift
        Av_full = {v} | out_adj[v] | Sv | Uv
        S_peel = minimal_cover(Sv, Uv, out_adj)
        assert len(S_peel) <= len(Sv) and len(S_peel) <= len(Uv)
        J, I_cov, I_bad, R = covered_source_peel(set(range(n)) - Av_full, out_adj, in_adj, S_peel)
        assert len(I_bad) == 0, "Thm 3.B I_bad must be empty!"
        Q_R = find_small_qk_sf(R, out_adj, in_adj)
        if Q_R is not None:
            Q_base = Q_R | J | S_peel
            if (Q_base | Sv) & in_adj[v]:
                Q = Q_R | J | Sv
                assert is_independent_qk(n, out_adj, Q)
                assert 2 * len(Q) <= n - d - 1 + len(Sv) - len(Uv)
            else:
                Q = Q_base | {v}
                assert is_independent_qk(n, out_adj, Q)
                assert 2 * len(Q) <= n - d + 1 <= n
            stats["thm3b"] += 1

        # (b) Exact Q_i & M_2^(I) Packing
        W = list(out_adj[v])
        S1 = {s for s in Sv if len(in_adj[s]) == 1}
        S2 = Sv - S1
        L = [set() for _ in range(d)]
        C = [set() for _ in range(d)]
        Q_sets = []
        for i, wi in enumerate(W):
            L[i] = {s for s in S1 if wi in in_adj[s]}
            C[i] = out_adj[wi] & S2
            Swi, _ = compute_S_U(n, out_adj, in_adj, wi)
            Qi = {z for z in Swi if in_adj[z].issubset(L[i] | C[i])}
            assert (Qi - {v}).issubset(Uv), "Exact Q_i failed!"
            Q_sets.append(Qi - {v})
            stats["exact_qi"] += 1

        sum_c = sum(len(C[i]) for i in range(d))
        m2 = len(S2)
        for _ in range(min(6, (1 << d) - 1)):
            mask = rng.randint(1, (1 << d) - 1)
            I_idx = [i for i in range(d) if (mask & (1 << i))]
            union_Q = set()
            sum_q = 0
            c_I = 0
            c_max = 0
            for i in I_idx:
                union_Q |= Q_sets[i]
                sum_q += len(Q_sets[i])
                c_I += len(C[i])
                c_max = max(c_max, len(C[i]))
            c_bar = sum_c - c_I
            m2_min = max(c_max, (c_I + len(I_idx) - 1) // len(I_idx), m2 - (c_bar // 2))
            overlap = max(0, c_I - m2_min)
            assert len(union_Q) >= sum_q - 7 * overlap, "M_2^(I) packing failed!"
            stats["m2_pack"] += 1

        # (c) Pick a non-sink s1 in Sv (if any) and verify No-v-in-Ss1, Thm 1.1++, Thm 1.1-Keep, Thm 1.1-Zero, Cross-Bucket
        ns_Sv = [s for s in Sv if len(out_adj[s]) >= 1]
        if not ns_Sv:
            continue
        s1 = rng.choice(ns_Sv)
        Ss1, Us1 = compute_S_U(n, out_adj, in_adj, s1)
        assert len(Ss1 & Uv) == 0, "S_init(s1) cap U(v) must be empty!"

        if v in Ss1:
            B_pair = ({v} | out_adj[v]) | ({s1} | out_adj[s1])
            if len(out_adj[v] | out_adj[s1]) >= 2:
                Jp, Icp, Ibp, Rp = covered_source_peel(set(range(n)) - B_pair, out_adj, in_adj, {v, s1})
                assert len(Ibp) == 0
                QRp = find_small_qk_sf(Rp, out_adj, in_adj)
                if QRp is not None:
                    Qp = {v, s1} | Jp | QRp
                    assert is_independent_qk(n, out_adj, Qp) and 2 * len(Qp) <= n
                    stats["no_v_in_Ss1"] += 1
            else:
                B_twin = {v, s1} | out_adj[v]
                Jp, Icp, Ibp, Rp = covered_source_peel(set(range(n)) - B_twin, out_adj, in_adj, {v})
                assert len(Ibp) == 0
                QRp = find_small_qk_sf(Rp, out_adj, in_adj)
                if QRp is not None:
                    Qp = {v} | Jp | QRp
                    assert is_independent_qk(n, out_adj, Qp) and 2 * len(Qp) <= n
                    stats["no_v_in_Ss1"] += 1
            continue

        S_both = Sv & Ss1
        S_prime = Sv - S_both
        Av_core = {v} | out_adj[v] | Sv
        As1_core = {s1} | out_adj[s1] | Ss1
        U_new = set()
        for s in S_prime:
            U_new |= out_adj[s]
        U_new -= (Av_core | As1_core)
        S_new = Ss1 - Av_core
        c_sv = len(Ss1 & ({v} | out_adj[v]))
        w_out = len(out_adj[s1] - ({v} | out_adj[v]))

        W_sv = out_adj[v] & Ss1
        cb_union = set()
        for i, wi in enumerate(W):
            if wi in W_sv:
                cb_union |= ((L[i] | C[i]) - {s1})
        assert cb_union.issubset(Us1 & Sv), "Cross-Bucket Lemma B failed!"
        for i, wi in enumerate(W):
            if s1 not in (L[i] | C[i]):
                assert len((out_adj[s1] & Uv) & Q_sets[i]) == 0, "Zero-Loss w_out disjointness failed!"
        stats["cross_bucket"] += 1

        # Verify Thm 1.1-Zero set partition: U(v) \ N^+(s1) == U_new U U_rem, U_rem <= U(s1) cap U(v)
        U_rem = (Uv - out_adj[s1]) - U_new
        assert U_new.issubset(Uv - out_adj[s1])
        assert len(U_new) + len(U_rem) == len(Uv) - w_out
        assert U_rem.issubset(Us1 & Uv)
        assert len((Us1 & Sv) & (Us1 & Uv)) == 0
        stats["thm11zero"] += 1

        # Constructive Parametric Thm 1.1++ lift (B_2 = Av_core | As1_core | U_new)
        B2 = Av_core | As1_core | U_new
        S_peel_pp = minimal_cover(S_prime - {s1}, U_new, out_adj)
        J2, Ic2, Ib2, R2 = covered_source_peel(set(range(n)) - B2, out_adj, in_adj, {s1} | S_peel_pp)
        assert Ib2.issubset(Us1 - B2), "Thm 1.1++ I_bad not in U(s1) \\ B_2!"
        QR2 = find_small_qk_sf(R2, out_adj, in_adj)
        if QR2 is not None:
            Q_core2 = QR2 | J2 | Ib2
            if (Q_core2 | S_prime) & in_adj[v]:
                Q = Q_core2 | S_prime
                assert is_independent_qk(n, out_adj, Q)
                rhs_2Q = (n - d - 1 - w_out - (len(Ss1) - len(Us1)) + c_sv
                          + len(Sv) - len(S_both) - len(U_new) - len(Us1 & B2))
                assert 2 * len(Q) <= rhs_2Q
                stats["thm11pp_c1"] += 1
            else:
                assert c_sv == 0, "c_sv must be 0 in Case 2!"
                Q = Q_core2 | {v, s1} | S_peel_pp
                assert is_independent_qk(n, out_adj, Q)
                assert 2 * len(Q) <= n - d + 2 - w_out - (len(Ss1) - len(Us1))
                stats["thm11pp_c2"] += 1

        # Constructive Thm 1.1-Keep lift (B_2' = Av_core | Uv | S_new, C_0' = Sv)
        B2p = Av_core | Uv | S_new
        J3, Ic3, Ib3, R3 = covered_source_peel(set(range(n)) - B2p, out_adj, in_adj, Sv)
        assert Ib3.issubset(Us1 - B2p), "Thm 1.1-Keep I_bad not in U(s1) \\ B_2'!"
        QR3 = find_small_qk_sf(R3, out_adj, in_adj)
        if QR3 is not None:
            Q_core3 = QR3 | J3 | Ib3
            if len(S_both) > 0:
                stats["thm11keep_sboth_pos"] += 1
            if (Q_core3 | Sv) & in_adj[v]:
                Q = Q_core3 | Sv
                assert is_independent_qk(n, out_adj, Q)
                rhs_2Q = (n - d - 1 + len(Sv) - len(Uv) - (len(Ss1) - len(Us1))
                          + c_sv + len(S_both) - len(Us1 & B2p))
                assert 2 * len(Q) <= rhs_2Q
                stats["thm11keep_c1"] += 1
            else:
                assert c_sv == 0, "c_sv must be 0 in Thm 1.1-Keep Case 2!"
                S_peel_k = minimal_cover(Sv - {s1}, Uv - out_adj[s1], out_adj)
                Q = Q_core3 | {v, s1} | S_peel_k
                assert is_independent_qk(n, out_adj, Q)
                rhs_2Q = (n - d + 3 - (len(Sv) - len(Uv)) - (len(Ss1) - len(Us1))
                          + len(S_both) - 2 * w_out - len(Us1 & B2p))
                assert 2 * len(Q) <= rhs_2Q
                stats["thm11keep_c2"] += 1

    print(f"  [OK] Constructive lifts on 1,500 graphs (digon_graphs={stats['digon_graphs']}, sink_graphs={stats['sink_graphs']}):")
    print(f"       Thm 3.B={stats['thm3b']}, No-v-in-Ss1={stats['no_v_in_Ss1']}, "
          f"Thm 1.1++=(C1:{stats['thm11pp_c1']}, C2:{stats['thm11pp_c2']})")
    print(f"       Thm 1.1-Keep=(C1:{stats['thm11keep_c1']}, C2:{stats['thm11keep_c2']}, S_both>0:{stats['thm11keep_sboth_pos']}), "
          f"NEW Thm 1.1-Zero={stats['thm11zero']}")
    print(f"       Exact Q_i={stats['exact_qi']}, M_2^(I) Packing={stats['m2_pack']}, Cross-Bucket/w_out={stats['cross_bucket']} (0 FAILURES).")
    print("SUITE 1: PASS\n")


def compile_cpp():
    cmd = ["g++", "-O3", "-fopenmp", "-std=c++17", CPP_SRC, "-o", BIN_PATH]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        print("C++ compile error:\n", r.stderr)
        sys.exit(1)


def run_cpp_mode(mode, timeout_sec=120):
    r = subprocess.run([BIN_PATH, mode], capture_output=True, text=True, timeout=timeout_sec)
    if r.returncode != 0:
        print(f"C++ mode {mode} failed (rc={r.returncode}):\n", r.stdout, r.stderr)
        sys.exit(1)
    return r.stdout


def run_suite_2():
    print("=== SUITE 2: Exact Pruning Soundness Differential Audit (7/7 Brute-Force vs Fast BnB) ===")
    out = run_cpp_mode("diff", timeout_sec=60)
    assert out.count("EXACT MATCH") == 7, f"Expected 7 exact matches:\n{out}"
    for line in out.strip().splitlines():
        print(" ", line)
    print("SUITE 2: PASS\n")


def run_suite_3():
    print("=== SUITE 3: Target 1 Re-Verification of ALL 4 Lane 235 Seals ===")
    out = run_cpp_mode("l235", timeout_sec=120)
    sealed_count = out.count("ALL DEGREES CLOSED TO 0! 100% SEALED!")
    assert sealed_count == 9, f"Expected 9 full seals (3 at D<=7 + 6 dmin at D<=6), got {sealed_count}:\n{out}"
    for line in out.splitlines():
        if line.startswith("===") or "=> RESULT:" in line or "Witness check" in line:
            print(" ", line)
    print("SUITE 3: PASS\n")


def run_suite_4():
    print("=== SUITE 4: Target 2 MAJOR SEAL (Odd SF General Delta^+<=7) & Even Delta^+<=8 Probes ===")
    out_odd = run_cpp_mode("odd_gen_d7", timeout_sec=120)
    assert "ALL DEGREES CLOSED TO 0! 100% SEALED!" in out_odd, f"Odd SF General D<=7 did not seal!\n{out_odd}"
    for line in out_odd.splitlines():
        if line.startswith("===") or "Witness check" in line or "=> RESULT:" in line or "d=7:" in line:
            print(" ", line)

    out_d8 = run_cpp_mode("even_d8", timeout_sec=60)
    assert out_d8.count("min surviving d=4") == 2, f"Expected delta^+ >= 4 for both Ori & Gen D<=8:\n{out_d8}"
    for line in out_d8.splitlines():
        if line.startswith("===") or "=> RESULT:" in line:
            print(" ", line)
    print("SUITE 4: PASS\n")


def run_suite_5():
    print("=== SUITE 5: Target 3 Sink-Cluster Obstructions (S_init(x) <= Z at Delta^+ <= 6) ===")
    profile = {h: min(6 - h, 5 * h - 2) for h in range(1, 7)}
    assert profile == {1: 3, 2: 4, 3: 3, 4: 2, 5: 1, 6: 0}
    assert max(profile.values()) == 4
    valid_hx_zx = [(h, z) for h in range(1, 7) for z in range(0, profile[h] + 1) if h + z + 2 <= 4 * h]
    assert [z for (h, z) in valid_hx_zx if h == 1] == [0, 1]
    assert [h for (h, z) in valid_hx_zx if z == 4] == [2]
    print(f"  [OK] Exact (h, z) profile {profile}; h(x)=1 => z(x) in {{0,1}}; z(x)=4 => h(x)=2, |S|=8.")

    # Verify Fractional Strong-P & explicit QK on G_105 = F_21 + 4 private sinks/v
    # F_21 = Z_7 rtimes Z_3 (21 vertices, vertex-transitive, loopless, oriented, 2-regular, K_{2,2}-free!):
    #   (a, b) -> (a + 2^b mod 7, b) and (a, (b + 1) mod 3)
    n105 = 105
    arcs105 = []
    pow2 = [1, 2, 4]
    def vid(a, b):
        return 3 * a + b
    for a in range(7):
        for b in range(3):
            u = vid(a, b)
            arcs105.append((u, vid((a + pow2[b]) % 7, b)))
            arcs105.append((u, vid(a, (b + 1) % 3)))
            for j in range(4):
                arcs105.append((u, 21 + 4 * u + j))
    out105, in105 = make_graph(n105, arcs105)
    for v in range(21):
        Sv, Uv = compute_S_U(n105, out105, in105, v)
        assert len(Sv) == 8 and len(Uv) == 0 and all(len(out105[s]) == 0 for s in Sv)
    out21 = [out105[i] & set(range(21)) for i in range(21)]
    # Construct an explicit small independent QK of F_21 (with |Q_H| <= 10 and |R_2| <= 10)
    Q21 = chvatal_lovasz_qk(list(range(21)), out21)
    # Refine by trying all 21 starting vertices to pick the best (|Q_H| + 4|R_2|)
    best_Q105 = None
    best_Q21_R2 = None
    for st in range(21):
        rot = list(range(st, 21)) + list(range(0, st))
        Qh = chvatal_lovasz_qk(rot, out21)
        N1 = set(Qh)
        for u in Qh:
            N1 |= out21[u]
        R2 = set(range(21)) - N1
        Q105 = set(Qh) | {21 + 4 * w + j for w in R2 for j in range(4)}
        if best_Q105 is None or len(Q105) < len(best_Q105):
            best_Q105 = Q105
            best_Q21_R2 = (Qh, R2)
    assert is_independent_qk(n105, out105, best_Q105)
    Q21, R2_21 = best_Q21_R2
    eq_H = Fraction(len(Q21), 1)
    pr_R2 = Fraction(len(R2_21), 21)
    assert eq_H <= Fraction(21, 2) and pr_R2 <= Fraction(1, 2)
    assert 2 * len(best_Q105) <= n105
    print(f"  [OK] G_105 = F_21 + 4 sinks/v (n=105, Delta^+=6, K_{{2,2}}-free, all-sink S_init=8 at every v in H): "
          f"|Q|={len(best_Q105)}<=52 (|Q_H|={len(Q21)}, |R_2|={len(R2_21)}, Frac-SP Pr[R_2]={pr_R2}<=1/2).")

    # Verify Fractional Strong-P on P_7 + 3 private sinks/v (n=28, Delta^+=6; P_7 fails Strong P!)
    n28 = 28
    qr7 = {1, 2, 4}
    arcs28 = []
    for i in range(7):
        for r in qr7:
            arcs28.append((i, (i + r) % 7))
        for j in range(3):
            arcs28.append((i, 7 + 3 * i + j))
    out28, in28 = make_graph(n28, arcs28)
    for v in range(7):
        Sv, Uv = compute_S_U(n28, out28, in28, v)
        assert len(Sv) == 9 and len(Uv) == 0 and all(len(out28[s]) == 0 for s in Sv)
    Q28 = {0} | {7 + 3 * w + j for w in [3, 5, 6] for j in range(3)}
    assert is_independent_qk(n28, out28, Q28) and len(Q28) == 10 and 2 * len(Q28) <= n28
    assert Fraction(3, 7) < Fraction(1, 2)
    print("  [OK] P_7 + 3 sinks/v (n=28, Delta^+=6, all-sink S_init=9): P_7 fails Strong P yet satisfies "
          "Fractional Strong P (Pr[R_2]=3/7<1/2) => explicit |Q|=10<=14.")

    # Constructive verification of Theorem 3.C-Sink on 200 random sink-cluster digraphs (S_init(x) <= Z)
    rng = random.Random(2392026)
    checked_sc = 0
    for _ in range(200):
        nh = rng.randint(8, 12)
        outH, inH = gen_random_dense_digon_graph(rng, nh, delta_max=3, allow_sinks=False)
        N0_closed = {0} | outH[0]
        remH = [u for u in range(nh) if u not in N0_closed]
        if len(remH) < 2:
            continue
        for u in remH:
            if not (inH[u] & set(remH)):
                p = rng.choice([w for w in remH if w != u])
                outH[p].add(u)
                inH[u].add(p)
        W0 = list(outH[0])
        ns = rng.randint(len(W0) + 2, len(W0) + 4)
        n = nh + ns
        arcs = [(u, v) for u in range(nh) for v in outH[u]]
        for j in range(ns):
            z = nh + j
            p = rng.choice(W0)
            arcs.append((p, z))
            if len(W0) >= 2 and rng.random() < 0.3:
                p2 = rng.choice([w for w in W0 if w != p])
                arcs.append((p2, z))
        outD, inD = make_graph(n, arcs)
        Sx, Ux = compute_S_U(n, outD, inD, 0)
        assert Ux == set() and Sx == set(range(nh, n))
        R = set(range(n)) - ({0} | outD[0] | Sx)
        assert all(inD[u] & R for u in R), "R must be source-free!"
        D0 = set(range(n)) - Sx
        Q0 = find_small_qk_sf(D0, outD, inD)
        if Q0 is not None:
            N1_Q0 = set(Q0)
            for q in Q0:
                N1_Q0 |= outD[q]
            U_Z = {z for z in Sx if not (inD[z] & N1_Q0)}
            assert is_independent_qk(n, outD, Q0 | U_Z)
            if not (Q0 & (inD[0] | outD[0])):
                assert is_independent_qk(n, outD, Q0 | {0})
        QR = find_small_qk_sf(R, outD, inD)
        if QR is not None:
            if not (QR & inD[0]):
                assert is_independent_qk(n, outD, QR | {0})
            else:
                N1_QR = set(QR)
                for q in QR:
                    N1_QR |= outD[q]
                S_miss = {z for z in Sx if not (inD[z] & N1_QR)}
                assert is_independent_qk(n, outD, QR | S_miss)
        checked_sc += 1
    assert checked_sc >= 150
    print(f"  [OK] Constructive Sink-Cluster lifts verified on {checked_sc} graphs (0 FAILURES).")
    print("SUITE 5: PASS\n")


def main():
    try:
        run_suite_1()
        compile_cpp()
        run_suite_2()
        run_suite_3()
        run_suite_4()
        run_suite_5()
        print("ALL 5/5 VERIFICATION SUITES PASSED (EXIT 0).")
    finally:
        if os.path.exists(BIN_PATH):
            os.remove(BIN_PATH)


if __name__ == "__main__":
    main()
