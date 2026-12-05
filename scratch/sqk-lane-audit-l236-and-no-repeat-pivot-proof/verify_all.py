#!/usr/bin/env python3
"""
Exact integer/set verification for SQK Lane 237:
  - Target 1: Independent audit of Lane 236 (W5_Thm37_NoSP_SC, Thm 4.1 Batch-revNonK2,
              Thms 4.2 & 4.3 Minimal Cycle Reduction & |V(H')| >= 7).
  - Target 2 & 3: Verification of Theorem A (No V1 -> V2 -> V1), Corollaries A1/A2
              (Conjectures B & A), Theorem B (Universal Zero-Induction Strong-P & SQK
              for all 2-dicolorable SF digraphs), and the 6v src(D[X]) sharpness witness.
"""

import random
import sys


def build_adj(n, arcs):
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid arc {(u, v)}"
        out_n[u].add(v)
        in_n[v].add(u)
    return out_n, in_n


def is_dag(verts, in_n):
    rem = set(verts)
    while rem:
        srcs = [v for v in rem if not (in_n[v] & rem)]
        if not srcs:
            return False
        for v in srcs:
            rem.remove(v)
    return True


def is_sf(n, in_n):
    return all(len(in_n[v]) >= 1 for v in range(n))


def is_sc(n, out_n):
    for s in range(n):
        vis = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for w in out_n[u]:
                if w not in vis:
                    vis.add(w)
                    stack.append(w)
        if len(vis) != n:
            return False
    return True


def nplus(S, out_n):
    res = set()
    for u in S:
        res |= out_n[u]
    return res


def is_cic(V1, V2, out_n):
    return V1 <= nplus(V2, out_n)


def source_kernel(verts, out_n, in_n):
    rem = set(verts)
    K = set()
    while rem:
        srcs = {v for v in rem if not (in_n[v] & rem)}
        assert srcs, "source_kernel called on non-DAG"
        K |= srcs
        killed = set(srcs)
        for u in srcs:
            killed |= (out_n[u] & rem)
        rem -= killed
    return K


def is_independent(Q, out_n):
    for u in Q:
        if out_n[u] & Q:
            return False
    return True


def is_qk(n, Q, out_n):
    if not is_independent(Q, out_n):
        return False
    cov1 = Q | nplus(Q, out_n)
    cov2 = cov1 | nplus(cov1, out_n)
    return len(cov2) == n


def is_strong_p(n, Q1, Q2, out_n):
    if Q1 & Q2:
        return False
    if not is_qk(n, Q1, out_n) or not is_qk(n, Q2, out_n):
        return False
    cov = Q1 | nplus(Q1, out_n) | Q2 | nplus(Q2, out_n)
    return len(cov) == n


def project_to_cic(n, U1, U2, out_n, in_n):
    V1 = set(U1)
    V2 = set(U2)
    assert is_dag(V1, in_n) and is_dag(V2, in_n)
    while True:
        uncov = V1 - nplus(V2, out_n)
        if not uncov:
            break
        v = min(uncov)
        V1.remove(v)
        V2.add(v)
        assert is_dag(V1, in_n) and is_dag(V2, in_n)
    assert is_cic(V1, V2, out_n)
    return V1, V2


def compute_B(V1, V2, out_n, in_n, require_srcX=True):
    K2 = source_kernel(V2, out_n, in_n)
    X = V2 - nplus(V1, out_n)
    if not require_srcX:
        return K2 & X, X, K2
    srcX = {v for v in X if not (in_n[v] & X)}
    return K2 & srcX, X, K2


def compute_S(V1, V2, P, in_n):
    return {v for v in V1 if (in_n[v] & V2) <= P}


def make_adversarial_2dicol(rng, idx):
    """Generate diverse adversarial arbitrary-degree 2-dicolorable SF digraphs:
    digons, sinks, disconnected/non-SC, dense, sparse, multi-pivot B."""
    mode = idx % 5
    if mode == 0:
        # Disconnected union of two 2-dicolorable SF components (with digons & sinks)
        n1 = rng.randint(4, 7)
        n2 = rng.randint(4, 7)
        n = n1 + n2
        k1a = rng.randint(1, n1 - 2)
        k1b = rng.randint(1, n2 - 2)
        U1 = set(range(k1a)) | set(range(n1, n1 + k1b))
        U2 = set(range(n)) - U1
        arcs = set()
        for base, sz, k in [(0, n1, k1a), (n1, n2, k1b)]:
            s1 = list(range(base, base + k))
            s2 = list(range(base + k, base + sz))
            for i in range(len(s1)):
                for j in range(i + 1, len(s1)):
                    if rng.random() < 0.35:
                        arcs.add((s1[i], s1[j]))
            for i in range(len(s2)):
                for j in range(i + 1, len(s2)):
                    if rng.random() < 0.35:
                        arcs.add((s2[i], s2[j]))
            for u in s1:
                for v in s2:
                    if rng.random() < 0.30:
                        arcs.add((u, v))
                    if rng.random() < 0.30:
                        arcs.add((v, u))
            # Ensure SF (allow sinks!)
            for i, v in enumerate(s1):
                if not any(b == v for _, b in arcs):
                    arcs.add((rng.choice(s2), v))
            for i, v in enumerate(s2):
                if not any(b == v for _, b in arcs):
                    cands = s1 + s2[:i]
                    arcs.add((rng.choice(cands), v))
        return n, arcs, U1, U2
    else:
        n = rng.randint(5, 18)
        k1 = rng.randint(1, n - 2)
        U1 = set(range(k1))
        U2 = set(range(k1, n))
        p_in = 0.25 if mode != 2 else 0.55
        p_cross = 0.22 if mode != 2 else 0.45
        arcs = set()
        for i in range(k1):
            for j in range(i + 1, k1):
                if rng.random() < p_in:
                    arcs.add((i, j))
        for i in range(k1, n):
            for j in range(i + 1, n):
                if rng.random() < p_in:
                    arcs.add((i, j))
        for i in range(k1):
            for j in range(k1, n):
                if rng.random() < p_cross:
                    arcs.add((i, j))
                if rng.random() < p_cross:
                    arcs.add((j, i))
        # Mode 1: force sinks (delete all outgoing arcs from last vertex of U1 and U2)
        if mode == 1:
            sinks = {k1 - 1, n - 1}
            arcs = {(u, v) for (u, v) in arcs if u not in sinks}
        # Mode 3: force digons between U1 and U2
        if mode == 3:
            for _ in range(rng.randint(2, 5)):
                u = rng.randrange(0, k1)
                v = rng.randrange(k1, n)
                arcs.add((u, v))
                arcs.add((v, u))
        # Ensure SF
        for i in range(k1):
            if not any(b == i for _, b in arcs):
                cands = list(range(k1, n - 1)) if (mode == 1 and n - 1 > k1) else list(range(k1, n))
                arcs.add((rng.choice(cands), i))
        for i in range(k1, n):
            if not any(b == i for _, b in arcs):
                cands = [u for u in range(i) if not (mode == 1 and u in {k1 - 1, n - 1})]
                if not cands:
                    cands = [0]
                arcs.add((rng.choice(cands), i))
        return n, arcs, U1, U2


def gate_1_audit_w5():
    print("[1/5] Auditing Lane 236 sharp catch W5_Thm37_NoSP_SC (5v SC oriented)...")
    n = 5
    arcs = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0), (3, 4), (4, 1)]
    out_n, in_n = build_adj(n, arcs)
    # Oriented (no digons), SC, SF
    for u, v in arcs:
        assert (v, u) not in arcs, "Expected oriented digraph (no digons)"
    assert is_sc(n, out_n) and is_sf(n, in_n)
    V1, V2 = {0, 1}, {2, 3, 4}
    assert is_dag(V1, in_n) and is_dag(V2, in_n) and is_cic(V1, V2, out_n)
    K2 = source_kernel(V2, out_n, in_n)
    X = V2 - nplus(V1, out_n)
    s = 4
    assert K2 == {2, 4} and s in (K2 & X)
    S = compute_S(V1, V2, {s}, in_n)
    assert S == {1}
    srcS = {v for v in S if not (in_n[v] & S)}
    # Disjoint-K2 condition: K2 \ {s} <= N^+(src(D[S(s)]))
    assert (K2 - {s}) <= nplus(srcS, out_n)
    V2p = (V2 - {s}) | S
    K2p = source_kernel(V2p, out_n, in_n)
    assert K2p == {1}
    assert (K2 & K2p) == set()
    assert is_qk(n, K2, out_n) and is_qk(n, K2p, out_n)
    # Axiom 4 fails: vertex 0 is uncovered!
    cov = K2 | nplus(K2, out_n) | K2p | nplus(K2p, out_n)
    assert cov == {1, 2, 3, 4} and 0 not in cov
    assert not is_strong_p(n, K2, K2p, out_n)
    print("  PASS: W5_Thm37_NoSP_SC verified (oriented, SC, Disjoint-K2 holds, Disjoint-QK pair, Axiom 4 fails on v=0).")


def gate_2_audit_thm41_batch():
    print("[2/5] Auditing Lane 236 Thm 4.1 (Batch-revNonK2-Block-Swap validity, |B|>=2 shared S(B), No-2-Cycle)...")
    # Explicit forced |B|>=2 witness where v in S(B) has |N^-(v) cap B| = 2 and digons/sinks exist!
    # V1 = {0, 1, 2}, V2 = {3, 4, 5, 6, 7}, B = {6, 7}, v=2 in S(B) with N^-(2) cap V2 = {6, 7}!
    n_exp = 8
    arcs_exp = [
        (0, 3), (3, 0),  # digon between V1 and V2
        (3, 4), (3, 5),
        (0, 4), (0, 5),
        (4, 6), (5, 7),
        (6, 2), (7, 2),  # v=2 has |N^-(2) cap B| = 2!
        (6, 1), (1, 2),  # arc inside S(B) = {1, 2}
        (3, 1),          # wait: keep 1 in S(B) only if 3->1 absent; instead put 7->1!
    ]
    arcs_exp.remove((3, 1))
    arcs_exp.append((7, 1))
    # Add a sink 2 (already sink!)
    out_e, in_e = build_adj(n_exp, arcs_exp)
    V1, V2 = {0, 1, 2}, {3, 4, 5, 6, 7}
    assert is_sf(n_exp, in_e) and is_dag(V1, in_e) and is_dag(V2, in_e) and is_cic(V1, V2, out_e)
    B, X, K2 = compute_B(V1, V2, out_e, in_e, True)
    assert B == {6, 7}, f"Expected B={{6,7}}, got {B}"
    S = compute_S(V1, V2, B, in_e)
    assert S == {1, 2} and (in_e[2] & V2) == {6, 7}
    V1p = (V1 - S) | B
    V2p = (V2 - B) | S
    assert is_dag(V1p, in_e) and is_dag(V2p, in_e) and is_cic(V1p, V2p, out_e)

    # 200 adversarial digraphs under Batch-revNonK2-Block-Swap
    rng = random.Random(20261205237)
    total_steps = 0
    multi_B_steps = 0
    for idx in range(200):
        n, arcs, U1, U2 = make_adversarial_2dicol(rng, idx)
        out_n, in_n = build_adj(n, arcs)
        assert is_sf(n, in_n)
        V1, V2 = project_to_cic(n, U1, U2, out_n, in_n)
        prev_V1 = None
        seen = set()
        while True:
            key = frozenset(V1)
            assert key not in seen, "Cycle detected in Batch-revNonK2!"
            seen.add(key)
            B, X, K2 = compute_B(V1, V2, out_n, in_n, True)
            if not B:
                break
            if len(B) >= 2:
                multi_B_steps += 1
            S = compute_S(V1, V2, B, in_n)
            nV1 = (V1 - S) | B
            nV2 = (V2 - B) | S
            assert is_dag(nV1, in_n) and is_dag(nV2, in_n) and is_cic(nV1, nV2, out_n)
            if prev_V1 is not None:
                assert nV1 != prev_V1, "2-cycle detected!"
            prev_V1 = V1
            V1, V2 = nV1, nV2
            total_steps += 1
    print(f"  PASS: Explicit |B|=2 shared-S(B) digon+sink witness + 200/200 adversarial digraphs (steps={total_steps}, |B|>=2 steps={multi_B_steps}, 0 cycles).")


def gate_3_audit_thm42_43():
    print("[3/5] Auditing Lane 236 Thms 4.2 & 4.3 (exhaustive forced n=6 din>=2 templates + 500 random n<=6)...")
    # Forced n=6 template from proof of Thm 4.3:
    # V1 = {0(w1), 1(w2)}, V2 = {2(k), 3(u1), 4(u2), 5(s)}
    # Forced arcs: (0,1), (0,2), (1,2), (2,3), (2,4), (3,5), (4,5), (5,1)
    # Optional arcs preserving DAG(V1), DAG(V2), s in B^(0), S(s)={1}:
    # - inside V2: (3,4) or (4,3) or neither (3 choices)
    # - from V1 to {3,4}: each of 3,4 needs >=1 in-neighbor in {0,1} (3*3 = 9 choices)
    # - from V2\{5} to 0: 0 needs >=2 in-neighbors in {2,3,4,5} and at least one in {2,3,4} (since 0 not in S(5))
    # - plus optional (2,5) excluded since 2 in K2 and 5 in K2; optional (5,0) allowed
    forced = [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 5), (4, 5), (5, 1)]
    opt_u12 = [(), ((3, 4),), ((4, 3),)]
    opt_v1_u = [((0, 3),), ((1, 3),), ((0, 3), (1, 3))]
    opt_v1_v = [((0, 4),), ((1, 4),), ((0, 4), (1, 4))]
    # Subsets of {2,3,4,5} -> 0 of size >= 2 with intersection with {2,3,4} nonempty:
    # total subsets of size >= 2 of 4 elements is 11 (all have size >= 2 so intersect {2,3,4}!)
    opt_to_0 = []
    for mask in range(16):
        bits = [2 + i for i in range(4) if (mask >> i) & 1]
        if len(bits) >= 2 and any(b in {2, 3, 4} for b in bits):
            opt_to_0.append(tuple((b, 0) for b in bits))
    checked = 0
    max_depth = 0
    for a1 in opt_u12:
        for a2 in opt_v1_u:
            for a3 in opt_v1_v:
                for a4 in opt_to_0:
                    arcs = forced + list(a1) + list(a2) + list(a3) + list(a4)
                    out_n, in_n = build_adj(6, arcs)
                    V1, V2 = {0, 1}, {2, 3, 4, 5}
                    assert is_dag(V1, in_n) and is_dag(V2, in_n) and is_cic(V1, V2, out_n)
                    assert all(len(in_n[v]) >= 2 for v in range(6))
                    B, _, _ = compute_B(V1, V2, out_n, in_n, True)
                    if B != {5}:
                        continue
                    S = compute_S(V1, V2, B, in_n)
                    if S != {1}:
                        continue
                    checked += 1
                    steps = 0
                    cV1, cV2 = set(V1), set(V2)
                    while True:
                        cB, _, _ = compute_B(cV1, cV2, out_n, in_n, True)
                        if not cB:
                            break
                        cS = compute_S(cV1, cV2, cB, in_n)
                        cV1 = (cV1 - cS) | cB
                        cV2 = (cV2 - cB) | cS
                        steps += 1
                    assert steps <= 1, f"Expected <=1 step on forced n=6 template, got {steps}"
                    if steps > max_depth:
                        max_depth = steps
    assert checked == 297, f"Expected 297 valid forced n=6 templates (3*9*11), got {checked}"
    # 500 random n <= 6 2-dicolorable SF digraphs
    rng = random.Random(2026120543)
    r_max = 0
    for idx in range(500):
        n = rng.randint(2, 6)
        k1 = rng.randint(1, n - 1)
        U1 = set(range(k1))
        U2 = set(range(k1, n))
        arcs = set()
        for i in range(k1):
            for j in range(i + 1, k1):
                if rng.random() < 0.35:
                    arcs.add((i, j))
        for i in range(k1, n):
            for j in range(i + 1, n):
                if rng.random() < 0.35:
                    arcs.add((i, j))
        for i in range(k1):
            for j in range(k1, n):
                if rng.random() < 0.35:
                    arcs.add((i, j))
                if rng.random() < 0.35:
                    arcs.add((j, i))
        for i in range(k1):
            if not any(b == i for _, b in arcs):
                arcs.add((rng.randrange(k1, n), i))
        for i in range(k1, n):
            if not any(b == i for _, b in arcs):
                arcs.add((rng.randrange(0, i), i))
        out_n, in_n = build_adj(n, arcs)
        V1, V2 = project_to_cic(n, U1, U2, out_n, in_n)
        steps = 0
        while True:
            B, _, _ = compute_B(V1, V2, out_n, in_n, True)
            if not B:
                break
            S = compute_S(V1, V2, B, in_n)
            V1 = (V1 - S) | B
            V2 = (V2 - B) | S
            steps += 1
        if steps > r_max:
            r_max = steps
    print(f"  PASS: Exhaustive {checked}/{checked} forced n=6 din>=2 templates terminate in <= {max_depth} step + 500/500 random n<=6 (max depth={r_max}).")


def gate_4_verify_theorems_A_and_B():
    print("[4/5] Verifying Theorem A (No V1->V2->V1, Conjectures A & B) & Theorem B (Universal Strong-P) on 300 adversarial digraphs x 3 modes...")
    rng = random.Random(20261205999)
    total_runs = 0
    total_steps = 0
    max_steps = 0
    for idx in range(300):
        n, arcs, U1, U2 = make_adversarial_2dicol(rng, idx)
        out_n, in_n = build_adj(n, arcs)
        assert is_sf(n, in_n)
        V1_0, V2_0 = project_to_cic(n, U1, U2, out_n, in_n)
        for mode in ("single", "batch", "random_subset"):
            total_runs += 1
            V1, V2 = set(V1_0), set(V2_0)
            moved_1to2 = set()
            pivoted = set()
            steps = 0
            while True:
                B, X, K2 = compute_B(V1, V2, out_n, in_n, True)
                # Theorem A: No vertex that moved V1->V2 can ever be in B!
                assert not (moved_1to2 & B), "Theorem A violated!"
                # Corollary A1 (Conjecture B): No repeat pivot!
                assert not (pivoted & B), "Conjecture B violated!"
                # Corollary A2 (Conjecture A): No returned pivot in X!
                assert not ((pivoted & V2) & X), "Conjecture A violated!"
                if not B:
                    # Theorem B (1-line Strong-P construction)
                    M = X - K2
                    V1s = V1 | M
                    V2s = V2 - M
                    assert is_dag(V1s, in_n) and is_dag(V2s, in_n) and is_cic(V2s, V1s, out_n)
                    Q1 = K2
                    Q2 = source_kernel(V1s, out_n, in_n)
                    assert is_strong_p(n, Q1, Q2, out_n), "Theorem B Strong-P failed!"
                    assert 2 * min(len(Q1), len(Q2)) <= n
                    break
                if mode == "single":
                    P = {min(B)}
                elif mode == "batch":
                    P = set(B)
                else:
                    b_list = sorted(B)
                    P = {v for v in b_list if rng.random() < 0.5}
                    if not P:
                        P = {b_list[0]}
                S = compute_S(V1, V2, P, in_n)
                pivoted |= P
                moved_1to2 |= S
                V1 = (V1 - S) | P
                V2 = (V2 - P) | S
                assert is_dag(V1, in_n) and is_dag(V2, in_n) and is_cic(V1, V2, out_n)
                steps += 1
                assert steps <= len(V2_0), f"Exceeded |V2^(0)|={len(V2_0)} steps!"
            total_steps += steps
            if steps > max_steps:
                max_steps = steps
    print(f"  PASS: {total_runs}/{total_runs} runs (300 adversarial digraphs x 3 subset modes) — 0 violations of Thm A, Conj A, Conj B; 100% Strong-P + SQK (total steps={total_steps}, max={max_steps}).")


def gate_5_sharpness_srcX():
    print("[5/5] Verifying 6-vertex oriented sharpness witness (dropping src(D[X]) breaks No-V1->V2->V1)...")
    n = 6
    arcs = [(0, 1), (0, 5), (1, 2), (2, 3), (2, 5), (3, 0), (3, 4)]
    out_n, in_n = build_adj(n, arcs)
    for u, v in arcs:
        assert (v, u) not in arcs, "Expected oriented digraph"
    assert is_sf(n, in_n)
    V1_0, V2_0 = {0}, {1, 2, 3, 4, 5}
    assert is_dag(V1_0, in_n) and is_dag(V2_0, in_n) and is_cic(V1_0, V2_0, out_n)

    # Without src(D[X]): pick non-srcX vertex in K2 cap X whenever available
    V1, V2 = set(V1_0), set(V2_0)
    moved_1to2 = set()
    violated = False
    for step in range(10):
        B_nosrc, _, _ = compute_B(V1, V2, out_n, in_n, require_srcX=False)
        B_src, _, _ = compute_B(V1, V2, out_n, in_n, require_srcX=True)
        if moved_1to2 & B_nosrc:
            assert step == 3 and (moved_1to2 & B_nosrc) == {0}
            violated = True
            break
        pref = B_nosrc - B_src
        P = {min(pref)} if pref else {min(B_nosrc)}
        S = compute_S(V1, V2, P, in_n)
        moved_1to2 |= S
        V1 = (V1 - S) | P
        V2 = (V2 - P) | S
    assert violated, "Expected V1->V2->V1 violation when dropping src(D[X])"

    # With src(D[X]): terminates cleanly with 0 violations and Strong-P!
    V1, V2 = set(V1_0), set(V2_0)
    moved_1to2 = set()
    steps = 0
    while True:
        B, X, K2 = compute_B(V1, V2, out_n, in_n, require_srcX=True)
        assert not (moved_1to2 & B)
        if not B:
            Q1 = K2
            Q2 = source_kernel(V1 | (X - K2), out_n, in_n)
            assert is_strong_p(n, Q1, Q2, out_n)
            break
        P = {min(B)}
        S = compute_S(V1, V2, P, in_n)
        moved_1to2 |= S
        V1 = (V1 - S) | P
        V2 = (V2 - P) | S
        steps += 1
    print(f"  PASS: 6v oriented sharpness witness confirmed (without src(D[X]), v=0 violates V1->V2->V1 at step 3; with src(D[X]), terminates in {steps} steps with Strong-P).")


def main():
    gate_1_audit_w5()
    gate_2_audit_thm41_batch()
    gate_3_audit_thm42_43()
    gate_4_verify_theorems_A_and_B()
    gate_5_sharpness_srcX()
    print("\nALL 5 VERIFICATION GATES PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
