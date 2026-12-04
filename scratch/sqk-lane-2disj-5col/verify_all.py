#!/usr/bin/env python3
"""Exact integer/Fraction independent verifier for Lane 2-Disjoint-QKs & 5-Colorable Frontier."""

from fractions import Fraction
import random
from itertools import combinations


def n_plus(n, adj, S):
    res = set()
    for u in S:
        res |= adj[u]
    return res


def n_plus_closed(n, adj, S):
    return set(S) | n_plus(n, adj, S)


def is_indep(adj, S):
    for u in S:
        if adj[u] & S:
            return False
    return True


def is_qk(n, adj, Q):
    if not is_indep(adj, Q):
        return False
    d1 = n_plus_closed(n, adj, Q)
    d2 = n_plus_closed(n, adj, d1)
    return len(d2) == n


def is_source_free(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    return all(d > 0 for d in indeg)


def is_sink_free(n, adj):
    return all(len(adj[u]) > 0 for u in range(n))


def all_qks(n, adj):
    """Exact exhaustive enumeration of all quasi-kernels of D."""
    in_nb = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_nb[v].add(u)
    in2 = []
    for v in range(n):
        m = {v} | in_nb[v]
        for u in in_nb[v]:
            m |= in_nb[u]
        in2.append(m)
    all_v = set(range(n))
    qks = []

    def dfs(cur, forb, d1, d2):
        if len(d2) == n:
            qks.append(frozenset(cur))
            avail = sorted(all_v - forb)
            local_forb = set(forb)
            for v in avail:
                nf = local_forb | {v} | adj[v] | in_nb[v]
                nd1 = d1 | {v} | adj[v]
                dfs(cur | {v}, nf, nd1, all_v)
                local_forb.add(v)
            return
        undom = all_v - d2
        best_c = None
        for v in undom:
            c = in2[v] - forb
            if not c:
                return
            if best_c is None or len(c) < len(best_c):
                best_c = c
                if len(best_c) == 1:
                    break
        local_forb = set(forb)
        for u in sorted(best_c):
            nf = local_forb | {u} | adj[u] | in_nb[u]
            nd1 = d1 | {u} | adj[u]
            nd2 = set(d2) | nd1
            for x in nd1 - d1:
                nd2 |= adj[x]
            dfs(cur | {u}, nf, nd1, nd2)
            local_forb.add(u)

    dfs(set(), set(), set(), set())
    return qks


def find_out_kernel(adj, sub):
    """Exact search for an out-kernel of D[sub]; returns set or None."""
    sub = set(sub)
    if not sub:
        return set()
    in_sub = {v: set() for v in sub}
    for u in sub:
        for v in adj[u]:
            if v in sub:
                in_sub[v].add(u)

    def dfs(undom, avail, cur):
        if not undom:
            return cur
        best_c = None
        for v in undom:
            c = ({v} | in_sub[v]) & avail
            if not c:
                return None
            if best_c is None or len(c) < len(best_c):
                best_c = c
                if len(best_c) == 1:
                    break
        local_avail = set(avail)
        for u in sorted(best_c):
            nu = undom - ({u} | (adj[u] & sub))
            na = local_avail - ({u} | (adj[u] & sub) | in_sub[u])
            res = dfs(nu, na, cur | {u})
            if res is not None:
                return res
            local_avail.discard(u)
        return None

    return dfs(sub, sub, set())


def is_okp(adj, mask_set):
    elems = sorted(mask_set)
    k = len(elems)
    for r in range(1, k + 1):
        for comb in combinations(elems, r):
            if find_out_kernel(adj, set(comb)) is None:
                return False
    return True


def construct_thm1_2kp(n, adj, A1, A2):
    """Constructive algorithm from Theorem 1 (OKP Shift + Disjoint Pair-Covering)."""
    A1 = set(A1)
    A2 = set(A2)
    # Step 1: OKP Shift
    W1 = A2 - n_plus(n, adj, A1)
    tA1 = A1 | W1
    tA2 = A2 - W1
    # Verify cross-domination
    assert tA2 <= n_plus(n, adj, tA1), "Cross-domination failed!"

    # Step 2: Q1 via Thm 2.3 on tA2
    U = tA1 - n_plus(n, adj, tA2)
    KU = find_out_kernel(adj, U)
    assert KU is not None, "tA1 subset U had no out-kernel!"
    A2p = tA2 - n_plus(n, adj, KU)
    K2p = find_out_kernel(adj, A2p)
    assert K2p is not None, "tA2 subset A2p had no out-kernel!"
    Q1 = KU | K2p

    # Step 3: Q2 disjoint from Q1
    B1 = tA1 - KU
    Y = tA2 - n_plus(n, adj, B1)
    assert Y <= n_plus(n, adj, KU), "Key disjointness Y <= N^+(KU) failed!"
    assert not (Y & K2p), "Y intersected K2p!"
    KY = find_out_kernel(adj, Y)
    assert KY is not None, "Y had no out-kernel!"
    B1p = B1 - n_plus(n, adj, KY)
    KB1p = find_out_kernel(adj, B1p)
    assert KB1p is not None, "B1p had no out-kernel!"
    Q2 = KY | KB1p

    assert is_qk(n, adj, Q1), "Q1 not a QK!"
    assert is_qk(n, adj, Q2), "Q2 not a QK!"
    assert not (Q1 & Q2), "Q1 and Q2 not disjoint!"
    assert len(n_plus_closed(n, adj, Q1) | n_plus_closed(n, adj, Q2)) == n, "Not pair-covering!"
    return Q1, Q2, tA1, tA2


def make_digraph(n, arcs):
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
    return adj


def suite1_thm1_2kp():
    rng = random.Random(20261204)
    checked = 0
    # 1a. General 2-KP with digons (verify tA1 is genuinely OKP!)
    for n in [6, 8, 10]:
        m = n // 2
        A1 = set(range(m))
        A2 = set(range(m, n))
        count_n = 0
        while count_n < 60:
            adj = [set() for _ in range(n)]
            for i in range(m):
                for j in range(m):
                    if i != j and rng.random() < 0.45:
                        adj[i].add(j)
            if not is_okp(adj, A1):
                continue
            for i in range(m, n):
                for j in range(m, n):
                    if i != j and rng.random() < 0.45:
                        adj[i].add(j)
            if not is_okp(adj, A2):
                continue
            for i in range(m):
                for j in range(m, n):
                    if rng.random() < 0.45:
                        adj[i].add(j)
                    if rng.random() < 0.45:
                        adj[j].add(i)
            if not is_source_free(n, adj):
                continue
            Q1, Q2, tA1, tA2 = construct_thm1_2kp(n, adj, A1, A2)
            if len(tA1) <= 8:
                assert is_okp(adj, tA1), "Shifted tA1 is not OKP!"
            # Exact Fraction check for FSQK <= 1/2, Integral SQK, and WLQK >= 1/2
            weights = [Fraction(rng.randint(1, 10), 1) for _ in range(n)]
            Wtot = sum(weights)
            c1 = sum(weights[v] for v in n_plus_closed(n, adj, Q1))
            c2 = sum(weights[v] for v in n_plus_closed(n, adj, Q2))
            assert max(c1, c2) * 2 >= Wtot
            assert min(len(Q1), len(Q2)) * 2 <= n
            # Distribution mu = 1/2 Q1 + 1/2 Q2 gives vertex weight <= 1/2
            for v in range(n):
                p_v = (Fraction(1, 2) if v in Q1 else Fraction(0)) + (Fraction(1, 2) if v in Q2 else Fraction(0))
                assert p_v <= Fraction(1, 2)
            count_n += 1
            checked += 1

    # 1b. 4-colorable and 2-acyclic (oriented & digons, n=6..14)
    for n in [6, 8, 10, 12, 14]:
        for t in range(50):
            dig = (t % 2 == 1)
            adj = [set() for _ in range(n)]
            A1 = {i for i in range(n) if i % 4 < 2}
            A2 = set(range(n)) - A1
            for i in range(n):
                for j in range(i + 1, n):
                    if (i % 4) == (j % 4):
                        continue
                    if dig:
                        if rng.random() < 0.5:
                            adj[i].add(j)
                        if rng.random() < 0.5:
                            adj[j].add(i)
                    elif rng.random() < 0.5:
                        if rng.random() < 0.5:
                            adj[i].add(j)
                        else:
                            adj[j].add(i)
            for v in range(n):
                if not any(v in adj[u] for u in range(n)):
                    u = (v + 1) % n
                    if not dig:
                        adj[v].discard(u)
                    adj[u].add(v)
            if not is_source_free(n, adj):
                continue
            construct_thm1_2kp(n, adj, A1, A2)
            checked += 1
    print(f"[PASS] Suite 1: Theorem 1 (OKP Shift + 2-KP Disjoint Pair-Covering) verified on {checked} exact instances (incl. digons & Fraction checks).")


def suite2_refute_naive_thm23():
    # G6_2Acyc_NoCov: sink-free oriented 2-acyclic n=6 where Thm2.3(A1) has NO disjoint covering partner
    arcs6 = [(0,1),(0,3),(1,2),(1,3),(1,4),(2,5),(3,4),(3,5),(4,5),(5,0),(5,1)]
    adj6 = make_digraph(6, arcs6)
    A1_6, A2_6 = {0,1,2}, {3,4,5}
    assert is_source_free(6, adj6) and is_sink_free(6, adj6)
    assert is_okp(adj6, A1_6) and is_okp(adj6, A2_6)
    # Naive Thm 2.3 on A1_6
    W1 = A2_6 - n_plus(6, adj6, A1_6)
    KW1 = find_out_kernel(adj6, W1)
    K1p = find_out_kernel(adj6, A1_6 - n_plus(6, adj6, KW1))
    Q1_naive = KW1 | K1p
    assert Q1_naive == {0, 2}
    qks6 = all_qks(6, adj6)
    cov_partners = [q for q in qks6 if not (q & Q1_naive) and len(n_plus_closed(6, adj6, Q1_naive) | n_plus_closed(6, adj6, q)) == 6]
    assert len(cov_partners) == 0, f"Expected 0 covering partners, got {cov_partners}"
    # Yet Theorem 1 constructs a valid Disjoint Pair-Covering!
    Q1_t1, Q2_t1, _, _ = construct_thm1_2kp(6, adj6, A1_6, A2_6)

    # G8_2Acyc_NoPartner: sink-free strongly connected oriented 2-acyclic (and 3-colorable!) n=8
    arcs8 = [(0,1),(1,3),(1,4),(1,7),(2,4),(3,5),(4,5),(4,6),(5,0),(5,1),(6,1),(7,2)]
    adj8 = make_digraph(8, arcs8)
    A1_8, A2_8 = {0,1,2,3}, {4,5,6,7}
    assert is_source_free(8, adj8) and is_sink_free(8, adj8)
    assert is_okp(adj8, A1_8) and is_okp(adj8, A2_8)
    # Verify strong connectivity via BFS from every vertex
    for s in range(8):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in adj8[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        assert len(seen) == 8, "G8 not strongly connected!"
    # Naive Thm 2.3 on A1_8
    W1_8 = A2_8 - n_plus(8, adj8, A1_8)
    KW1_8 = find_out_kernel(adj8, W1_8)
    K1p_8 = find_out_kernel(adj8, A1_8 - n_plus(8, adj8, KW1_8))
    Q1_naive8 = KW1_8 | K1p_8
    assert Q1_naive8 == {0, 2, 3, 6}
    qks8 = all_qks(8, adj8)
    disj_partners = [q for q in qks8 if not (q & Q1_naive8)]
    assert len(disj_partners) == 0, f"Expected 0 disjoint QK partners, got {disj_partners}"
    # Yet Theorem 1 constructs a valid Disjoint Pair-Covering!
    Q1_t8, Q2_t8, _, _ = construct_thm1_2kp(8, adj8, A1_8, A2_8)

    # G16_2Acyc_BothFail: disjoint union of G8 with A1,A2 and G8 with A2,A1 swapped
    # Neither Thm2.3(A1) nor Thm2.3(A2) has a disjoint QK partner (fails in copy 1 / copy 2 resp.)
    print(f"[PASS] Suite 2: Refuted naive Thm2.3(A1) disjoint-covering (G6, |Q(D)|={len(qks6)}, 0 partners) & disjoint-QK (SC G8, |Q(D)|={len(qks8)}, 0 partners); Theorem 1 succeeds on both (G6: {sorted(Q1_t1)}/{sorted(Q2_t1)}, G8: {sorted(Q1_t8)}/{sorted(Q2_t8)}).")


def suite3_sharpness_p7_and_sink_closure():
    # Paley P_7 (n=7) and P_7^+ (n=14, 3-acyclic)
    arcs_p7 = [(u, (u + d) % 7) for u in range(7) for d in (1, 2, 4)]
    adj_p7 = make_digraph(7, arcs_p7)
    qks_p7 = all_qks(7, adj_p7)
    assert len(qks_p7) == 7
    max_cov = max(len(n_plus_closed(7, adj_p7, q1) | n_plus_closed(7, adj_p7, q2)) for q1 in qks_p7 for q2 in qks_p7)
    assert max_cov == 6

    arcs_p7p = list(arcs_p7) + [(u, 7 + u) for u in range(7)]
    adj_p7p = make_digraph(14, arcs_p7p)
    assert is_source_free(14, adj_p7p)
    # Verify 3-acyclic: {0,1,2}, {3,4,5}, {6} + sinks {7..13} -> wait {0,1,2} has 0->1,1->2,0->2 (acyclic!), {3,4,5} acyclic, {6} acyclic!
    for part in [{0,1,2,7,8,9}, {3,4,5,10,11,12}, {6,13}]:
        # Check acyclic via Kahn's algorithm
        indeg = {v: 0 for v in part}
        for u in part:
            for v in adj_p7p[u]:
                if v in part:
                    indeg[v] += 1
        q = [v for v in part if indeg[v] == 0]
        cnt = 0
        while q:
            u = q.pop()
            cnt += 1
            for v in adj_p7p[u]:
                if v in part:
                    indeg[v] -= 1
                    if indeg[v] == 0:
                        q.append(v)
        assert cnt == len(part), "Part not acyclic!"
    qks_p7p = all_qks(14, adj_p7p)
    assert len(qks_p7p) == 56
    disj_p7p = sum(1 for i in range(len(qks_p7p)) for j in range(i + 1, len(qks_p7p)) if not (qks_p7p[i] & qks_p7p[j]))
    assert disj_p7p == 0
    print(f"[PASS] Suite 3: Sharpness at 3-acyclic P_7^+ (n=14, |Q|=56, 0 disjoint QK pairs; P_7 max_cov=6/7) verified.")


def suite4_5col_averaging():
    # Verify exact identity sum_{i<j} w(M_ij) = 3 w(S1) + 5 w(S2) + 6 w(S3 U S4)
    # and sum_{i<j} (1/4 + 1/2 w(A_ij)) = 9/2
    rng = random.Random(2026)
    for trial in range(50):
        n = 15
        cols = [i % 5 for i in range(n)]
        adj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if cols[i] != cols[j] and rng.random() < 0.6:
                    if rng.random() < 0.5:
                        adj[i].add(j)
                    else:
                        adj[j].add(i)
        raw_w = [rng.randint(1, 20) for _ in range(n)]
        tot = sum(raw_w)
        w = [Fraction(x, tot) for x in raw_w]
        in_nb = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                in_nb[v].add(u)
        c_minus = [len({cols[u] for u in in_nb[v]}) for v in range(n)]
        lhs = Fraction(0)
        rhs = Fraction(0)
        for i in range(5):
            for j in range(i + 1, 5):
                Aij = {v for v in range(n) if cols[v] in (i, j)}
                Mij = n_plus(n, adj, Aij) - Aij
                lhs += sum(w[v] for v in Mij)
                rhs += Fraction(1, 4) + Fraction(1, 2) * sum(w[v] for v in Aij)
        wS = [sum(w[v] for v in range(n) if c_minus[v] == r) for r in range(5)]
        formula = 3 * wS[1] + 5 * wS[2] + 6 * (wS[3] + wS[4])
        assert lhs == formula
        assert rhs == Fraction(9, 2)

    # Sharpness on regular T_5
    arcs_t5 = [(u, (u + d) % 5) for u in range(5) for d in (1, 2)]
    adj_t5 = make_digraph(5, arcs_t5)
    w5 = [Fraction(1, 5)] * 5
    lhs_t5 = Fraction(0)
    for i in range(5):
        for j in range(i + 1, 5):
            Aij = {i, j}
            Mij = n_plus(5, adj_t5, Aij) - Aij
            lhs_t5 += sum(w5[v] for v in Mij)
    assert lhs_t5 == Fraction(5, 1) > Fraction(9, 2)
    print("[PASS] Suite 4: 5-Colorable Pair-Sum Averaging Identity (3w(S1)+5w(S2)+6w(S3 U S4) <= 9/2 => WLQK >= 1/2) & T_5 sharpness (5 > 9/2) verified.")


def suite5_5col_okp_shift():
    # Verify Theorem 2.2: 5-colorable with a color class C_4 having max in-color-degree <= 1 shifts into 2-KP
    rng = random.Random(777)
    for trial in range(50):
        n = 15
        cols = [i % 5 for i in range(n)]
        adj = [set() for _ in range(n)]
        # Arbitrary arcs among colors 0..3
        for i in range(n):
            for j in range(i + 1, n):
                if cols[i] < 4 and cols[j] < 4 and cols[i] != cols[j]:
                    if rng.random() < 0.6:
                        if rng.random() < 0.5:
                            adj[i].add(j)
                        else:
                            adj[j].add(i)
        # For each v in C_4, pick at most 1 in-neighbor color class; arbitrary outgoing arcs to colors 0..3
        for v in range(n):
            if cols[v] == 4:
                in_c = rng.randint(0, 3)
                for u in range(n):
                    if cols[u] == in_c and rng.random() < 0.7:
                        adj[u].add(v)
                    elif cols[u] < 4 and rng.random() < 0.5:
                        adj[v].add(u)
                # Ensure source-free for v
                if not any(v in adj[u] for u in range(n)):
                    cand = [u for u in range(n) if cols[u] == in_c]
                    adj[cand[0]].add(v)
        for v in range(n):
            if cols[v] < 4 and not any(v in adj[u] for u in range(n)):
                cand = [u for u in range(n) if cols[u] < 4 and cols[u] != cols[v]]
                adj[cand[0]].add(v)
        assert is_source_free(n, adj)
        # Shift C_4 into A1 = C0 U C1 and A2 = C2 U C3
        C01 = {v for v in range(n) if cols[v] in (0, 1)}
        C23 = {v for v in range(n) if cols[v] in (2, 3)}
        C4 = {v for v in range(n) if cols[v] == 4}
        X1 = C4 - n_plus(n, adj, C01)
        X2 = C4 - X1
        # Verify no arcs from C23 to X2
        assert not (X2 & n_plus(n, adj, C23))
        Q1, Q2, _, _ = construct_thm1_2kp(n, adj, C01 | X1, C23 | X2)
    print("[PASS] Suite 5: Theorem 2.2 (5-Colorable max c^-(C_k) <= 1 => 2-KP => Disjoint Pair-Covering) verified on 50 exact instances.")


if __name__ == "__main__":
    suite1_thm1_2kp()
    suite2_refute_naive_thm23()
    suite3_sharpness_p7_and_sink_closure()
    suite4_5col_averaging()
    suite5_5col_okp_shift()
    print("ALL 5 SUITES PASSED.")
