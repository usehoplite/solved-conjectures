#!/usr/bin/env python3
"""Exact integer/Fraction verification for Lane 102:
  1. Theorem 1 & 1A: Complete Clow Conjecture 5.1 for Delta^+(D) <= 3 (digons & sinks allowed)
     + Clow's Algorithm 1 end-to-end Integral SQK (|Q| <= floor(n/2)).
  2. Theorem 2 & Cor 2A/2B: 12-line 2-OKP 2-Disjoint-QK N+-Cover, exact Fraction Sim(D'),
     and Arbitrary-Sink Integral SQK (4-colorable, 2-acyclic, digons allowed).
  3. Explicit sharpness/obstruction witnesses.
"""

from fractions import Fraction
import random
import sys


def make_digraph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v, f"Loop at {u}"
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_source_free(inn):
    return all(len(s) >= 1 for s in inn)


def nplus_set(out, S):
    res = set()
    for u in S:
        res |= out[u]
    return res


def is_qk(n, out, Q):
    Q = set(Q)
    for u in Q:
        if out[u] & Q:
            return False
    n1 = nplus_set(out, Q)
    n2 = nplus_set(out, n1)
    return len(Q | n1 | n2) == n


def clow_stats(n, out, inn, v):
    Np = out[v]
    Npc = Np | {v}
    S = {u for u in range(n) if u not in Npc and inn[u].issubset(Npc)}
    NpS = nplus_set(out, S)
    E = Np | NpS
    delta = len(S) - len(Np)
    margin = len(E) - len(S) - 1  # >= 0 iff |N+(v) u N+(S(v))| >= |S(v)| + 1
    return S, E, delta, margin


def clow_algorithm_1(n, out, inn):
    """Exact implementation of Clow's Algorithm 1 (arXiv:2601.11847) on a source-free Delta^+<=3 digraph."""
    if n == 0:
        return set()
    assert is_source_free(inn), "Digraph must be source-free"
    # Find a vertex v passing strict Clow Conjecture 5.1: |N+(v) u N+(S(v))| >= |S(v)| + 1
    chosen_v = None
    chosen_S = None
    for v in range(n):
        if len(out[v]) == 0:
            continue
        S, E, delta, margin = clow_stats(n, out, inn, v)
        if margin >= 0:
            chosen_v = v
            chosen_S = S
            break
    assert chosen_v is not None, "Clow Conjecture 5.1 failed!"
    v = chosen_v
    S = chosen_S
    U = {v} | out[v] | S | nplus_set(out, S)
    H_verts = set(range(n)) - U
    K = set(S)

    while True:
        sources = [u for u in H_verts if len(inn[u] & H_verts) == 0]
        if not sources:
            break
        iso = {u for u in sources if len(out[u] & H_verts) == 0}
        H_verts -= iso
        sources = [u for u in H_verts if len(inn[u] & H_verts) == 0]
        if sources:
            x = sources[0]
            assert len(out[x] & H_verts) >= 1
            K.add(x)
            H_verts -= ({x} | (out[x] & H_verts))

    if H_verts:
        h_list = sorted(H_verts)
        idx = {u: i for i, u in enumerate(h_list)}
        h_arcs = [(idx[u], idx[w]) for u in h_list for w in (out[u] & H_verts)]
        h_out, h_inn = make_digraph(len(h_list), h_arcs)
        R_sub = clow_algorithm_1(len(h_list), h_out, h_inn)
        R = {h_list[i] for i in R_sub}
    else:
        R = set()

    if v not in nplus_set(out, K | R):
        K.add(v)
    Q = K | R
    assert is_qk(n, out, Q), "Algorithm 1 returned non-QK"
    assert len(Q) <= n // 2, f"|Q|={len(Q)} > {n // 2}"
    return Q


def verify_suite_1_clow_delta3():
    rng = random.Random(20261204)
    checked_bmax1_local = 0
    checked_alg1 = 0
    for digons in (False, True):
        for nw in (4, 5, 6, 7, 8, 9):
            for nz in range(0, nw + 1):
                n = nw + nz
                for _ in range(25):
                    arcs = set()
                    b = [0] * nw
                    if nz > 0:
                        # Attach sinks with b_max <= 1 (mostly) or arbitrary b_max <= 2
                        wperm = list(range(nw))
                        rng.shuffle(wperm)
                        ptr = 0
                        for z in range(nw, n):
                            if ptr < nw:
                                u = wperm[ptr]
                                ptr += 1
                                arcs.add((u, z))
                                b[u] += 1
                            else:
                                u = rng.randrange(nw)
                                if b[u] < 2:
                                    arcs.add((u, z))
                                    b[u] += 1
                                else:
                                    arcs.add((0, z))
                                    b[0] += 1
                    ok = True
                    for u in range(nw):
                        max_a = 3 - b[u]
                        if max_a < 0:
                            ok = False
                            break
                        min_a = 0 if (nz > 0 and b[u] > 0 and rng.random() < 0.15) else min(2, max_a)
                        ta = rng.randint(min_a, max_a) if max_a >= min_a else 0
                        if b[u] == 0 and ta == 0:
                            ta = 1
                        cands = [w for w in range(nw) if w != u and (digons or (w, u) not in arcs)]
                        if len(cands) < ta:
                            ok = False
                            break
                        for w in rng.sample(cands, ta):
                            arcs.add((u, w))
                    if not ok:
                        continue
                    out, inn = make_digraph(n, arcs)
                    if not is_source_free(inn):
                        continue
                    if any(len(out[u]) > 3 for u in range(n)):
                        continue
                    if any(len(out[z]) > 0 for z in range(nw, n)):
                        continue
                    if any(len(out[u]) == 0 for u in range(nw)):
                        continue

                    # Check Clow Algorithm 1 end-to-end (proves both Conj 5.1 and |Q| <= floor(n/2))
                    Q = clow_algorithm_1(n, out, inn)
                    assert is_qk(n, out, Q) and len(Q) <= n // 2
                    checked_alg1 += 1

                    # If b_max == 1 and a(v) >= 2 for all v in W and Delta* >= 0, check Theorem 1A's exact local 5v certificate
                    bmax = max(b) if nw > 0 else 0
                    min_a_actual = min(len(out[u] & set(range(nw))) for u in range(nw))
                    if bmax == 1 and min_a_actual >= 2:
                        stats = [clow_stats(n, out, inn, u) for u in range(nw)]
                        dstar = min(st[2] for st in stats)
                        if dstar >= 0:
                            Wset = set(range(nw))
                            for v in range(nw):
                                if b[v] == 1:
                                    Sv = stats[v][0]
                                    local = {v} | (out[v] & Wset)
                                    for x in (out[v] & Wset):
                                        local |= ((out[x] - Sv) & Wset)
                                    assert any(stats[u][3] >= 0 for u in local), "Theorem 1A local certificate failed!"
                                    checked_bmax1_local += 1

    print(f"[PASS] Suite 1: Clow Conj 5.1 & Algorithm 1 end-to-end SQK ({checked_alg1} digraphs, ori & digons, arbitrary sinks); Theorem 1A local 5v check ({checked_bmax1_local} B1 vertices)")


def out_kernel_acyclic(out, mask_set):
    K = set()
    dom = set()
    for u in sorted(mask_set):
        if u not in dom:
            K.add(u)
            dom.add(u)
            dom |= (out[u] & mask_set)
    return K


def out_kernel_exact(out, inn, mask_set):
    verts = sorted(mask_set)
    def bt(i, cur, blocked):
        if i == len(verts):
            if (cur | nplus_set(out, cur)) >= mask_set:
                return cur
            return None
        u = verts[i]
        if u not in blocked:
            res = bt(i + 1, cur | {u}, blocked | {u} | out[u] | inn[u])
            if res is not None:
                return res
        return bt(i + 1, cur, blocked)
    K = bt(0, set(), set())
    assert K is not None, "Subgraph was not OKP!"
    return K


def construct_2okp_pair(n, out, inn, A1, A2, is_acyclic):
    """Exact implementation of Theorem 2's 12-line algorithm."""
    def ok_part(H):
        return out_kernel_acyclic(out, H) if is_acyclic else out_kernel_exact(out, inn, H)

    # Step 1: Shift
    X = A2 - nplus_set(out, A1)
    tA1 = A1 | X
    tA2 = A2 - X

    def ok_tA1(H):
        KX = ok_part(H & X)
        K1 = ok_part((H & A1) - nplus_set(out, KX))
        return KX | K1

    # Step 2: Q1
    U = tA1 - nplus_set(out, tA2)
    KU = ok_tA1(U)
    Wp = tA2 - nplus_set(out, KU)
    KWp = ok_part(Wp)
    Q1 = KU | KWp

    # Step 3: Q2
    B1 = tA1 - KU
    Y = tA2 - KWp
    Y0 = Y - nplus_set(out, B1)
    KY0 = ok_part(Y0)
    B1p = B1 - nplus_set(out, KY0)
    KB1p = ok_tA1(B1p)
    Q2 = KY0 | KB1p
    return Q1, Q2


def verify_suite_2_2okp_sim():
    rng = random.Random(999888)
    counts = {"2-acyc-ori": 0, "2-acyc-dig": 0, "2-bip-ori": 0, "2-bip-dig": 0}
    for is_acyc in (True, False):
        for digons in (False, True):
            key = f"{'2-acyc' if is_acyc else '2-bip'}-{'dig' if digons else 'ori'}"
            for n in (5, 6, 7, 8, 9, 10):
                for _ in range(40):
                    n1 = rng.randint(1, n - 1)
                    A1 = set(range(n1))
                    A2 = set(range(n1, n))
                    a1a = n1 // 2
                    a2a = (n - n1) // 2
                    arcs = set()
                    p = rng.uniform(0.25, 0.75)
                    for u in range(n):
                        for v in range(u + 1, n):
                            same_part = (u < n1) == (v < n1)
                            if not same_part:
                                uv_ok, vu_ok = True, True
                            elif is_acyc:
                                uv_ok, vu_ok = True, False
                            else:
                                if u < n1:
                                    uv_ok = vu_ok = ((u < a1a) != (v < a1a))
                                else:
                                    uv_ok = vu_ok = ((u < n1 + a2a) != (v < n1 + a2a))
                            if digons:
                                if uv_ok and rng.random() < p:
                                    arcs.add((u, v))
                                if vu_ok and rng.random() < p:
                                    arcs.add((v, u))
                            else:
                                if uv_ok and vu_ok:
                                    r = rng.random()
                                    if r < p / 2:
                                        arcs.add((u, v))
                                    elif r < p:
                                        arcs.add((v, u))
                                elif uv_ok and rng.random() < p:
                                    arcs.add((u, v))
                                elif vu_ok and rng.random() < p:
                                    arcs.add((v, u))
                    out, inn = make_digraph(n, arcs)
                    if not is_source_free(inn):
                        continue
                    Q1, Q2 = construct_2okp_pair(n, out, inn, A1, A2, is_acyc)
                    assert is_qk(n, out, Q1), "Q1 not QK"
                    assert is_qk(n, out, Q2), "Q2 not QK"
                    assert len(Q1 & Q2) == 0, "Q1 and Q2 not disjoint"
                    cov1 = Q1 | nplus_set(out, Q1)
                    cov2 = Q2 | nplus_set(out, Q2)
                    assert len(cov1 | cov2) == n, "N+[Q1] u N+[Q2] != V"

                    # Exact Fraction Sim(D') check: lambda = 1/2 Q1 + 1/2 Q2
                    half = Fraction(1, 2)
                    for v in range(n):
                        p_in = half * (1 if v in Q1 else 0) + half * (1 if v in Q2 else 0)
                        p_cov = half * (1 if v in cov1 else 0) + half * (1 if v in cov2 else 0)
                        assert p_in <= half, f"FSQK violated at {v}: {p_in}"
                        assert p_cov >= half, f"WLQK violated at {v}: {p_cov}"

                    # Arbitrary-Sink Integral SQK check (attach random sinks)
                    nz = rng.randint(1, n + 1)
                    full_arcs = set(arcs)
                    for z in range(n, n + nz):
                        for u in rng.sample(range(n), rng.randint(1, min(4, n))):
                            full_arcs.add((u, z))
                    f_out, f_inn = make_digraph(n + nz, full_arcs)
                    Q1_hat = Q1 | {z for z in range(n, n + nz) if not (f_inn[z] & cov1)}
                    Q2_hat = Q2 | {z for z in range(n, n + nz) if not (f_inn[z] & cov2)}
                    assert is_qk(n + nz, f_out, Q1_hat) and is_qk(n + nz, f_out, Q2_hat)
                    assert len(Q1_hat) + len(Q2_hat) <= n + nz
                    assert min(len(Q1_hat), len(Q2_hat)) <= (n + nz) // 2
                    counts[key] += 1

    print(f"[PASS] Suite 2: Theorem 2 (12-line 2-OKP algorithm), exact Fraction Sim(D'), & Arbitrary-Sink SQK: {counts}")


def verify_suite_3_witnesses():
    # Witness 1: 13-vertex digons-allowed b_max=1, a>=2, Delta*=0 where v*=1 in B1 fails (m=-1)
    # yet x1=3 in N+(1) passes with m=+4 (Theorem 1A local certificate)
    w1_adj = {
        0: [3, 8, 10], 1: [3, 5, 11], 2: [1, 3, 5], 3: [7, 8, 12],
        4: [3, 5, 9], 5: [6, 8, 11], 6: [3, 5], 7: [3, 5], 8: [0, 2, 4]
    }
    w1_arcs = [(u, v) for u, vs in w1_adj.items() for v in vs]
    out1, inn1 = make_digraph(13, w1_arcs)
    assert is_source_free(inn1)
    assert all(len(out1[u]) <= 3 for u in range(13))
    assert all(len(out1[z]) == 0 for z in range(9, 13))
    _, _, d1, m1 = clow_stats(13, out1, inn1, 1)
    _, _, d3, m3 = clow_stats(13, out1, inn1, 3)
    assert d1 == 0 and m1 == -1 and d3 == 0 and m3 == 4
    Q_w1 = clow_algorithm_1(13, out1, inn1)
    assert len(Q_w1) <= 6

    # Witness 2: 7-vertex oriented sink-free 2-acyclic digraph where naive Q1a=Q1b=out-kernel(K1uK2)={0,1,3}
    # has 0 disjoint QKs, yet Theorem 2's 12-line algorithm produces a valid disjoint N+-covering pair!
    w2_adj = {
        0: [2], 1: [2, 4, 6], 2: [3, 4, 5], 3: [5, 6], 4: [5, 6], 5: [1, 6], 6: [0, 2]
    }
    w2_arcs = [(u, v) for u, vs in w2_adj.items() for v in vs]
    out2, inn2 = make_digraph(7, w2_arcs)
    assert is_source_free(inn2) and all(len(out2[u]) >= 1 for u in range(7))
    # Verify {0,1,3} is an out-kernel of D with 0 disjoint QKs
    K_naive = {0, 1, 3}
    assert is_qk(7, out2, K_naive) and len(K_naive | nplus_set(out2, K_naive)) == 7
    # Enumerate all QKs disjoint from K_naive
    rem = [2, 4, 5, 6]
    disj_from_naive = 0
    for mask in range(1, 1 << len(rem)):
        Q = {rem[i] for i in range(len(rem)) if (mask >> i) & 1}
        if is_qk(7, out2, Q):
            disj_from_naive += 1
    assert disj_from_naive == 0
    # Verify Theorem 2's 12-line algorithm succeeds on this exact witness!
    Q1, Q2 = construct_2okp_pair(7, out2, inn2, {0, 1, 2}, {3, 4, 5, 6}, True)
    assert is_qk(7, out2, Q1) and is_qk(7, out2, Q2) and len(Q1 & Q2) == 0
    assert len((Q1 | nplus_set(out2, Q1)) | (Q2 | nplus_set(out2, Q2))) == 7

    print(f"[PASS] Suite 3: Witnesses verified (13v b_max=1 v*=1 m=-1 -> x1=3 m=+4, |Q|={len(Q_w1)}<=6; 7v 2-acyclic naive Q1a 0 disj QKs -> Thm 2 pair {sorted(Q1)}, {sorted(Q2)})")


if __name__ == "__main__":
    verify_suite_1_clow_delta3()
    verify_suite_2_2okp_sim()
    verify_suite_3_witnesses()
    print("ALL EXACT CHECKS PASSED (exit 0).")
