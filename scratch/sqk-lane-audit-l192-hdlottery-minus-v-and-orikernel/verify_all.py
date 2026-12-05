#!/usr/bin/env python3
"""
SQK Lane 194 — Exact Integer / Fraction Verification Suite
Audits Lane 192 (Thms 2.1, 2.2, 2.3, Lem 3.1), verifies HDLottery_{-v}(S)
benchmarks and new theorems, and certifies the Out-Star Chvatal-Lovasz Lemma
and Universal |K| <= 2 Kernel Theorem (with |K| = 3 sharpness witness).
"""

from fractions import Fraction
import random


# ---------------------------------------------------------------------------
# Exact Digraph & QK Primitives
# ---------------------------------------------------------------------------

def build_adj(n, edges):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_source_free(n, inn):
    return all(len(inn[u]) > 0 for u in range(n))


def is_oriented(n, out):
    return all(v not in out[u] or u not in out[v] for u in range(n) for v in out[u])


def is_qk(n, out, Q):
    for u in Q:
        if out[u] & Q:
            return False
    cov = set(Q)
    for u in Q:
        cov |= out[u]
        for w in out[u]:
            cov |= out[w]
    return len(cov) == n


def is_out_kernel(n, out, K):
    for u in K:
        if out[u] & K:
            return False
    cov = set(K)
    for u in K:
        cov |= out[u]
    return len(cov) == n


def enum_qks(n, out, inn):
    full = set(range(n))
    npp = [set([u]) | out[u] | set().union(*(out[w] for w in out[u])) for u in range(n)]
    qks = []

    def dfs(idx, cur, forbid, cov):
        if cov == full:
            qks.append(frozenset(cur))
        if idx == n:
            return
        rem = set(cov)
        for i in range(idx, n):
            if i not in forbid:
                rem |= npp[i]
        if rem != full:
            return
        for i in range(idx, n):
            if i not in forbid:
                dfs(i + 1, cur | {i}, forbid | {i} | out[i] | inn[i], cov | npp[i])

    dfs(0, set(), set(), set())
    return qks


def chvatal_lovasz_qk(verts, out, inn):
    if not verts:
        return set()
    v = min(verts)
    rem = verts - ({v} | (out[v] & verts))
    Q = chvatal_lovasz_qk(rem, out, inn)
    if Q & inn[v]:
        return Q
    return Q | {v}


def check_strong_sim(n, out, dist):
    assert sum(dist.values()) == Fraction(1)
    assert all(w >= 0 for w in dist.values())
    for Q in dist:
        assert is_qk(n, out, Q)
    for u in range(n):
        p_in = sum(w for Q, w in dist.items() if u in Q)
        assert p_in <= Fraction(1, 2), f"StrongSim failed at {u}: {p_in}"


def check_jss(n, out, dist):
    check_strong_sim(n, out, dist)
    for u in range(n):
        p_cov = Fraction(0)
        for Q, w in dist.items():
            nclosed = set(Q)
            for q in Q:
                nclosed |= out[q]
            if u in nclosed:
                p_cov += w
        assert p_cov >= Fraction(1, 2), f"JSS cov failed at {u}: {p_cov}"


def check_hdl_minus_v(n, out, v, dist):
    assert sum(dist.values()) == Fraction(1)
    assert all(w >= 0 for w in dist.values())
    for Q in dist:
        assert is_qk(n, out, Q)
    for u in range(n):
        p_in = sum(w for Q, w in dist.items() if u in Q)
        p_open = Fraction(0)
        for Q, w in dist.items():
            nplus = set().union(*(out[q] for q in Q)) if Q else set()
            if u in nplus:
                p_open += w
        if u != v:
            assert p_in <= Fraction(1, 2), f"HDLottery_{{-{v}}} upper failed at {u}: {p_in}"
            assert p_in + p_open >= Fraction(1, 2), f"HDLottery_{{-{v}}} cov failed at {u}: {p_in + p_open}"
        else:
            assert Fraction(1, 2) * p_in + p_open >= Fraction(1, 2), (
                f"HDLottery_{{-{v}}} diag failed at {v}: {Fraction(1,2)*p_in + p_open}"
            )


def exact_simplex_max_min(A):
    """
    Exact Fraction Simplex for:
      max t  s.t.  A x >= t 1, sum(x) = 1, x >= 0
    where A is R x m with all entries >= 0.
    Solves dual: max sum(y) s.t. A^T y <= 1, y >= 0; returns (t_opt, primal_x, dual_y).
    """
    R = len(A)
    m = len(A[0])
    T = [[Fraction(0)] * (R + m + 1) for _ in range(m + 1)]
    for j in range(m):
        for i in range(R):
            T[j][i] = A[i][j]
        T[j][R + j] = Fraction(1)
        T[j][R + m] = Fraction(1)
    for i in range(R):
        T[m][i] = Fraction(-1)
    cols = R + m
    basis = [R + j for j in range(m)]
    while True:
        piv_c = -1
        for c in range(cols):
            if T[m][c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for r in range(m):
            if T[r][piv_c] > 0:
                ratio = T[r][cols] / T[r][piv_c]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    piv_r = r
        if piv_r == -1:
            return Fraction(0), None, None
        piv = T[piv_r][piv_c]
        T[piv_r] = [x / piv for x in T[piv_r]]
        for r in range(m + 1):
            if r == piv_r:
                continue
            f = T[r][piv_c]
            if f != 0:
                T[r] = [T[r][c] - f * T[piv_r][c] for c in range(cols + 1)]
        basis[piv_r] = piv_c
    dual_opt = T[m][cols]
    t_opt = Fraction(1) / dual_opt if dual_opt > 0 else Fraction(1)
    # Extract primal x from reduced costs of slack variables (cols R .. R+m-1)
    x_raw = [T[m][R + j] for j in range(m)]
    sx = sum(x_raw)
    x = [v / sx for v in x_raw] if sx > 0 else [Fraction(1, m)] * m
    # Extract dual y
    y = [Fraction(0)] * R
    for r in range(m):
        if basis[r] < R:
            y[basis[r]] = T[r][cols]
    return t_opt, x, y


def solve_hdl_minus_v_exact(n, out, inn, v):
    qks = enum_qks(n, out, inn)
    m = len(qks)
    A = []
    for u in range(n):
        if u == v:
            continue
        A.append([Fraction(0 if u in Q else 1) for Q in qks])
    for u in range(n):
        if u == v:
            continue
        row = []
        for Q in qks:
            nclosed = set(Q)
            for q in Q:
                nclosed |= out[q]
            row.append(Fraction(1 if u in nclosed else 0))
        A.append(row)
    row_v = []
    for Q in qks:
        nplus = set().union(*(out[q] for q in Q)) if Q else set()
        val = (Fraction(1, 2) if v in Q else Fraction(0)) + (Fraction(1) if v in nplus else Fraction(0))
        row_v.append(val)
    A.append(row_v)
    t_opt, x, _ = exact_simplex_max_min(A)
    dist = {qks[j]: x[j] for j in range(m) if x[j] > 0}
    return t_opt, dist


def substitute_vertex(nS, edgesS, v, nH, edgesH):
    """Build S[v <- H] on vertices 0..nS-2 (S - {v}) and nS-1..nS+nH-2 (H)."""
    # Map u in S\{v} to index
    s_map = {}
    idx = 0
    for u in range(nS):
        if u != v:
            s_map[u] = idx
            idx += 1
    h_off = nS - 1
    edges = []
    for a, b in edgesS:
        if a != v and b != v:
            edges.append((s_map[a], s_map[b]))
        elif a == v and b != v:
            for h in range(nH):
                edges.append((h_off + h, s_map[b]))
        elif a != v and b == v:
            for h in range(nH):
                edges.append((s_map[a], h_off + h))
    for a, b in edgesH:
        edges.append((h_off + a, h_off + b))
    return nS - 1 + nH, edges, s_map, h_off


# ---------------------------------------------------------------------------
# Suite 1: Independent Audit of Lane 192 (Thms 2.1, 2.2, 2.3, Lem 3.1)
# ---------------------------------------------------------------------------

def suite1_audit_l192():
    print("=== Suite 1: Independent Audit of Lane 192 (sc_7fb6be8bba4572526a89b5c164e0e1b970a78b69609a290828b753fb1a3041a2) ===")
    # 1.1 Theorem 2.1: Single-QK lift for StrongSim across edge cases
    # Base S = C3 with a digon (0->1, 1->2, 2->0, 1->0) so S has digons & StrongSim
    S_edges = [(0, 1), (1, 0), (1, 2), (2, 0)]
    S_out, S_inn = build_adj(3, S_edges)
    mu_S = {frozenset({0}): Fraction(1, 3), frozenset({1}): Fraction(1, 3), frozenset({2}): Fraction(1, 3)}
    check_strong_sim(3, S_out, mu_S)
    # Test diverse fibres H at v=1:
    fibres = [
        ("source+sink_path", 3, [(0, 1), (1, 2)]),          # has source 0 and sink 2
        ("disconnected", 4, [(0, 1), (2, 3), (3, 2)]),      # disconnected with source + digon
        ("digon_K2", 2, [(0, 1), (1, 0)]),                  # digon
        ("empty_I3", 3, []),                                # all sources/sinks
        ("C3_no_kernel", 3, [(0, 1), (1, 2), (2, 0)]),      # kernel-less
    ]
    for name, nH, edgesH in fibres:
        nD, edgesD, s_map, h_off = substitute_vertex(3, S_edges, 1, nH, edgesH)
        outD, _ = build_adj(nD, edgesD)
        outH, innH = build_adj(nH, edgesH)
        Q_M = chvatal_lovasz_qk(set(range(nH)), outH, innH)
        assert is_qk(nH, outH, Q_M)
        # Single-QK lift
        mu_D = {}
        for Qs, w in mu_S.items():
            lifted = set()
            for u in Qs:
                if u == 1:
                    lifted |= {h_off + h for h in Q_M}
                else:
                    lifted.add(s_map[u])
            fQ = frozenset(lifted)
            mu_D[fQ] = mu_D.get(fQ, Fraction(0)) + w
        check_strong_sim(nD, outD, mu_D)

    # Audit catch 1a: Initial-SCC module M in D = C3 => C3 has N^-(M) = empty => v_M is source in D/M
    # D/M has 4 vertices: v_M=0 -> {1,2,3}, C3 on {1,2,3}
    quot_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)]
    q_out, q_inn = build_adj(4, quot_edges)
    assert len(q_inn[0]) == 0, "v_M must be a source in D/M!"
    q_qks = enum_qks(4, q_out, q_inn)
    assert all(0 in Q for Q in q_qks), "Every QK of D/M contains source v_M, so StrongSim(D/M) fails!"

    # Audit catch 1b: Sink-attachment equivalence on D4 + (1 -> z)
    # In D4, 1 in Z0, N^-(1) = {0, 3}. StrongSim(D4 + (1 -> z)) requires Pr[1 in N^+[Q']] >= 1/2
    D4_edges = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 1)]
    D4z_edges = D4_edges + [(1, 4)]
    outD4z, innD4z = build_adj(5, D4z_edges)
    # Check exact StrongSim on D4+(1->z): {0} (cov 1) with 1/2, {2,4} (z=4 in Q) with 1/2
    mu_D4z = {frozenset({0}): Fraction(1, 2), frozenset({2, 4}): Fraction(1, 2)}
    check_strong_sim(5, outD4z, mu_D4z)
    print("  [PASS] Thm 2.1 Unconditional Modular Prime Reduction (5 edge-case fibres + 2 minimal-CE scope catches).")

    # 1.2 Theorem 2.2: Kernel-Fibre Modular Closure for JointStrongSim
    check_jss(3, S_out, mu_S)
    kernel_fibres = [
        ("I2", 2, [], {0, 1}),
        ("K2_digon", 2, [(0, 1), (1, 0)], {0}),
        ("K2_arc", 2, [(0, 1)], {0}),
        ("path_3", 3, [(0, 1), (1, 2)], {0, 2}),
        ("bipartite_C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], {0, 2}),
        ("disc_kernel", 4, [(0, 1), (2, 3), (3, 2)], {0, 2}),
    ]
    for name, nH, edgesH, KH in kernel_fibres:
        outH, _ = build_adj(nH, edgesH)
        assert is_out_kernel(nH, outH, KH)
        nD, edgesD, s_map, h_off = substitute_vertex(3, S_edges, 1, nH, edgesH)
        outD, _ = build_adj(nD, edgesD)
        mu_D = {}
        for Qs, w in mu_S.items():
            lifted = set()
            for u in Qs:
                if u == 1:
                    lifted |= {h_off + h for h in KH}
                else:
                    lifted.add(s_map[u])
            fQ = frozenset(lifted)
            mu_D[fQ] = mu_D.get(fQ, Fraction(0)) + w
        check_jss(nD, outD, mu_D)
    print("  [PASS] Thm 2.2 Kernel-Fibre Modular Closure for JSS (6 kernel fibres incl. all |M|=2, sources, digons, disc).")

    # 1.3 Theorem 2.3: HDLottery_{-v}(S) + JSS(H) => JSS(S[v <- H]) & T_{2k+1} projection coefficient (k+1)/(2k+1)
    outD4, innD4 = build_adj(4, D4_edges)
    t_D4_2, mu_D4_2 = solve_hdl_minus_v_exact(4, outD4, innD4, 2)
    assert t_D4_2 == Fraction(1, 2)
    check_hdl_minus_v(4, outD4, 2, mu_D4_2)
    # Substitute P7 (regular all-king tournament on 7 vertices) at v=2 in D4
    P7_edges = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    outP7, _ = build_adj(7, P7_edges)
    mu_P7 = {frozenset({i}): Fraction(1, 7) for i in range(7)}
    check_jss(7, outP7, mu_P7)
    nDP7, edgesDP7, s_map, h_off = substitute_vertex(4, D4_edges, 2, 7, P7_edges)
    outDP7, _ = build_adj(nDP7, edgesDP7)
    # Product lift
    mu_DP7 = {}
    for Qs, ws in mu_D4_2.items():
        if 2 not in Qs:
            fQ = frozenset(s_map[u] for u in Qs)
            mu_DP7[fQ] = mu_DP7.get(fQ, Fraction(0)) + ws
        else:
            base_part = {s_map[u] for u in Qs if u != 2}
            for Qh, wh in mu_P7.items():
                fQ = frozenset(base_part | {h_off + h for h in Qh})
                mu_DP7[fQ] = mu_DP7.get(fQ, Fraction(0)) + ws * wh
    check_jss(nDP7, outDP7, mu_DP7)
    # Check exact projection coefficient (k+1)/(2k+1) for T_3 = C_3 (2/3) and T_7 = P_7 (4/7)
    for k in (1, 3):
        m_t = 2 * k + 1
        # Circulant regular all-king tournament C_{2k+1}(1..k)
        T_edges = [(i, (i + d) % m_t) for i in range(m_t) for d in range(1, k + 1)]
        outT, _ = build_adj(m_t, T_edges)
        for h in range(m_t):
            assert len(outT[h]) == k
            assert is_qk(m_t, outT, {h})
        # Average closed out-neighborhood size per vertex = (k+1)/(2k+1)
        avg_cov = Fraction(sum(1 + len(outT[h]) for h in range(m_t)), m_t * m_t)
        assert avg_cov == Fraction(k + 1, 2 * k + 1)
    print("  [PASS] Thm 2.3 HDLottery_{-v}(S) Composition (D4[2 <- P7] exact JSS) & T_{2k+1} projection bound (k+1)/(2k+1).")

    # 1.4 Lemma 3.1: Oriented Kernel 2-Step Source-Free Lemma
    rng = random.Random(194)
    checked_lem31 = 0
    for _ in range(250):
        n = rng.randint(4, 11)
        k = rng.randint(2, min(5, n - 2))
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for v in range(k, n):
            u = rng.randrange(k)
            out[u].add(v); inn[v].add(u)
        ok = True
        for u in range(k):
            cands = [v for v in range(k, n) if v not in out[u]]
            if not cands:
                ok = False; break
            v = rng.choice(cands)
            out[v].add(u); inn[u].add(v)
        if not ok:
            continue
        for u in range(k):
            for v in range(k, n):
                if v not in out[u] and u not in out[v] and rng.random() < 0.35:
                    if rng.randrange(2):
                        out[u].add(v); inn[v].add(u)
                    else:
                        out[v].add(u); inn[u].add(v)
        for u in range(k, n):
            for v in range(u + 1, n):
                if rng.random() < 0.4:
                    if rng.randrange(2):
                        out[u].add(v); inn[v].add(u)
                    else:
                        out[v].add(u); inn[u].add(v)
        if not is_source_free(n, inn) or not is_oriented(n, out) or not is_out_kernel(n, out, set(range(k))):
            continue
        # Verify D^(2)[K] is source-free
        for u in range(k):
            preds = [x for x in range(k) if x != u and any(u in out[w] for w in out[x])]
            assert len(preds) >= 1
        checked_lem31 += 1
    assert checked_lem31 >= 200
    print(f"  [PASS] Lem 3.1 Oriented Kernel D^(2)[K] Source-Free Lemma ({checked_lem31} oriented SF kernel-bearing digraphs).")


# ---------------------------------------------------------------------------
# Suite 2: HDLottery_{-v}(S) Exact Benchmarks & New Theorems
# ---------------------------------------------------------------------------

def suite2_hdl_minus_v():
    print("\n=== Suite 2: HDLottery_{-v}(S) Exact Benchmarks & New Theorems ===")
    # 2.1 Benchmarks: D4, T4+(2->z), P7, DMK(P7)
    D4_edges = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 1)]
    outD4, innD4 = build_adj(4, D4_edges)
    d4_vals = []
    for v in range(4):
        t, dist = solve_hdl_minus_v_exact(4, outD4, innD4, v)
        check_hdl_minus_v(4, outD4, v, dist)
        d4_vals.append(t)
    assert d4_vals == [Fraction(1, 2)] * 4

    T4z_edges = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (3, 2), (2, 4)]
    outT4z, innT4z = build_adj(5, T4z_edges)
    t4z_vals = []
    for v in range(5):
        t, dist = solve_hdl_minus_v_exact(5, outT4z, innT4z, v)
        check_hdl_minus_v(5, outT4z, v, dist)
        t4z_vals.append(t)
    assert t4z_vals == [Fraction(3, 5), Fraction(3, 5), Fraction(3, 5), Fraction(2, 3), Fraction(2, 3)]

    # P7: uniform on singletons gives 1/2*(1/7) + 3/7 = 1/2 at EVERY vertex!
    P7_edges = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    outP7, _ = build_adj(7, P7_edges)
    mu_P7 = {frozenset({i}): Fraction(1, 7) for i in range(7)}
    for v in range(7):
        check_hdl_minus_v(7, outP7, v, mu_P7)

    # DMK(P7): 14 vertices: H = P7 on {0..6}, K = {7..13}, digon i <-> 7+i for each i in 0..6
    # Exact HDLottery_{-v} for all v in 0..13!
    DMK_edges = list(P7_edges) + [(i, 7 + i) for i in range(7)] + [(7 + i, i) for i in range(7)]
    outDMK, _ = build_adj(14, DMK_edges)
    assert is_out_kernel(14, outDMK, set(range(7, 14)))
    # For v in 0..6 (H-vertex):
    #   Take Q_i = {i} u {7+j : j not in N^+_{P7}[i]} (7 QKs, each has |Q_i cap H|=1, |Q_i cap K|=3).
    #   Uniform over Q_0..Q_6 gives:
    #     - for u in H: Pr[u in Q]=1/7, Pr[u in N^+(Q)] = 3/7 (from H) + 3/7 (from K! wait: if u not in N^+[i], 7+u in Q_i => 7+u -> u!)
    #       Actually for u in H: u in Q_i (1/7), i->u in P7 (3/7), or 7+u in Q_i (3/7) => u in N^+(Q_i) for ALL 6 other i!
    #       So Pr[u in N^+(Q)] = 6/7!! Thus 1/2*(1/7) + 6/7 = 13/14 >= 1/2!
    #     - for k = 7+u in K: Pr[k in Q] = 3/7 <= 1/2, Pr[k in N^+(Q)] = 1/7 (from u in Q_u),
    #       so Pr[k in N^+[Q]] = 4/7 >= 1/2!
    #   WAIT: at k = 7+u in K, 1/2*(3/7) + 1/7 = 5/14 < 1/2!
    #   For HDLottery_{-k} at k = 7+u: put weight 1/2 on K = {7..13} (so k in K!), and 1/2 on Q_i?
    #   Better: put weight 1 on Q_K(u)? No, for k = 7+u:
    #   Take 1/7 on each Q_i for i in N^+[u] (4 QKs, where k not in Q_i, and u in Q_u gives k in N^+(Q_u)),
    #   and for i not in N^+[u] (3 QKs, where k in Q_i), shift weight!
    #   Specifically: weight 1/2 on K_u = {7+u} u {i : ...}? Even simpler:
    #   Mix mu_1 = uniform on {Q_i : i not in N^+[u]} (3 QKs, ALL contain k=7+u!) with weight 1/2?
    #   Wait: in mu_K = (1/2) delta_K + (1/2) delta_{Q_u} has Pr[7+j in Q] = 1 for j not in N^+[u]!
    #   Instead: for k = 7+u, use:
    #     - weight 1/2 on Q_u (which has u in Q_u => u -> 7+u, so Pr[k in N^+(Q)] >= 1/2!!),
    #     - weight 1/2 * (1/6) on each Q_j (j != u)? Let's check exact weights!
    Q_dmk = []
    for i in range(7):
        nclosed_i = {i} | outP7[i]
        Qi = frozenset({i} | {7 + j for j in range(7) if j not in nclosed_i})
        assert is_qk(14, outDMK, Qi)
        Q_dmk.append(Qi)
    mu_dmk_unif = {Qi: Fraction(1, 7) for Qi in Q_dmk}
    check_jss(14, outDMK, mu_dmk_unif)
    # For v in H (0..6): uniform Q_dmk ALREADY satisfies HDLottery_{-v} (in fact 13/14 >= 1/2)!
    for v in range(7):
        check_hdl_minus_v(14, outDMK, v, mu_dmk_unif)
    # For v = 7+u in K: weight 1/2 on Q_u, and weight 1/12 on each Q_j (j != u) -> check!
    # Wait: for j not in N^+[u], 7+j is in Q_u (weight 1/2) AND in 2 other Q_i (weight 2/12) => 4/6 > 1/2!
    # Instead, take Q_u' = {u} (Wait: {u} alone is NOT a QK of DMK(P7), needs 7+j for j not in N^+[u]).
    # Wait: {u} u {7+j : j not in N^+[u]} has 7+j for 3 vertices j.
    # Use weight 1/2 on Q_u, and weight 1/2 on K' = {7+j : j in N^+[u]} u {?} — No!
    # What QKs of DMK(P7) contain u? Just Q_u (or supersets).
    # What QKs of DMK(P7) do NOT contain 7+j for j not in N^+[u]?
    # For each j in N^+[u] \ {u} (3 vertices), Q_j contains 7+u? No, u -> j => j not-> u => 7+u in Q_j!
    # Wait: for i in N^-(u) (3 vertices: i -> u), u in N^+[i] => 7+u NOT in Q_i!
    # Check: Q_u has u -> 7+u (so 7+u in N^+(Q_u), coeff 1!), and 3 vertices 7+j (j in N^-(u)) are in Q_u!
    # For each of the 3 vertices w in N^+(u): 7+w is NOT in Q_u, and Q_w contains 7+u (coeff 1/2 at 7+u!)!
    # Mix: weight 1/3 on Q_u, and weight 2/9 on each Q_w (w in N^+(u))!
    # Check at v = 7+u: Pr[v in N^+(Q)] = 1/3 (from Q_u), Pr[v in Q] = 3 * 2/9 = 2/3 (from Q_w)!
    #   => 1/2 * (2/3) + 1/3 = 2/3 >= 1/2!!
    # Check at every 7+x (x != u):
    #   - If x in N^+(u): 7+x not in Q_u; among w in N^+(u) (a C3!), x is in N^+[w] for 2 of 3 w, so 7+x in Q_w for 1 of 3 w!
    #     Pr[7+x in Q] = 2/9 <= 1/2! Wait: Pr[7+x in N^+[Q]] = 2/9 (from 7+x in Q) + 2/9 (from x in Q_x) = 4/9 < 1/2!
    #   - Mix with 1/6 on Q_u + 1/6 on each Q_w? No, let's check exact weights:
    #     Let a on Q_u, b on each Q_w (w in N^+(u)), c on each Q_y (y in N^-(u)): a + 3b + 3c = 1.
    #     At 7+u: a * 1 + 3b * (1/2) >= 1/2.
    #     At 7+w (w in N^+(u)): in Q_w' for 1 of 3 w' in N^+(u) and 2 of 3 y in N^-(u) (since P7 is regular!):
    #       Pr[7+w in Q] = b + 2c <= 1/2; Pr[7+w in N^+[Q]] = b + (b + 2c) = 2b + 2c >= 1/2.
    #     At 7+y (y in N^-(u)): in Q_u (a), in 1 of 3 w in N^+(u)? Wait: in P7, N^+(u) has 1 arc to each y in N^-(u) (no, 2 arcs!).
    #     Take a = 1/4, b = 1/6, c = 1/12 => a + 3b + 3c = 1/4 + 1/2 + 1/4 = 1!
    #     At 7+u: a + (3/2)b = 1/4 + 1/4 = 1/2!
    #     At 7+w: Pr[in] = b + 2c = 1/3 <= 1/2; Pr[cov] = 2b + 2c = 1/2 >= 1/2!
    #     At 7+y: Pr[in] = a + b + c = 1/2 <= 1/2; Pr[cov] = a + b + 2c = 7/12 >= 1/2!
    for u in range(7):
        v = 7 + u
        nu_plus = outP7[u]
        nu_minus = {y for y in range(7) if u in outP7[y]}
        mu_v = {Q_dmk[u]: Fraction(1, 4)}
        for w in nu_plus:
            mu_v[Q_dmk[w]] = Fraction(1, 6)
        for y in nu_minus:
            mu_v[Q_dmk[y]] = Fraction(1, 12)
        check_hdl_minus_v(14, outDMK, v, mu_v)

    # 2.2 New Theorems: Z0-Vertex Equivalence, |K|=1 Universal Out-Dominator, Bipartite => HDLottery
    # Z0-Vertex Equivalence on D4 at v=1 (1 in Z0(D4)):
    qks_D4 = enum_qks(4, outD4, innD4)
    assert all(1 not in Q for Q in qks_D4)
    # Any JSS dist on D4 (e.g. 1/2 {0} + 1/2 {2}) automatically witnesses HDLottery_{-1}(D4)!
    mu_D4_jss = {frozenset({0}): Fraction(1, 2), frozenset({2}): Fraction(1, 2)}
    check_jss(4, outD4, mu_D4_jss)
    check_hdl_minus_v(4, outD4, 1, mu_D4_jss)

    # Universal Out-Dominator (|K|=1): v=0 dominates {1,2,3}, digon 1->0 so source-free
    K1_edges = [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 3), (3, 1)]
    outK1, _ = build_adj(4, K1_edges)
    assert is_out_kernel(4, outK1, {0})
    check_hdl_minus_v(4, outK1, 0, {frozenset({0}): Fraction(1)})
    for u in (1, 2, 3):
        check_hdl_minus_v(4, outK1, u, {frozenset({0}): Fraction(1, 2), frozenset({1}): Fraction(1, 2)})

    # Bipartite source-free => 2-OKP => full HDLottery(S)
    bip_edges = [(0, 3), (1, 4), (2, 5), (3, 1), (4, 2), (5, 0), (0, 4), (3, 0)]
    outBip, innBip = build_adj(6, bip_edges)
    assert is_source_free(6, innBip)
    assert is_out_kernel(6, outBip, {0, 1, 2}) and is_out_kernel(6, outBip, {3, 4, 5})
    mu_bip = {frozenset({0, 1, 2}): Fraction(1, 2), frozenset({3, 4, 5}): Fraction(1, 2)}
    for v in range(6):
        check_hdl_minus_v(6, outBip, v, mu_bip)

    print("  [PASS] Benchmarks (D4, T4+(2->z), P7, DMK(P7) all 14v) & Z0 / |K|=1 / Bipartite theorems (exact Fraction).")


# ---------------------------------------------------------------------------
# Suite 3: Out-Star Chvatal-Lovasz Lemma & Universal |K| <= 2 Kernel Theorem
# ---------------------------------------------------------------------------

def out_star_qk(n, out, inn, a1, B):
    """Constructive proof of Theorem 3.1 (Out-Star Chvatal-Lovasz Lemma)."""
    assert B.issubset(out[a1])
    for b in B:
        assert not (out[b] & B), "B must be independent"
    M = {a1} | out[a1] | set().union(*(out[b] for b in B)) if B else ({a1} | out[a1])
    rem = set(range(n)) - M
    Qp = chvatal_lovasz_qk(rem, out, inn)
    if not (Qp & inn[a1]):
        Q = Qp | {a1}
    else:
        B0 = {b for b in B if not (Qp & inn[b])}
        Q = Qp | B0
    assert is_qk(n, out, Q)
    avoid = (M - {a1} - B)
    assert not (Q & avoid)
    return Q


def construct_disjoint_qk_k2(n, out, inn, k1, k2):
    """Constructive proof of Theorem 3.2 (Universal |K|=2 Disjoint QK Theorem, digons allowed)."""
    A1, A2 = inn[k1], inn[k2]
    assert A1 and A2
    common = A1 & A2
    if common:
        a = min(common)
        Q2 = out_star_qk(n, out, inn, a, set())
        assert k1 not in Q2 and k2 not in Q2
        return Q2, "Case0"
    for a1 in sorted(A1):
        for a2 in sorted(A2):
            if a2 not in out[a1] and a1 not in out[a2]:
                Q2 = {a1, a2}
                assert is_qk(n, out, Q2) and k1 not in Q2 and k2 not in Q2
                return Q2, "Case1"
    a1, a2 = min(A1), min(A2)
    if a2 in out[a1]:
        Q2 = out_star_qk(n, out, inn, a1, {a2})
    else:
        assert a1 in out[a2]
        Q2 = out_star_qk(n, out, inn, a2, {a1})
    assert k1 not in Q2 and k2 not in Q2
    return Q2, "Case2"


def suite3_outstar_and_k2():
    print("\n=== Suite 3: Out-Star Chvatal-Lovasz Lemma & Universal |K| <= 2 Kernel Theorem ===")
    rng = random.Random(2026)

    # 3.1 Verify Out-Star Chvatal-Lovasz Lemma on 200 random digraphs (oriented + digons)
    star_ok = 0
    for it in range(200):
        n = rng.randint(5, 11)
        digons = (it % 2 == 1)
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if digons:
                    if rng.random() < 0.35:
                        out[u].add(v); inn[v].add(u)
                    if rng.random() < 0.35:
                        out[v].add(u); inn[u].add(v)
                else:
                    if rng.random() < 0.5:
                        if rng.randrange(2):
                            out[u].add(v); inn[v].add(u)
                        else:
                            out[v].add(u); inn[u].add(v)
        a1 = rng.randrange(n)
        # Greedily pick an independent subset B of out[a1]
        B = set()
        for b in sorted(out[a1]):
            if not (out[b] & B) and not (inn[b] & B):
                B.add(b)
        out_star_qk(n, out, inn, a1, B)
        star_ok += 1
    print(f"  [PASS] Thm 3.1 Out-Star Chvatal-Lovasz Lemma ({star_ok}/200 random digraphs incl. digons/sinks/non-SC).")

    # 3.2 Verify Universal |K|=2 Kernel Theorem (disjoint QK + Strong P + JSS + oriented HDLottery_{-v})
    case_counts = {"Case0": 0, "Case1": 0, "Case2": 0}
    ori_hdl_all_v = 0
    for it in range(600):
        n = rng.randint(4, 11)
        digons = (it % 2 == 1)
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for v in range(2, n):
            c = rng.randrange(3)
            if c in (0, 2):
                out[0].add(v); inn[v].add(0)
            if c in (1, 2):
                out[1].add(v); inn[v].add(1)
        ok = True
        for u in (0, 1):
            cands = [v for v in range(2, n) if digons or v not in out[u]]
            if not cands:
                ok = False; break
            v = rng.choice(cands)
            out[v].add(u); inn[u].add(v)
        if not ok:
            continue
        for u in (0, 1):
            for v in range(2, n):
                if rng.random() < 0.25 and (digons or u not in out[v]):
                    out[u].add(v); inn[v].add(u)
                if rng.random() < 0.25 and (digons or v not in out[u]):
                    out[v].add(u); inn[u].add(v)
        for u in range(2, n):
            for v in range(u + 1, n):
                if digons:
                    if rng.random() < 0.3:
                        out[u].add(v); inn[v].add(u)
                    if rng.random() < 0.3:
                        out[v].add(u); inn[u].add(v)
                else:
                    if rng.random() < 0.5:
                        if rng.randrange(2):
                            out[u].add(v); inn[v].add(u)
                        else:
                            out[v].add(u); inn[u].add(v)
        if not is_source_free(n, inn) or not is_out_kernel(n, out, {0, 1}):
            continue
        Q2, cname = construct_disjoint_qk_k2(n, out, inn, 0, 1)
        case_counts[cname] += 1
        mu_jss = {frozenset({0, 1}): Fraction(1, 2), frozenset(Q2): Fraction(1, 2)}
        check_jss(n, out, mu_jss)
        for v in range(2, n):
            check_hdl_minus_v(n, out, v, mu_jss)
        if not digons:
            for k_me, k_other in [(0, 1), (1, 0)]:
                w = next(w for w in out[k_me] if k_other in out[w])
                Qstar = out_star_qk(n, out, inn, k_me, {w})
                mu_k = {frozenset({0, 1}): Fraction(1, 2), frozenset(Qstar): Fraction(1, 2)}
                check_hdl_minus_v(n, out, k_me, mu_k)
            ori_hdl_all_v += 1
    print(f"  [PASS] Thm 3.2 Universal |K|<=2 Kernel Theorem: cases={case_counts}, oriented all-v HDLottery_{{-v}}={ori_hdl_all_v}.")

    # 3.3 Sharpness at |K|=3: 10-vertex oriented source-free digraph with 0 QKs disjoint from K
    edges_k3 = [
        (0, 5), (0, 7), (1, 6), (1, 9), (2, 3), (2, 4), (2, 8),
        (3, 1), (3, 6), (3, 8), (3, 9), (4, 1), (4, 6), (4, 9),
        (5, 3), (6, 5), (6, 7), (7, 2), (7, 3), (7, 4),
        (8, 5), (8, 6), (9, 0), (9, 5), (9, 6), (9, 7),
    ]
    out3, inn3 = build_adj(10, edges_k3)
    assert is_source_free(10, inn3) and is_oriented(10, out3) and is_out_kernel(10, out3, {0, 1, 2})
    qks3 = enum_qks(10, out3, inn3)
    assert len(qks3) == 13
    assert sum(1 for Q in qks3 if not (Q & {0, 1, 2})) == 0
    # Verify kernel-splitting disjoint QK pair Q1 = {0,1,8}, Q2 = {2,9} => Strong P & JSS
    Q1, Q2 = frozenset({0, 1, 8}), frozenset({2, 9})
    assert Q1 in qks3 and Q2 in qks3 and not (Q1 & Q2) and {0, 1, 2}.issubset(Q1 | Q2)
    check_jss(10, out3, {Q1: Fraction(1, 2), Q2: Fraction(1, 2)})
    print("  [PASS] |K|=3 Sharpness Witness (n=10, oriented SF, 13 QKs, 0 disjoint from K, kernel-splitting pair {0,1,8} & {2,9} => Strong P & JSS).")


if __name__ == "__main__":
    suite1_audit_l192()
    suite2_hdl_minus_v()
    suite3_outstar_and_k2()
    print("\nALL 3 SUITES PASSED (100% exact integer/Fraction verification).")
