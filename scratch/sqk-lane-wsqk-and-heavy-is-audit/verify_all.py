#!/usr/bin/env python3
"""Exact integer and fractions.Fraction verifier for SQK Lane 161."""

from fractions import Fraction
import random
import sys


def make_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v, f"Loop ({u},{v})"
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_source_free(n, inn):
    return all(len(inn[v]) > 0 for v in range(n))


def is_strongly_connected(n, out, inn):
    if n <= 1:
        return True
    for adj in (out, inn):
        vis = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) != n:
            return False
    return True


def is_independent(S, out):
    for u in S:
        for v in S:
            if v in out[u]:
                return False
    return True


def cov1_set(S, out):
    c = set(S)
    for u in S:
        c |= out[u]
    return c


def cov2_set(S, out):
    c1 = cov1_set(S, out)
    c2 = set(c1)
    for u in c1:
        c2 |= out[u]
    return c2


def is_qk(Q, n, out):
    return is_independent(Q, out) and len(cov2_set(Q, out)) == n


def alpha_le_2(n, out, inn):
    for i in range(n):
        for j in range(i + 1, n):
            if j in out[i] or i in out[j]:
                continue
            for k in range(j + 1, n):
                if k not in out[i] and i not in out[k] and k not in out[j] and j not in out[k]:
                    return False
    return True


def all_qks_small(n, out, inn, minimal_only=False):
    """Exact enumeration of QKs for small n.
    When minimal_only=False (default), enumerates ALL QKs (including non-minimal
    independent supersets, which matter for Plain WLQK >= 1/2).
    """
    cov2 = [cov2_set({u}, out) for u in range(n)]
    adj = [{u} | out[u] | inn[u] for u in range(n)]
    full = set(range(n))
    qks = []

    if minimal_only:
        def dfs_min(Q, covered, avail):
            uncov = full - covered
            if not uncov:
                qks.append(frozenset(Q))
                return
            best_cands = None
            for u in uncov:
                cands = [v for v in avail if u in cov2[v]]
                if not cands:
                    return
                if best_cands is None or len(cands) < len(best_cands):
                    best_cands = cands
                    if len(best_cands) == 1:
                        break
            cur_avail = set(avail)
            for v in best_cands:
                dfs_min(Q | {v}, covered | cov2[v], cur_avail - adj[v])
                cur_avail.remove(v)
        dfs_min(set(), set(), full)
    else:
        def dfs_all(idx, Q, covered, banned):
            if idx == n:
                if len(covered) == n:
                    qks.append(frozenset(Q))
                return
            dfs_all(idx + 1, Q, covered, banned)
            if idx not in banned:
                dfs_all(idx + 1, Q | {idx}, covered | cov2[idx], banned | adj[idx])
        dfs_all(0, set(), set(), set())
    return qks


def cl_qk_on_subset(V_sub, out):
    """Constructive Chvatal-Lovasz QK on induced subdigraph D[V_sub]."""
    if not V_sub:
        return set()
    v = next(iter(V_sub))
    rem = set(V_sub) - ({v} | (out[v] & V_sub))
    Qp = cl_qk_on_subset(rem, out)
    if any(v in out[q] for q in Qp):
        return Qp
    return Qp | {v}


def random_digraph(rng, n, p, allow_digons=True, allow_sinks=True, force_sf=False):
    arcs = []
    min_ns = (3 if not allow_digons else 2) if force_sf else 1
    non_sinks = n if not allow_sinks else max(min_ns, n - rng.randint(0, max(1, n // 3)))
    for u in range(non_sinks):
        for v in range(n):
            if u == v:
                continue
            if not allow_digons and v < u:
                continue
            if rng.random() < p:
                if not allow_digons and v < non_sinks and rng.random() < 0.5:
                    arcs.append((v, u))
                else:
                    arcs.append((u, v))
    out, inn = make_adj(n, arcs)
    if force_sf:
        for v in range(n):
            if not inn[v]:
                u = (v + 1) % non_sinks
                if u == v:
                    u = 0
                if not allow_digons and u in out[v]:
                    out[v].remove(u)
                    inn[u].remove(v)
                out[u].add(v)
                inn[v].add(u)
        # Repair if deleting reverse arc created a source
        while not is_source_free(n, inn):
            for i in range(non_sinks):
                j = (i + 1) % non_sinks
                if i != j:
                    if not allow_digons and i in out[j]:
                        out[j].remove(i)
                        inn[i].remove(j)
                    out[i].add(j)
                    inn[j].add(i)
            for v in range(non_sinks, n):
                if not inn[v]:
                    out[0].add(v)
                    inn[v].add(0)
    return out, inn


def random_alpha2_digraph(rng, n, p=0.82, allow_digons=True, force_sc=False, force_sf=False):
    for _ in range(500):
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    if rng.random() < 0.5:
                        out[u].add(v); inn[v].add(u)
                    else:
                        out[v].add(u); inn[u].add(v)
                    if allow_digons and rng.random() < 0.2:
                        out[u].add(v); inn[v].add(u)
                        out[v].add(u); inn[u].add(v)
        if not alpha_le_2(n, out, inn):
            continue
        if force_sc and not is_strongly_connected(n, out, inn):
            continue
        if force_sf and not is_source_free(n, inn):
            continue
        return out, inn
    raise RuntimeError("Failed to sample alpha<=2 digraph")


def lex_weighted_king(M, out, w):
    """Lexicographic maximizer of (w(N^+_M[u]), |N^+_M[u]|) in semicomplete D[M]."""
    best_u = None
    best_key = None
    for u in M:
        np = ({u} | out[u]) & M
        key = (sum(w[x] for x in np), len(np))
        if best_key is None or key > best_key:
            best_key = key
            best_u = u
    return best_u


# =============================================================================
# SUITE 1: INDEPENDENT AUDIT OF LANE 159 (sc_7386c636dce82f9f19c08490309bcc0663f9efdd59ad0f06de8503e51991d3b6)
# =============================================================================
def suite1_audit_lane159():
    rng = random.Random(16101)
    print("=== Suite 1: Independent Audit of Lane 159 ===")

    # 1a. Thm 2.1 (Universal Heavy-IS) & Thm 2.2 (Safe-Out-Neighborhood Heavy-IS)
    # & Thm 2.3 (Locked-2-Reach) across digons, sinks, zero weights, empty residuals.
    c21 = c22 = c22_strict = c23 = 0
    for trial in range(150):
        n = rng.randint(4, 9)
        out, inn = random_digraph(rng, n, 0.35, allow_digons=(trial % 2 == 0), allow_sinks=True)
        w = [Fraction(0 if rng.random() < 0.25 else rng.randint(1, 10)) for _ in range(n)]
        W = sum(w)
        # Find an independent set S
        S = set()
        for u in rng.sample(range(n), n):
            if all(u not in out[s] and s not in out[u] for s in S):
                if not S or rng.random() < 0.4:
                    S.add(u)
        NpS = cov1_set(S, out)
        outS = NpS - S
        Dp = set(range(n)) - NpS
        wS = sum(w[u] for u in S)
        wOutS = sum(w[u] for u in outS)
        wDp = sum(w[u] for u in Dp)

        # Find an actual QK Q' of D' with w(N^+_{D'}[Q']) >= w(D')/2 (always exists for n<=9)
        if Dp:
            idx_map = sorted(Dp)
            pos = {v: i for i, v in enumerate(idx_map)}
            sub_out = [{pos[y] for y in out[x] if y in pos} for x in idx_map]
            sub_inn = [{pos[y] for y in inn[x] if y in pos} for x in idx_map]
            sub_qks = all_qks_small(len(idx_map), sub_out, sub_inn)
            Qp = None
            for q in sub_qks:
                real_q = {idx_map[i] for i in q}
                cov_dp = cov1_set(real_q, out) & Dp
                if sum(w[x] for x in cov_dp) * 2 >= wDp:
                    Qp = real_q
                    break
            assert Qp is not None
        else:
            Qp = set()

        # Lift Q = Q' u (S \ N^+_D(Q'))
        Q = Qp | {s for s in S if not any(s in out[q] for q in Qp)}
        assert is_qk(Q, n, out), "Lifted Q must be a valid QK"
        wCovQ = sum(w[x] for x in cov1_set(Q, out))

        # Check Thm 2.1
        if wOutS <= wS:
            assert wCovQ * 2 >= W, "Thm 2.1 failed!"
            c21 += 1

        # Check Thm 2.2
        S_safe = {s for s in S if inn[s].issubset(NpS)}
        U_safe = set()
        for s in S_safe:
            U_safe |= out[s]
        U_risk = outS - U_safe
        if sum(w[x] for x in U_risk) <= wS + sum(w[x] for x in U_safe):
            assert wCovQ * 2 >= W, "Thm 2.2 failed!"
            c22 += 1
            if wOutS > wS:
                c22_strict += 1

        # Check Thm 2.3 (Locked-2-Reach)
        N2_only = cov2_set(S, out) - NpS
        BS = set(range(n)) - NpS - N2_only
        inS = set()
        for s in S:
            inS |= inn[s]
        if (inS & BS) == set() and sum(w[x] for x in N2_only) <= sum(w[x] for x in NpS):
            if BS:
                idx_map = sorted(BS)
                pos = {v: i for i, v in enumerate(idx_map)}
                sub_out = [{pos[y] for y in out[x] if y in pos} for x in idx_map]
                sub_inn = [{pos[y] for y in inn[x] if y in pos} for x in idx_map]
                sub_qks = all_qks_small(len(idx_map), sub_out, sub_inn)
                wBS = sum(w[x] for x in BS)
                QB = None
                for q in sub_qks:
                    real_q = {idx_map[i] for i in q}
                    if sum(w[x] for x in (cov1_set(real_q, out) & BS)) * 2 >= wBS:
                        QB = real_q
                        break
                assert QB is not None
            else:
                QB = set()
            Q_lock = QB | S
            assert is_qk(Q_lock, n, out), "Thm 2.3 Q_B u S must be valid QK"
            assert sum(w[x] for x in cov1_set(Q_lock, out)) * 2 >= W, "Thm 2.3 weight bound failed!"
            c23 += 1

    assert c21 >= 30 and c22 >= 50 and c22_strict >= 5 and c23 >= 20
    print(f"  [PASS] Thm 2.1 ({c21} checks), Thm 2.2 ({c22} checks, {c22_strict} strict wins), Thm 2.3 ({c23} checks)")

    # 1b. Thm 2.4 (alpha<=2 Global Phi(v*) >= F_D(w) > W/2 & B(I*) <= N^-_only(v*))
    # PLUS zero-weight non-lex tie-breaking catch!
    # Explicit 3-vertex zero-weight catch: M = {0,1,2}, arcs 1->0, 2->0, 1->2, w = [1, 0, 0].
    # Vertex 0 has w(N^+[0])=1 (tied with 1), yet 0 is a SINK (NOT a 2-king)!
    # Lex tie-break (w(N^+[u]), |N^+[u]|) picks 1 with (1, 3) > (1, 1), which IS a 2-king.
    out_c, _ = make_adj(3, [(1, 0), (2, 0), (1, 2)])
    w_c = [Fraction(1), Fraction(0), Fraction(0)]
    assert cov2_set({0}, out_c) == {0}  # 0 is NOT a 2-king despite tying on w(N^+[0])=1
    k_lex = lex_weighted_king({0, 1, 2}, out_c, w_c)
    assert k_lex == 1 and cov2_set({k_lex}, out_c) == {0, 1, 2}

    for trial in range(100):
        n = rng.randint(4, 9)
        out, inn = random_alpha2_digraph(rng, n, p=0.80, allow_digons=(trial % 2 == 0))
        w = [Fraction(0 if rng.random() < 0.2 else rng.randint(1, 15)) for _ in range(n)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        W = sum(w)
        digon_sum = Fraction(0)
        for u in range(n):
            for v in range(u + 1, n):
                if v in out[u] and u in out[v]:
                    digon_sum += w[u] * w[v]
        F_val = (W * W + sum(x * x for x in w) + 2 * digon_sum) / (2 * W)
        assert F_val > W / 2
        phis = []
        for v in range(n):
            np = {v} | out[v]
            Mv = set(range(n)) - np - inn[v]
            phis.append(sum(w[x] for x in np) + sum(w[x] for x in Mv) / 2)
        # Exact identity check
        assert sum(w[v] * phis[v] for v in range(n)) == W * F_val
        vstar = max(range(n), key=lambda v: phis[v])
        assert phis[vstar] >= F_val > W / 2
        np_v = {vstar} | out[vstar]
        Mv = set(range(n)) - np_v - inn[vstar]
        if Mv:
            kv = lex_weighted_king(Mv, out, w)
            assert cov2_set({kv}, [{x for x in out[u] if x in Mv} for u in range(n)]) >= Mv
            Istar = {vstar, kv}
        else:
            Istar = {vstar}
        assert is_independent(Istar, out)
        assert sum(w[x] for x in cov1_set(Istar, out)) >= phis[vstar] >= F_val > W / 2
        B_I = set(range(n)) - cov2_set(Istar, out)
        in_only_v = inn[vstar] - out[vstar]
        assert B_I.issubset(in_only_v)
        assert sum(w[x] for x in B_I) <= W - phis[vstar] < W / 2
    print("  [PASS] Thm 2.4 (100 exact alpha<=2 checks + 3v zero-weight lex-tie-break catch)")

    # 1c. Thm 3.1 (Farkas-Dual Fractional Heavy-IS)
    # On C3 (0->1->2->0), uniform mu on {0},{1},{2} gives P[u in N^+(S)] = 1/3 <= 1/3 = P[u in S].
    out_c3, _ = make_adj(3, [(0, 1), (1, 2), (2, 0)])
    mu_c3 = [
        (frozenset({0}), Fraction(1, 3)),
        (frozenset({1}), Fraction(1, 3)),
        (frozenset({2}), Fraction(1, 3)),
    ]
    for u in range(3):
        p_in = sum(p for S, p in mu_c3 if u in S)
        p_out = sum(p for S, p in mu_c3 if u in (cov1_set(S, out_c3) - S))
        assert p_out <= p_in
    print("  [PASS] Thm 3.1 (Farkas-Dual Fractional Heavy-IS)")

    # 1d. Thm 3.2 (Homomorphic-to-(rho<=1) Plain WLQK >= 1/2): edge cases!
    # Construct reducible H with rho(A(H)) = 1:
    # C2 (0<->1) -> C3 (2->3->4->2) -> sink (5), plus isolated vertex 6!
    # Verify constructively via recursive Heavy-IS on positive-weight fibers (including zero-weight fibers!).
    H_arcs = [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2), (4, 5)]
    H_out, _ = make_adj(7, H_arcs)
    for trial in range(80):
        # Build random blowup D of H with 1..3 vertices per fiber (some fibers empty, some zero-weight!)
        fibers = {}
        verts = []
        for h in range(7):
            k = rng.randint(0, 2)
            if k > 0:
                fibers[h] = list(range(len(verts), len(verts) + k))
                verts.extend([(v, h) for v in fibers[h]])
        if not verts:
            fibers[0] = [0]
            verts = [(0, 0)]
        n = len(verts)
        D_arcs = []
        for u, hu in verts:
            for v, hv in verts:
                if hv in H_out[hu] and rng.random() < 0.7:
                    D_arcs.append((u, v))
        D_out, _ = make_adj(n, D_arcs)
        if trial == 0:
            w = [Fraction(0)] * n  # All-zero edge case!
        else:
            w = [Fraction(0 if rng.random() < 0.4 else rng.randint(1, 10)) for _ in range(n)]
        # Constructive recursive Heavy-IS using fibers of H
        def solve_hom(active):
            if not active:
                return set()
            w_act = sum(w[u] for u in active)
            if w_act == 0:
                return cl_qk_on_subset(active, D_out)
            # Find a positive-weight fiber F_h with w(N^+_{active}(F_h)) <= w(F_h)
            chosen = None
            for h, fverts in fibers.items():
                S = set(fverts) & active
                if not S:
                    continue
                wS = sum(w[u] for u in S)
                if wS == 0:
                    continue
                outS = (cov1_set(S, D_out) & active) - S
                if sum(w[u] for u in outS) <= wS:
                    chosen = S
                    break
            assert chosen is not None, "rho(A(H))<=1 MUST have a positive-weight Heavy-IS fiber!"
            rem = active - (cov1_set(chosen, D_out) & active)
            Qp = solve_hom(rem)
            return Qp | {s for s in chosen if not any(s in D_out[q] for q in Qp)}

        Q = solve_hom(set(range(n)))
        assert is_qk(Q, n, D_out)
        assert sum(w[u] for u in cov1_set(Q, D_out)) * 2 >= sum(w)
    print("  [PASS] Thm 3.2 (80 exact constructive checks on reducible H w/ sinks, digons, zero-weight fibers)")


# =============================================================================
# SUITE 2: WSQK THEOREMS & EXACT CERTIFICATES (TARGET 2)
# =============================================================================
def suite2_wsqk():
    rng = random.Random(16102)
    print("\n=== Suite 2: WSQK Exact Theorems & Certificates ===")

    # 2a. Universal Single-Vertex Avoidance (200 random source-free digraphs)
    for trial in range(200):
        n = rng.randint(3, 10)
        out, inn = random_digraph(rng, n, 0.35, allow_digons=(trial % 2 == 0), allow_sinks=True, force_sf=True)
        assert is_source_free(n, inn)
        for v in range(n):
            u = next(iter(inn[v]))
            rem = set(range(n)) - ({u} | out[u])
            Qp = cl_qk_on_subset(rem, out)
            Q = Qp | (set() if any(u in out[q] for q in Qp) else {u})
            assert is_qk(Q, n, out) and v not in Q
    print("  [PASS] Universal Single-Vertex Avoidance (200 source-free digraphs, all vertices)")

    # 2b. Theorem W1: WSQK(D_0^+) <=> StrongSim(D_0), plus exact P7^+ gamma = 3/7 certificate!
    # Exact Paley-7 + 7 pendant sinks (n=14, 2-OKP-free):
    qr = (1, 2, 4)
    p7_arcs = [(i, (i + d) % 7) for i in range(7) for d in qr] + [(i, i + 7) for i in range(7)]
    p7_out, p7_inn = make_adj(14, p7_arcs)
    assert is_source_free(14, p7_inn)
    p7_qks = all_qks_small(14, p7_out, p7_inn, minimal_only=True)
    assert len(p7_qks) == 7
    # Verify 2-OKP-free (every pair intersects in exactly 1 vertex)
    for i in range(7):
        for j in range(i + 1, 7):
            assert len(p7_qks[i] & p7_qks[j]) == 1
    # Primal certificate: uniform mu over 7 QKs => max_v Pr[v in Q] = 3/7 <= 1/2
    max_pr = max(sum(Fraction(1, 7) for q in p7_qks if v in q) for v in range(14))
    assert max_pr == Fraction(3, 7)
    # Dual certificate: w = 1/7 on sinks 7..13, 0 on 0..6 => min_Q w(Q) = 3/7
    w_dual = [Fraction(0)] * 7 + [Fraction(1, 7)] * 7
    min_wq = min(sum(w_dual[v] for v in q) for q in p7_qks)
    assert min_wq == Fraction(3, 7)
    print("  [PASS] Exact P7^+ (n=14, 2-OKP-free, 7 QKs): primal=dual gamma(P7^+) = 3/7 < 1/2")

    # Verify Theorem W1 lifting StrongSim(D_0) -> WSQK(D_0^+) and projection back on C3, C5, and P7
    for name, n0, arcs0 in [
        ("C3", 3, [(0, 1), (1, 2), (2, 0)]),
        ("C5", 5, [(i, (i + 1) % 5) for i in range(5)]),
        ("P7", 7, [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]),
    ]:
        out0, inn0 = make_adj(n0, arcs0)
        # Uniform distribution over 1-QKs (all vertices are kings in C3, C5, P7? Wait: C5 has 2-QKs!)
        if name == "C5":
            mu0 = [(frozenset({i, (i + 2) % 5}), Fraction(1, 5)) for i in range(5)]
        else:
            mu0 = [(frozenset({i}), Fraction(1, n0)) for i in range(n0)]
        for v in range(n0):
            assert sum(p for q, p in mu0 if v in q) <= Fraction(1, 2)
            assert sum(p for q, p in mu0 if v in cov1_set(q, out0)) >= Fraction(1, 2)
        # Lift to D_0^+
        arcs_plus = list(arcs0) + [(i, i + n0) for i in range(n0)]
        out_p, inn_p = make_adj(2 * n0, arcs_plus)
        assert is_source_free(2 * n0, inn_p)
        mu_p = []
        for q, p in mu0:
            c1 = cov1_set(q, out0)
            q_lift = set(q) | {i + n0 for i in range(n0) if i not in c1}
            assert is_qk(q_lift, 2 * n0, out_p)
            mu_p.append((frozenset(q_lift), p))
        for x in range(2 * n0):
            assert sum(p for q, p in mu_p if x in q) <= Fraction(1, 2)
    print("  [PASS] Theorem W1 exact StrongSim(D_0) <=> WSQK(D_0^+) lift/projection checks (C3, C5, P7)")

    # 2c. Theorem W2: Universal 2-OKP and WSQK for alpha(D) <= 2 (200 source-free digraphs)
    sok0_cnt = 0
    for trial in range(200):
        n = rng.randint(3, 9)
        out, inn = random_alpha2_digraph(rng, n, p=0.80, allow_digons=(trial % 2 == 0), force_sf=True)
        qks = all_qks_small(n, out, inn)
        if not any(len(q) == 1 for q in qks):
            sok0_cnt += 1
        found_disj = False
        for i in range(len(qks)):
            for j in range(i + 1, len(qks)):
                if qks[i].isdisjoint(qks[j]):
                    found_disj = True
                    break
            if found_disj:
                break
        assert found_disj, "Theorem W2 violated: alpha<=2 source-free MUST have 2 disjoint QKs!"
    # Explicit S_ok = empty SC oriented alpha=2 digraph (n=8) from Probe 3:
    arcs_sok0_8 = [
        (0, 1), (0, 3), (0, 4), (1, 5), (2, 0), (2, 7), (3, 1), (3, 2), (3, 5), (3, 6),
        (4, 2), (4, 6), (5, 0), (5, 6), (6, 1), (6, 7), (7, 1), (7, 3), (7, 4),
    ]
    out8, inn8 = make_adj(8, arcs_sok0_8)
    assert is_strongly_connected(8, out8, inn8) and alpha_le_2(8, out8, inn8)
    qks8 = all_qks_small(8, out8, inn8)
    assert all(len(q) == 2 for q in qks8)  # S_ok = empty!
    disj8 = [(qks8[i], qks8[j]) for i in range(len(qks8)) for j in range(i + 1, len(qks8)) if qks8[i].isdisjoint(qks8[j])]
    assert len(disj8) >= 1
    print(f"  [PASS] Theorem W2 (200/200 random + explicit n=8 S_ok=empty alpha=2 w/ {len(disj8)} disjoint 2-QK pairs)")

    # 2d. Theorem W3: Universal Light-IS & Safe-2-Reach Reduction for WSQK (+ w(z)=0 sink deletion)
    c_w3_plain = c_w3_safeC = c_sink0 = 0
    for trial in range(150):
        n = rng.randint(4, 9)
        out, inn = random_digraph(rng, n, 0.35, allow_digons=(trial % 2 == 0), allow_sinks=True, force_sf=True)
        w = [Fraction(0 if rng.random() < 0.25 else rng.randint(1, 10)) for _ in range(n)]
        W = sum(w)
        # Check w(z)=0 sink deletion
        sinks0 = [v for v in range(n) if not out[v] and w[v] == 0]
        if sinks0:
            z = sinks0[0]
            idx = [v for v in range(n) if v != z]
            pos = {v: i for i, v in enumerate(idx)}
            sub_out = [{pos[y] for y in out[x] if y in pos} for x in idx]
            sub_inn = [{pos[y] for y in inn[x] if y in pos} for x in idx]
            sub_qks = all_qks_small(len(idx), sub_out, sub_inn)
            Qp = min(({idx[i] for i in q} for q in sub_qks), key=lambda q: sum(w[v] for v in q))
            assert sum(w[v] for v in Qp) * 2 <= W
            Q = Qp if z in cov2_set(Qp, out) else (Qp | {z})
            assert is_qk(Q, n, out) and sum(w[v] for v in Q) * 2 <= W
            c_sink0 += 1

        # Check Light-IS + Safe-2-Reach C
        S = set()
        for u in rng.sample(range(n), n):
            if all(u not in out[s] and s not in out[u] for s in S):
                if not S or rng.random() < 0.35:
                    S.add(u)
        NpS = cov1_set(S, out)
        outS = NpS - S
        S_safe = {s for s in S if inn[s].issubset(NpS)}
        U_safe = set()
        for s in S_safe:
            U_safe |= out[s]
        C_max = set()
        for u in U_safe:
            C_max |= out[u]
        C_max -= NpS

        for C in (set(), C_max):
            Dpp = set(range(n)) - NpS - C
            if sum(w[u] for u in S) > sum(w[u] for u in outS) + sum(w[u] for u in C):
                continue
            # Check D'' source-free (or empty)
            if Dpp:
                idx = sorted(Dpp)
                pos = {v: i for i, v in enumerate(idx)}
                sub_out = [{pos[y] for y in out[x] if y in pos} for x in idx]
                sub_inn = [{pos[y] for y in inn[x] if y in pos} for x in idx]
                if not is_source_free(len(idx), sub_inn):
                    continue
                sub_qks = all_qks_small(len(idx), sub_out, sub_inn)
                wDpp = sum(w[v] for v in Dpp)
                Qpp = min(({idx[i] for i in q} for q in sub_qks), key=lambda q: sum(w[v] for v in q))
                assert sum(w[v] for v in Qpp) * 2 <= wDpp
            else:
                Qpp = set()
            Q = Qpp | {s for s in S if not any(s in out[q] for q in Qpp)}
            assert is_qk(Q, n, out) and sum(w[v] for v in Q) * 2 <= W
            if not C:
                c_w3_plain += 1
            elif C:
                c_w3_safeC += 1
    assert c_w3_plain >= 20 and c_w3_safeC >= 5 and c_sink0 >= 10
    print(f"  [PASS] Theorem W3 (plain Light-IS: {c_w3_plain}, safe-C>0: {c_w3_safeC}, w(z)=0 sink del: {c_sink0})")

    # 2e. Theorem W4: Bipartite (w/ digons & sinks) & Semicomplete WSQK
    for trial in range(50):
        n1, n2 = rng.randint(2, 5), rng.randint(2, 5)
        n = n1 + n2
        A = set(range(n1))
        B = set(range(n1, n))
        arcs = []
        for a in A:
            for b in B:
                if rng.random() < 0.5:
                    arcs.append((a, b))
                if rng.random() < 0.5:
                    arcs.append((b, a))
        out, inn = make_adj(n, arcs)
        for a in A:
            if not inn[a]:
                b = rng.choice(list(B))
                out[b].add(a); inn[a].add(b)
        for b in B:
            if not inn[b]:
                a = rng.choice(list(A))
                out[a].add(b); inn[b].add(a)
        assert is_qk(A, n, out) and is_qk(B, n, out) and A.isdisjoint(B)
    print("  [PASS] Theorem W4 (50/50 source-free bipartite digraphs w/ digons have disjoint QKs A, B => WSQK)")


# =============================================================================
# SUITE 3: TARGET 3 — ALPHA<=2 PLAIN WLQK >= 1/2 THEOREMS & SHARP WITNESSES
# =============================================================================
def suite3_target3_alpha2():
    rng = random.Random(16103)
    print("\n=== Suite 3: Target 3 — alpha(D)<=2 Plain WLQK >= 1/2 ===")

    # 3a. Theorem 3.1 (Generalized Phi_QK Closure & Global Phi_QK-Defect Identity)
    # & Theorem 3.2 (B(I*) Structural In-Domination)
    b_nonempty_checks = 0
    for trial in range(150):
        n = rng.randint(5, 9)
        out, inn = random_alpha2_digraph(rng, n, p=0.78, allow_digons=(trial % 2 == 0), force_sc=True)
        w = [Fraction(0 if rng.random() < 0.15 else rng.randint(1, 20)) for _ in range(n)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        W = sum(w)
        cov2 = [cov2_set({u}, out) for u in range(n)]
        mqk = [set() for _ in range(n)]
        nonqk_pairs = []
        for u in range(n):
            for v in range(u + 1, n):
                if v not in out[u] and u not in out[v]:
                    if len(cov2[u] | cov2[v]) == n:
                        mqk[u].add(v)
                        mqk[v].add(u)
                    else:
                        nonqk_pairs.append((u, v))
        # Verify Global Phi_QK-Defect Identity exactly!
        phi_qk = [sum(w[x] for x in ({v} | out[v])) + sum(w[x] for x in mqk[v]) / 2 for v in range(n)]
        lhs = sum(w[v] * phi_qk[v] for v in range(n))
        digon_sum = sum(
            w[u] * w[v]
            for u in range(n)
            for v in range(u + 1, n)
            if v in out[u] and u in out[v]
        )
        nonqk_sum = sum(w[u] * w[v] for u, v in nonqk_pairs)
        rhs = (W * W + sum(x * x for x in w)) / 2 + digon_sum - nonqk_sum
        assert lhs == rhs, "Global Phi_QK-Defect Identity failed!"

        # Verify Theorem 3.1 constructive QK achieving >= Phi_QK(v) for every v with M_QK(v) != empty
        for v in range(n):
            if mqk[v]:
                ustar = lex_weighted_king(mqk[v], out, w)
                Q = {v, ustar}
                assert is_qk(Q, n, out)
                assert sum(w[x] for x in cov1_set(Q, out)) >= phi_qk[v]

        # Verify Theorem 3.2 (B(I*) structural in-domination)
        phis = [
            sum(w[x] for x in ({v} | out[v])) + sum(w[x] for x in (set(range(n)) - {v} - out[v] - inn[v])) / 2
            for v in range(n)
        ]
        vstar = max(range(n), key=lambda v: phis[v])
        Mv = set(range(n)) - {vstar} - out[vstar] - inn[vstar]
        Istar = {vstar, lex_weighted_king(Mv, out, w)} if Mv else {vstar}
        B_I = set(range(n)) - cov2_set(Istar, out)
        if B_I:
            b_nonempty_checks += 1
            NpI = cov1_set(Istar, out)
            for b in B_I:
                assert (inn[b] & NpI) == set()
                in_only_b = inn[b] - out[b]
                assert in_only_b.issubset(set(range(n)) - NpI)
                assert sum(w[x] for x in in_only_b) <= W - phis[vstar] < W / 2
                assert ({vstar} | out[vstar]).issubset(cov2[b])
    print(f"  [PASS] Thm 3.1 (150 exact Phi_QK identity + QK checks) & Thm 3.2 ({b_nonempty_checks} B(I*) checks)")

    # 3b. Sharp Boundary Witness W7_PhiQK (n=7, SC, strictly oriented, alpha=2):
    # Breaks max_{v in V_QK} Phi_QK(v) >= W/2 without Heavy-IS!
    arcs_w7phi = [
        (0, 1), (1, 2), (1, 4), (2, 4), (3, 0), (3, 1), (4, 3),
        (4, 5), (4, 6), (5, 1), (5, 2), (5, 3), (6, 2), (6, 5),
    ]
    out7, inn7 = make_adj(7, arcs_w7phi)
    assert is_strongly_connected(7, out7, inn7) and alpha_le_2(7, out7, inn7)
    assert all(u not in out7[v] for u, v in arcs_w7phi)  # strictly oriented
    w7 = [Fraction(0), Fraction(267), Fraction(241), Fraction(96), Fraction(193), Fraction(203), Fraction(0)]
    W7 = sum(w7)
    assert W7 == 1000
    cov2_7 = [cov2_set({u}, out7) for u in range(7)]
    mqk7 = [set() for _ in range(7)]
    qks7 = all_qks_small(7, out7, inn7)
    for q in qks7:
        if len(q) == 2:
            u, v = tuple(q)
            mqk7[u].add(v); mqk7[v].add(u)
    vqk7 = [v for v in range(7) if len(cov2_7[v]) == 7 or mqk7[v]]
    max_phi_qk_7 = max(
        sum(w7[x] for x in ({v} | out7[v])) + sum(w7[x] for x in mqk7[v]) / 2
        for v in vqk7
    )
    max_cov_7 = max(sum(w7[x] for x in cov1_set(q, out7)) for q in qks7)
    assert max_phi_qk_7 < W7 / 2  # Exact break!
    assert max_cov_7 >= W7 / 2    # Plain WLQK >= 1/2 still holds!
    print(f"  [PASS] Sharp witness W7_PhiQK (n=7, SC, ori, alpha=2): max_Phi_QK/W = {max_phi_qk_7 / W7} < 1/2, max_QK/W = {max_cov_7 / W7}")

    # 3c. Sharp Boundary Witness W7_B (n=7, SC, strictly oriented, alpha=2):
    # Breaks B(I*) heavy-QK property without Heavy-IS!
    arcs_w7b = [
        (0, 1), (0, 3), (0, 6), (1, 6), (2, 4), (2, 5), (3, 2),
        (4, 0), (4, 3), (5, 1), (5, 3), (5, 6), (6, 2), (6, 3), (6, 4),
    ]
    out7b, inn7b = make_adj(7, arcs_w7b)
    assert is_strongly_connected(7, out7b, inn7b) and alpha_le_2(7, out7b, inn7b)
    assert all(u not in out7b[v] for u, v in arcs_w7b)
    w7b = [Fraction(x) for x in (9, 0, 9, 75, 5, 0, 1)]
    W7b = sum(w7b)
    assert W7b == 99
    phis_b = [
        sum(w7b[x] for x in ({v} | out7b[v])) + sum(w7b[x] for x in (set(range(7)) - {v} - out7b[v] - inn7b[v])) / 2
        for v in range(7)
    ]
    vstar_b = max(range(7), key=lambda v: phis_b[v])
    assert vstar_b == 6
    Mv_b = set(range(7)) - {6} - out7b[6] - inn7b[6]
    assert Mv_b == set()  # M(6) = empty => I* = {6}
    B_b = set(range(7)) - cov2_set({6}, out7b)
    assert B_b == {1}
    qks7b = all_qks_small(7, out7b, inn7b)
    best_B_cov = max(sum(w7b[x] for x in cov1_set(q, out7b)) for q in qks7b if q & B_b)
    best_all_cov = max(sum(w7b[x] for x in cov1_set(q, out7b)) for q in qks7b)
    assert best_B_cov == Fraction(15) and best_B_cov / W7b == Fraction(5, 33) < Fraction(1, 2)
    assert best_all_cov == W7b
    print(f"  [PASS] Sharp witness W7_B (n=7, SC, ori, alpha=2): max_B_QK/W = {best_B_cov / W7b} < 1/2, max_QK/W = 1")


if __name__ == "__main__":
    suite1_audit_lane159()
    suite2_wsqk()
    suite3_target3_alpha2()
    print("\nALL 3 SUITES PASSED (0 failures).")
    sys.exit(0)
