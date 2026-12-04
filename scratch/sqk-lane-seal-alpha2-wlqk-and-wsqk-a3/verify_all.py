#!/usr/bin/env python3
"""Exact integer / fractions.Fraction verification for SQK Lane 163."""

from fractions import Fraction
import random


def build_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v, f"Self-loop ({u},{v})"
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_source_free(n, inn):
    return all(len(inn[v]) > 0 for v in range(n))


def is_sc(n, out):
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in out[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True


def reach2_sets(n, out):
    r2 = []
    for u in range(n):
        s = {u} | out[u]
        for x in out[u]:
            s |= out[x]
        r2.append(s)
    return r2


def is_independent(S, out):
    return all(v not in out[u] for u in S for v in S)


def is_qk(n, out, Q):
    if not is_independent(Q, out):
        return False
    cov = set(Q)
    for u in Q:
        cov |= out[u]
        for x in out[u]:
            cov |= out[x]
    return len(cov) == n


def all_indep_sets(n, out):
    res = []
    adj = [out[i] | {j for j in range(n) if i in out[j]} | {i} for i in range(n)]

    def dfs(start, cur, forbidden):
        if cur:
            res.append(tuple(cur))
        for v in range(start, n):
            if v not in forbidden:
                cur.append(v)
                dfs(v + 1, cur, forbidden | adj[v])
                cur.pop()

    dfs(0, [], set())
    return res


def all_qks(n, out):
    r2 = reach2_sets(n, out)
    qks = []
    for S in all_indep_sets(n, out):
        cov = set()
        for u in S:
            cov |= r2[u]
        if len(cov) == n:
            qks.append(S)
    return qks


def cl_qk(verts, out):
    """Constructive Chvatal-Lovasz quasi-kernel on induced subdigraph D[verts]."""
    V = list(verts)
    if not V:
        return set()
    v0 = V[0]
    Vset = set(V)
    rem = [x for x in V if x != v0 and x not in out[v0]]
    Q1 = cl_qk(rem, out)
    if any(v0 in out[q] for q in Q1):
        return Q1
    return Q1 | {v0}


def avoid_vertex_qk(n, out, inn, v):
    """Constructive proof of Universal Single-Vertex Avoidance: returns QK Q with v not in Q."""
    A = inn[v]
    assert A, f"Vertex {v} is a source"
    Q0 = cl_qk(A, out)
    assert Q0
    np_Q0 = set(Q0)
    for q in Q0:
        np_Q0 |= out[q]
    assert v in np_Q0
    R = [x for x in range(n) if x not in np_Q0]
    Q1 = cl_qk(R, out)
    np_Q1 = set()
    for q in Q1:
        np_Q1 |= out[q]
    Q = Q1 | (Q0 - np_Q1)
    assert v not in Q and is_qk(n, out, Q)
    return Q


def random_sf_digraph(n, rng, allow_digons=True, allow_sinks=True):
    arcs = set()
    for i in range(n):
        arcs.add((i, (i + 1) % n))
    for u in range(n):
        for v in range(n):
            if u == v or (u, v) in arcs:
                continue
            if not allow_digons and (v, u) in arcs:
                continue
            if rng.random() < 0.35:
                arcs.add((u, v))
    if allow_sinks and n >= 4:
        z = n - 1
        cand = {(u, v) for (u, v) in arcs if u != z}
        out, inn = build_adj(n, cand)
        if is_source_free(n, inn):
            arcs = cand
    return build_adj(n, arcs)


def random_a2_sf_digraph(n, rng, allow_digons=True, allow_sinks=True):
    arcs = set()
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < 0.5:
                arcs.add((i, j))
            else:
                arcs.add((j, i))
            if allow_digons and rng.random() < 0.15:
                arcs.add((i, j))
                arcs.add((j, i))
    # Make source-free if needed
    out, inn = build_adj(n, arcs)
    for v in range(n):
        if not inn[v]:
            u = (v + 1) % n
            if not allow_digons:
                arcs.discard((v, u))
            arcs.add((u, v))
    # Delete random pairs while keeping alpha <= 2 and source-free
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for i, j in pairs:
        cand = set(arcs)
        cand.discard((i, j))
        cand.discard((j, i))
        o2, i2 = build_adj(n, cand)
        if not is_source_free(n, i2):
            continue
        # Check alpha <= 2
        ok = True
        for a in range(n):
            for b in range(a + 1, n):
                if b in o2[a] or a in o2[b]:
                    continue
                for c in range(b + 1, n):
                    if c not in o2[a] and a not in o2[c] and c not in o2[b] and b not in o2[c]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            arcs = cand
    if allow_sinks and n >= 4:
        z = n - 1
        cand = {(u, v) for (u, v) in arcs if u != z}
        o2, i2 = build_adj(n, cand)
        if is_source_free(n, i2):
            # check alpha <= 2
            ind = all_indep_sets(n, o2)
            if max(len(s) for s in ind) <= 2:
                arcs = cand
    return build_adj(n, arcs)


# ============================================================================
# SUITE 1: Independent Audit of Lane 161 (sc_9be2ab8878dc20da85db76e95466dc2ce11e2c7beef34e6832cc8a71335d64b9)
# ============================================================================
def suite_1_audit_lane161():
    print("=== Suite 1: Independent Audit of Lane 161 (sc_9be2ab8878dc20da85db76e95466dc2ce11e2c7beef34e6832cc8a71335d64b9) ===")
    rng = random.Random(16301)

    # 1a. Theorem W1: Sink-Pendant Equivalence on C3, C5, P7, plus digons & sinks
    def test_w1_graph(name, n0, arcs0):
        out0, inn0 = build_adj(n0, arcs0)
        assert is_source_free(n0, inn0)
        qks0 = all_qks(n0, out0)
        # Build D0^+
        arcs_p = list(arcs0) + [(v, v + n0) for v in range(n0)]
        out_p, inn_p = build_adj(2 * n0, arcs_p)
        assert is_source_free(2 * n0, inn_p)
        qks_p = all_qks(2 * n0, out_p)
        # Minimal QKs of D0^+ are exact bijection with QKs of D0: Q_min(Q) = Q u {v+n0 : v not in N+[Q]}
        min_qks_from_d0 = set()
        for Q in qks0:
            npQ = set(Q)
            for u in Q:
                npQ |= out0[u]
            q_plus = tuple(sorted(set(Q) | {v + n0 for v in range(n0) if v not in npQ}))
            assert is_qk(2 * n0, out_p, q_plus)
            min_qks_from_d0.add(q_plus)
        # Every QK of D0^+ must contain one of min_qks_from_d0
        for Qp in qks_p:
            Qset = set(Qp)
            Q_base = tuple(sorted(v for v in Qp if v < n0))
            assert Q_base in qks0
            npQ = set(Q_base)
            for u in Q_base:
                npQ |= out0[u]
            req = set(Q_base) | {v + n0 for v in range(n0) if v not in npQ}
            assert req.issubset(Qset)
        # Check exact weight identity on 15 random non-negative (incl. zero) weights
        for _ in range(15):
            a = [rng.choice([0, 0, 1, 2, 5]) for _ in range(n0)]
            b = [rng.choice([0, 0, 1, 3, 7]) for _ in range(n0)]
            w = a + b
            lhs = min(sum(w[x] for x in Qp) for Qp in qks_p)
            rhs = min(
                sum(a[v] for v in Q) + sum(b[v] for v in range(n0) if v not in (set(Q) | set().union(*(out0[u] for u in Q))))
                for Q in qks0
            )
            assert lhs == rhs, f"W1 mismatch on {name}"
        return len(qks0), len(qks_p)

    test_w1_graph("C3", 3, [(0, 1), (1, 2), (2, 0)])
    test_w1_graph("C5", 5, [(i, (i + 1) % 5) for i in range(5)])
    p7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    q0_p7, qp_p7 = test_w1_graph("P7", 7, p7_arcs)
    # Also test D0 with digons and a sink!
    test_w1_graph("Digon+Sink", 4, [(0, 1), (1, 0), (1, 2), (2, 0), (0, 3), (2, 3)])

    # Exact P7^+ certificate: gamma(P7^+) = 3/7 < 1/2
    out_p7p, _ = build_adj(14, p7_arcs + [(i, i + 7) for i in range(7)])
    qks_p7p = all_qks(14, out_p7p)
    assert q0_p7 == 7 and len(qks_p7p) == 56  # 7 minimal QKs, 56 total (each minimal QK has 3 optional sinks -> 7*8=56)
    # Minimal QKs of P7^+:
    out_p7, inn_p7 = build_adj(7, p7_arcs)
    min_qks_p7p = [tuple(sorted({x} | {k + 7 for k in inn_p7[x]})) for x in range(7)]
    # Primal: uniform mu over the 7 minimal QKs gives max_v Pr[v in Q] = 3/7
    primal_max = max(Fraction(sum(1 for Q in min_qks_p7p if v in Q), 7) for v in range(14))
    # Dual: weight w = 0 on {0..6}, 1/7 on {7..13} gives min_Q w(Q) = 3/7 over ALL 56 QKs
    w_dual = [Fraction(0)] * 7 + [Fraction(1, 7)] * 7
    dual_min = min(sum(w_dual[v] for v in Q) for Q in qks_p7p)
    assert primal_max == Fraction(3, 7) and dual_min == Fraction(3, 7)
    # Check 0 disjoint pairs among all 56 QKs of P7^+
    assert all(set(q1) & set(q2) for q1 in qks_p7p for q2 in qks_p7p)
    print("  [PASS] Thm W1 (Exact Sink-Pendant Equivalence on C3, C5, P7, Digon+Sink; P7^+ primal=dual gamma=3/7)")

    # 1b. Theorem W2: Universal Single-Vertex Avoidance + 2-Disjoint-QKs for ALL alpha <= 2
    avoid_checks = 0
    for trial in range(100):
        n = rng.randint(2, 9)
        out, inn = random_sf_digraph(n, rng, allow_digons=True, allow_sinks=True)
        for v in range(n):
            avoid_vertex_qk(n, out, inn, v)
            avoid_checks += 1
    w2_checks = 0
    for trial in range(100):
        n = rng.randint(2, 8)
        out, inn = random_a2_sf_digraph(n, rng, allow_digons=True, allow_sinks=True)
        qks = all_qks(n, out)
        has_disj = any(not (set(q1) & set(q2)) for i, q1 in enumerate(qks) for q2 in qks[i + 1 :])
        assert has_disj, "Thm W2 failed!"
        w2_checks += 1
    print(f"  [PASS] Thm W2 (Single-Vertex Avoidance: {avoid_checks} checks; alpha<=2 2-OKP: {w2_checks}/100 checks)")

    # 1c. Theorem W3: CATCH (explicit 6-vertex counterexample) + REPAIRED Theorem W3
    arcs_w3 = [(0, 1), (1, 2), (2, 4), (3, 4), (4, 5), (5, 3), (3, 0)]
    out_w3, inn_w3 = build_adj(6, arcs_w3)
    assert is_source_free(6, inn_w3)
    S = {0}
    NpS = out_w3[0]
    U_safe = {u for u in NpS if inn_w3[u].issubset(S | NpS)}
    C = {2}
    Vpp = set(range(6)) - (S | NpS | C)
    assert U_safe == {1} and C.issubset(out_w3[1] - (S | NpS))
    assert all(len(inn_w3[v] & Vpp) > 0 for v in Vpp)  # D'' = C3 is source-free
    w_w3 = [1, 0, 10, 1, 1, 1]
    assert sum(w_w3[x] for x in S) <= sum(w_w3[x] for x in NpS) + sum(w_w3[x] for x in C)
    Qpp = {3}
    assert sum(w_w3[x] for x in Qpp) * 2 <= sum(w_w3[x] for x in Vpp)
    Q_bad = Qpp | (S - out_w3[3])
    assert Q_bad == {3} and not is_qk(6, out_w3, Q_bad)  # misses vertex 2!
    assert sum(w_w3[x] for x in (Q_bad | {2})) * 2 > sum(w_w3)  # patching with {2} blows weight budget!

    # Verify Repaired Theorem W3: C subseteq N+(N+(S_locked)) \ N+[S] where S_locked = {s in S : N-(s) cap V(D'') = empty}
    w3_plain = 0
    w3_locked = 0
    for _ in range(150):
        n = rng.randint(4, 8)
        out, inn = random_sf_digraph(n, rng, allow_digons=True, allow_sinks=True)
        w = [rng.choice([0, 1, 2, 3, 5]) for _ in range(n)]
        W = sum(w)
        for S_tup in all_indep_sets(n, out)[:12]:
            Sset = set(S_tup)
            npS = set().union(*(out[u] for u in Sset)) - Sset
            npCl = Sset | npS
            # Try plain Light-IS (C = empty)
            V1 = set(range(n)) - npCl
            if (not V1 or all(inn[v] & V1 for v in V1)) and sum(w[u] for u in Sset) <= sum(w[u] for u in npS):
                if not V1:
                    assert is_qk(n, out, Sset) and sum(w[u] for u in Sset) * 2 <= W
                else:
                    # Pick any WSQK Q' of D[V1] (exists since n<=8)
                    sub_qks = [
                        q for q in all_indep_sets(n, out)
                        if set(q).issubset(V1)
                        and V1.issubset(set(q) | set().union(*(out[u] & V1 for u in q)) | set().union(*(out[x] & V1 for u in q for x in (out[u] & V1))))
                    ]
                    Q_prime = min(sub_qks, key=lambda q: sum(w[u] for u in q))
                    if sum(w[u] for u in Q_prime) * 2 <= sum(w[u] for u in V1):
                        npQp = set().union(*(out[u] for u in Q_prime))
                        Q_lift = set(Q_prime) | (Sset - npQp)
                        assert is_qk(n, out, Q_lift) and sum(w[u] for u in Q_lift) * 2 <= W
                        w3_plain += 1
            # Try Locked-2-Reach Light-IS (C nonempty)
            r2S = npCl | set().union(*(out[u] for u in npS))
            cand_C = r2S - npCl
            if cand_C:
                for c in cand_C:
                    Cset = {c}
                    V2 = set(range(n)) - (npCl | Cset)
                    S_locked = {s for s in Sset if not (inn[s] & V2)}
                    # Check c in N+(N+(S_locked))
                    r2_locked = set().union(*(out[u] for s in S_locked for u in out[s])) if S_locked else set()
                    if c in r2_locked and (not V2 or all(inn[v] & V2 for v in V2)):
                        if sum(w[u] for u in Sset) <= sum(w[u] for u in npS) + sum(w[u] for u in Cset):
                            if not V2:
                                assert is_qk(n, out, Sset) and sum(w[u] for u in Sset) * 2 <= W
                                w3_locked += 1
                            else:
                                sub_qks = [
                                    q for q in all_indep_sets(n, out)
                                    if set(q).issubset(V2)
                                    and V2.issubset(set(q) | set().union(*(out[u] & V2 for u in q)) | set().union(*(out[x] & V2 for u in q for x in (out[u] & V2))))
                                ]
                                Q_pp = min(sub_qks, key=lambda q: sum(w[u] for u in q))
                                if sum(w[u] for u in Q_pp) * 2 <= sum(w[u] for u in V2):
                                    npQpp = set().union(*(out[u] for u in Q_pp))
                                    Q_lift = set(Q_pp) | (Sset - npQpp)
                                    assert is_qk(n, out, Q_lift) and sum(w[u] for u in Q_lift) * 2 <= W
                                    w3_locked += 1
                            break
    assert w3_plain >= 20 and w3_locked >= 10
    print(f"  [PASS] Thm W3 CATCH (6v counterexample W6_W3 verified) + REPAIRED Thm W3 (plain: {w3_plain}, locked-C: {w3_locked})")

    # 1d. Theorems 3.1 & 3.2: Phi_QK Closure + Global Defect Identity & B(I*) In-Domination
    t31_checks = 0
    t32_checks = 0
    for _ in range(400):
        n = rng.randint(5, 8)
        out, inn = random_a2_sf_digraph(n, rng, allow_digons=True, allow_sinks=True)
        w = [rng.choice([0, 1, 2, 3, 5]) for _ in range(n)]
        W = sum(w)
        if W == 0:
            w[0] = 1
            W = 1
        qks = all_qks(n, out)
        r2 = reach2_sets(n, out)
        mqk = [set() for _ in range(n)]
        v_qk = set()
        for q in qks:
            for u in q:
                v_qk.add(u)
            if len(q) == 2:
                mqk[q[0]].add(q[1])
                mqk[q[1]].add(q[0])
        phi_qk = [Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in mqk[v]), 2) for v in range(n)]
        lhs = sum(w[v] * phi_qk[v] for v in range(n))
        digons = sum(w[u] * w[v] for u in range(n) for v in range(u + 1, n) if v in out[u] and u in out[v])
        e_nonqk = sum(
            w[u] * w[v]
            for u in range(n)
            for v in range(u + 1, n)
            if v not in out[u] and u not in out[v] and v not in mqk[u]
        )
        rhs = Fraction(W * W + sum(x * x for x in w), 2) + digons - e_nonqk
        assert lhs == rhs, "Thm 3.1 Defect Identity failed!"
        max_qk = max(sum(w[x] for x in (set(q) | set().union(*(out[u] for u in q)))) for q in qks)
        for v in v_qk:
            if phi_qk[v] * 2 >= W:
                assert max_qk * 2 >= W, "Thm 3.1 Closure failed!"
        t31_checks += 1

        # Thm 3.2: B(I*) structural in-domination
        phi = []
        for v in range(n):
            Mv = set(range(n)) - ({v} | out[v] | inn[v])
            phi.append(Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in Mv), 2))
        vstar = max(range(n), key=lambda v: phi[v])
        Mv = set(range(n)) - ({vstar} | out[vstar] | inn[vstar])
        if Mv:
            ustar = max(Mv, key=lambda u: (sum(w[x] for x in (({u} | out[u]) & Mv)), len(({u} | out[u]) & Mv)))
            Istar = {vstar, ustar}
            npI = Istar | out[vstar] | out[ustar]
            B = set(range(n)) - (r2[vstar] | r2[ustar])
            if B:
                for b in B:
                    assert not (inn[b] & npI)
                    assert vstar in out[b] and b not in out[vstar]
                    assert ({vstar} | out[vstar]).issubset(r2[b])
                    assert sum(w[x] for x in (inn[b] - out[b])) <= W - phi[vstar]
                t32_checks += 1
    assert t32_checks >= 5, f"Too few Thm 3.2 B(I*) checks ({t32_checks})"
    print(f"  [PASS] Thm 3.1 ({t31_checks}/400 sampled exact checks) & Thm 3.2 ({t32_checks} sampled B(I*) checks)")


# ============================================================================
# SUITE 2: Target 2 — alpha(D) <= 2 Plain WLQK >= 1/2 (Heavy-IS, Phi_QK, B(I*))
# ============================================================================
def suite_2_target2_alpha2():
    print("\n=== Suite 2: Target 2 — alpha(D) <= 2 Heavy-IS + Phi_QK & New Thm 2.A ===")

    def verify_his_phiqk_witness(name, n, arcs, w, expect_sok_empty):
        out, inn = build_adj(n, arcs)
        assert is_sc(n, out), f"{name} not SC"
        indep = all_indep_sets(n, out)
        assert max(len(s) for s in indep) == 2, f"{name} alpha != 2"
        W = sum(w)
        # Strict Heavy-IS survival
        min_margin = min(sum(w[x] for x in (set().union(*(out[u] for u in s)) - set(s))) - sum(w[u] for u in s) for s in indep)
        assert min_margin > 0, f"{name} fails strict Heavy-IS (min_margin={min_margin})"
        qks = all_qks(n, out)
        one_qks = [q for q in qks if len(q) == 1]
        if expect_sok_empty:
            assert len(one_qks) == 0, f"{name} has 1-QKs"
        v_qk = sorted({v for q in qks for v in q})
        mqk = [set() for _ in range(n)]
        for q in qks:
            if len(q) == 2:
                mqk[q[0]].add(q[1])
                mqk[q[1]].add(q[0])
        max_phi_vqk = max(Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in mqk[v]), 2) for v in v_qk)
        assert max_phi_vqk * 2 < W, f"{name} did not break max Phi_QK < W/2"
        max_qk = max(sum(w[x] for x in (set(q) | set().union(*(out[u] for u in q)))) for q in qks)
        assert max_qk * 2 >= W
        return min_margin, max_phi_vqk / W, Fraction(max_qk, W)

    # 2a. W7_HIS_PhiQK (n=7, SC, oriented, alpha=2)
    arcs_w7 = [(0,1),(0,2),(1,5),(1,6),(2,1),(2,6),(3,4),(4,1),(4,2),(4,5),(5,0),(5,2),(5,6),(6,3),(6,4)]
    w7 = [1, 40, 40, 1, 64, 25, 32]
    m7, phi7, qk7 = verify_his_phiqk_witness("W7_HIS_PhiQK", 7, arcs_w7, w7, expect_sok_empty=False)
    assert phi7 == Fraction(197, 406) and qk7 == Fraction(178, 203)
    print(f"  [PASS] W7_HIS_PhiQK (n=7 SC ori alpha=2): HIS margin={m7}>0, max_Phi_QK/W={phi7}<1/2, max_QK/W={qk7}")

    # 2b. W9_HIS_SOK0 (n=9, SC, oriented, alpha=2, S_ok=empty)
    arcs_w9 = [
        (0,2),(0,5),(0,8),(1,3),(1,5),(1,8),(2,4),(2,5),(2,8),(3,0),(3,7),
        (4,1),(4,7),(5,4),(6,1),(6,3),(6,4),(6,5),(7,1),(7,5),(7,6),(8,3),(8,4),(8,5),(8,7)
    ]
    w9 = [5, 141, 18, 217, 3, 2, 102, 223, 290]
    m9, phi9, qk9 = verify_his_phiqk_witness("W9_HIS_SOK0", 9, arcs_w9, w9, expect_sok_empty=True)
    assert phi9 < Fraction(1, 2) and qk9 > Fraction(1, 2)
    print(f"  [PASS] W9_HIS_SOK0  (n=9 SC ori alpha=2, S_ok=empty): HIS margin={m9}>0, max_Phi_QK/W={phi9}<1/2, max_QK/W={qk9}")

    # 2c. New Theorem 2.A: Unconditional 2-IS B(I*)-Closure (NO Heavy-IS needed!)
    # Construct explicit + perturbed alpha<=2 source-free digraphs where B(I*) has a 2-QK {b1, b2}.
    def verify_thm2a_instance(n, out, inn, w):
        W = sum(w)
        assert W > 0
        indep = all_indep_sets(n, out)
        assert max(len(s) for s in indep) <= 2
        r2 = reach2_sets(n, out)
        phi = []
        for v in range(n):
            Mv = set(range(n)) - ({v} | out[v] | inn[v])
            phi.append(Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in Mv), 2))
        vstar = max(range(n), key=lambda v: phi[v])
        Mv = set(range(n)) - ({vstar} | out[vstar] | inn[vstar])
        if not Mv:
            return 0
        ustar = max(Mv, key=lambda u: (sum(w[x] for x in (({u} | out[u]) & Mv)), len(({u} | out[u]) & Mv)))
        npI = {vstar, ustar} | out[vstar] | out[ustar]
        B = sorted(set(range(n)) - (r2[vstar] | r2[ustar]))
        if len(B) < 2:
            return 0
        Bset = set(B)
        hits = 0
        for i, b1 in enumerate(B):
            for b2 in B[i + 1 :]:
                if b2 in out[b1] or b1 in out[b2]:
                    continue
                covB = {b1, b2} | (out[b1] & Bset) | (out[b2] & Bset)
                for x in list(covB):
                    if x in (out[b1] & Bset) or x in (out[b2] & Bset):
                        covB |= (out[x] & Bset)
                if covB == Bset:
                    assert npI.issubset(out[b1] | out[b2]), "Thm 2.A: N+[I*] not in N+({b1,b2})"
                    assert is_qk(n, out, (b1, b2)), "Thm 2.A: {b1,b2} not a QK of D"
                    wt = sum(w[x] for x in ({b1, b2} | out[b1] | out[b2]))
                    assert wt >= sum(w[x] for x in npI) + w[b1] + w[b2]
                    assert wt * 2 > W
                    hits += 1
        return hits

    # Base 8-vertex source-free alpha=2 template with v*=0, u*=1, N+[I*]={0,1,2,3,4}, R2\N+[I*]={7}, B(I*)={5,6}
    base_arcs_2a = [
        (0, 2), (0, 3), (2, 3),          # v*=0 -> {2,3}
        (1, 4),                          # M(0)={1,4}, u*=1 -> 4
        (2, 1), (2, 4), (3, 1), (3, 4),  # {2,3} adjacent to {1,4}
        (2, 7), (7, 5), (7, 6),          # 7 in R2(I*)\N+[I*] feeds B={5,6}
        (7, 0), (7, 1), (7, 3), (7, 4),  # 7 adjacent to rest
        (5, 0), (5, 2), (5, 4),          # b1=5 covers {0,2,4}
        (6, 0), (6, 1), (6, 3),          # b2=6 covers {0,1,3}
    ]
    rng = random.Random(16302)
    thm2a_hits = 0
    # Test base template + 40 random weightings and optional digon/extra-arc perturbations
    for trial in range(40):
        arcs_t = list(base_arcs_2a)
        if trial % 2 == 1:
            arcs_t.append((3, 2))  # digon inside N+(v*)
        if trial % 3 == 1:
            arcs_t.append((5, 1))  # extra arc from B to N+[I*]
        out_t, inn_t = build_adj(8, arcs_t)
        assert is_source_free(8, inn_t)
        w_t = [
            rng.randint(8, 15), rng.randint(4, 7), rng.randint(8, 15), rng.randint(8, 15),
            rng.randint(4, 7), rng.choice([0, 1, 2]), rng.choice([0, 1, 2]), rng.choice([0, 1, 2])
        ]
        thm2a_hits += verify_thm2a_instance(8, out_t, inn_t, w_t)
    assert thm2a_hits >= 15, f"Too few Thm 2.A hits ({thm2a_hits})"
    print(f"  [PASS] New Thm 2.A (Unconditional 2-IS B(I*)-Closure: {thm2a_hits} exact witness checks, 0 failures)")


# ============================================================================
# SUITE 3: Target 3 — WSQK & 2-Disjoint-QKs (Delta^- <= 1, Delta^+ <= 1, P7^+)
# ============================================================================
def suite_3_target3_wsqk():
    print("\n=== Suite 3: Target 3 — New Thm 3.A (Delta^-<=1 & Delta^+<=1) & P7^+ Fano Obstruction ===")
    rng = random.Random(16303)

    # 3a. New Theorem 3.A: Constructive 2-Disjoint-QKs for ALL source-free Delta^-(D) <= 1 digraphs
    def construct_two_disjoint_qks_din1(n, out, inn):
        # Every vertex has unique parent p[v]
        p = [next(iter(inn[v])) for v in range(n)]
        # Find cycle vertices via functional graph traversal
        state = [0] * n  # 0=unvisited, 1=visiting, 2=done
        on_cycle = [False] * n
        cycles = []
        for start in range(n):
            if state[start] != 0:
                continue
            path = []
            idx = {}
            cur = start
            while state[cur] == 0:
                state[cur] = 1
                idx[cur] = len(path)
                path.append(cur)
                cur = p[cur]
            if state[cur] == 1:
                # Cycle in reverse parent order -> forward directed cycle!
                cyc = list(reversed(path[idx[cur] :]))
                cycles.append(cyc)
                for v in cyc:
                    on_cycle[v] = True
            for v in path:
                state[v] = 2

        d1 = [-1] * n
        d2 = [-1] * n
        Q1, Q2 = set(), set()
        for cyc in cycles:
            k = len(cyc)
            assert k >= 2
            if k % 2 == 0:
                for i, v in enumerate(cyc):
                    if i % 2 == 0:
                        Q1.add(v); d1[v] = 0; d2[v] = 1
                    else:
                        Q2.add(v); d1[v] = 1; d2[v] = 0
            else:
                # Q1 = {0, 2, ..., k-3} (unique dist-2 vertex is k-1)
                # Q2 = {1, 3, ..., k-2} (unique dist-2 vertex is 0)
                for i, v in enumerate(cyc):
                    if i <= k - 3 and i % 2 == 0:
                        Q1.add(v)
                    if i <= k - 2 and i % 2 == 1:
                        Q2.add(v)
                for i, v in enumerate(cyc):
                    # distance along forward cycle
                    if v in Q1:
                        d1[v] = 0
                    elif cyc[(i - 1) % k] in Q1:
                        d1[v] = 1
                    else:
                        d1[v] = 2
                    if v in Q2:
                        d2[v] = 0
                    elif cyc[(i - 1) % k] in Q2:
                        d2[v] = 1
                    else:
                        d2[v] = 2
                    assert (d1[v], d2[v]) != (2, 2)

        # BFS down out-trees from cycle vertices
        queue = [v for v in range(n) if on_cycle[v]]
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            for x in out[u]:
                if on_cycle[x]:
                    continue
                a, b = d1[u], d2[u]
                assert (a, b) != (2, 2)
                if a == 2:
                    Q1.add(x); d1[x] = 0; d2[x] = b + 1
                elif b == 2:
                    Q2.add(x); d1[x] = a + 1; d2[x] = 0
                elif a == 1 and b == 1:
                    Q1.add(x); d1[x] = 0; d2[x] = 2
                else:
                    # a == 0 or b == 0
                    d1[x] = a + 1; d2[x] = b + 1
                assert (d1[x], d2[x]) != (2, 2)
                queue.append(x)
        return Q1, Q2, d1, d2

    for trial in range(150):
        n = rng.randint(2, 16)
        # Build random functional digraph (every vertex has unique in-neighbor != self)
        arcs = [(rng.choice([u for u in range(n) if u != v]), v) for v in range(n)]
        out, inn = build_adj(n, arcs)
        assert is_source_free(n, inn) and max(len(inn[v]) for v in range(n)) == 1
        Q1, Q2, d1, d2 = construct_two_disjoint_qks_din1(n, out, inn)
        assert not (Q1 & Q2)
        assert is_qk(n, out, Q1) and is_qk(n, out, Q2)
        assert all((d1[v], d2[v]) != (2, 2) for v in range(n))
    # Corollary for Delta^+(D) <= 1: every source-free Delta^+(D) <= 1 digraph has d^-=d^+=1 (disjoint directed cycles)
    for trial in range(30):
        n = rng.randint(2, 14)
        rem = n
        lens = []
        while rem > 0:
            if rem <= 3:
                lens.append(rem); rem = 0
            else:
                k = rng.randint(2, rem - 2)
                lens.append(k); rem -= k
        arcs = []
        base = 0
        for k in lens:
            for i in range(k):
                arcs.append((base + i, base + (i + 1) % k))
            base += k
        out, inn = build_adj(n, arcs)
        Q1, Q2, _, _ = construct_two_disjoint_qks_din1(n, out, inn)
        assert not (Q1 & Q2) and is_qk(n, out, Q1) and is_qk(n, out, Q2)
    print("  [PASS] New Thm 3.A (150/150 Delta^-<=1 + 30/30 Delta^+<=1 constructive 2-disjoint-QKs)")

    # 3b. Proposition 3.B: P7^+ Fano collinearity obstruction
    p7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    out_p7, inn_p7 = build_adj(7, p7_arcs)
    min_qks = [({x} | {k + 7 for k in inn_p7[x]}) for x in range(7)]
    # Every unordered pair of sinks {i+7, j+7} lies in a UNIQUE minimal QK Q_x!
    for i in range(7):
        for j in range(i + 1, 7):
            hits = [x for x in range(7) if (i + 7) in min_qks[x] and (j + 7) in min_qks[x]]
            assert len(hits) == 1
    print("  [PASS] Prop 3.B (P7^+ Fano collinearity: every sink pair lies in a unique minimal QK => alpha=7 rigid)")


if __name__ == "__main__":
    suite_1_audit_lane161()
    suite_2_target2_alpha2()
    suite_3_target3_wsqk()
    print("\nALL 3 SUITES PASSED (0 failures).")
