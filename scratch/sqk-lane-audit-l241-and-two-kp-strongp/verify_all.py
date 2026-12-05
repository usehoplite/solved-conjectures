#!/usr/bin/env python3
"""
Exact integer verification suite for SQK Lane 243:
  - Gate 1: Audit of Lane 241 Theorem 4.1 (Acyclic + Kernel-Perfect Partition => Strong-P & SQK),
            including explicit 4v batch-vs-sequential initialization sharpness witness and 180 adversarial graphs.
  - Gate 2: Audit of Lane 241 Theorem 3.D, 39v Z_3-symmetric Conjecture 3.2 refutation,
            Paley P_7 (1,2)-dicoloring Strong-P refutation, and Theorem 4.2 (3-Color Kernel-Peeling Reduction).
  - Gate 3: NEW Theorem 2.1 (Universal No-U->T->U without acyclicity, arbitrary out-kernel K_2 & subset P).
  - Gate 4: NEW Theorem 2.2 (Two-Kernel-Perfect Partition => Universal Zero-Induction Strong-P & SQK)
            across 4 Two-KP families (241 adversarial SF digraphs, incl. odd-cycle-free + odd-cycle-free
            and symmetric + symmetric of arbitrary vec_chi).
  - Gate 5: NEW Theorem 3.1 (Universal D_2 & SQK for Single-Vertex Extension of any Source-Free Two-KP Digraph,
            incl. Paley P_7 and all 3 trichotomy branches; 200 adversarial SF digraphs).
  - Gate 6: NEW Theorem 3.2 (Arbitrary Independent Set I + Source-Free Two-KP H criterion & S_0 != empty trichotomy).
"""

import random


# ---------------------------------------------------------------------------
# Core exact digraph utilities
# ---------------------------------------------------------------------------

def make_adj(n, edges):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid arc ({u},{v})"
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_source_free(n, inn):
    return all(len(inn[v]) > 0 for v in range(n))


def is_acyclic(verts, out, inn):
    S = set(verts)
    indeg = {u: len(inn[u] & S) for u in S}
    stack = [u for u in S if indeg[u] == 0]
    seen = 0
    while stack:
        u = stack.pop()
        seen += 1
        for w in out[u] & S:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    return seen == len(S)


def out_kernel_dag(verts, out, inn):
    rem = set(verts)
    K = set()
    while rem:
        srcs = [u for u in rem if not (inn[u] & rem)]
        assert srcs, "Subdigraph is not acyclic!"
        for s in srcs:
            K.add(s)
        rem -= set(srcs)
        for s in srcs:
            rem -= (out[s] & rem)
    return K


def find_out_kernel(verts, out, inn, rng=None):
    """Exact backtracking out-kernel finder on induced subdigraph D[verts]."""
    vlist = sorted(verts)
    if rng is not None:
        rng.shuffle(vlist)
    S = set(vlist)
    m = len(vlist)

    def dfs(idx, chosen, dom):
        if len(dom) == m:
            return chosen
        if idx == m:
            return None
        rem_avail = set()
        for j in range(idx, m):
            u = vlist[j]
            if u not in dom and not (out[u] & chosen):
                rem_avail.add(u)
        can_dom = set(dom) | rem_avail
        for u in rem_avail:
            can_dom |= (out[u] & S)
        if len(can_dom) < m:
            return None
        v = vlist[idx]
        if v not in dom and not (out[v] & chosen):
            res = dfs(idx + 1, chosen | {v}, dom | {v} | (out[v] & S))
            if res is not None:
                return res
        return dfs(idx + 1, chosen, dom)

    return dfs(0, set(), set())


def is_independent(Q, out):
    for u in Q:
        if out[u] & Q:
            return False
    return True


def dom1(Q, out):
    res = set(Q)
    for u in Q:
        res |= out[u]
    return res


def dom2(Q, out):
    d1 = dom1(Q, out)
    res = set(d1)
    for u in d1:
        res |= out[u]
    return res


def verify_qk(n, out, Q):
    return is_independent(Q, out) and len(dom2(Q, out)) == n


def verify_strong_p(n, out, Q1, Q2):
    if Q1 & Q2:
        return False
    if not verify_qk(n, out, Q1) or not verify_qk(n, out, Q2):
        return False
    if len(dom1(Q1, out) | dom1(Q2, out)) != n:
        return False
    assert 2 * min(len(Q1), len(Q2)) <= n
    return True


def verify_d2(n, out, Q1, Q2):
    if Q1 & Q2:
        return False
    if not verify_qk(n, out, Q1) or not verify_qk(n, out, Q2):
        return False
    assert 2 * min(len(Q1), len(Q2)) <= n
    return True


# ---------------------------------------------------------------------------
# Theorem 3.A (k-color Block-Swap) and Theorem 2.2 (Two-KP Block-Swap)
# ---------------------------------------------------------------------------

def run_theorem_3a(n, out, inn, classes_init):
    """Run Theorem 3.A with sequential single-vertex CIC init and sequential push sets S_i^(t)."""
    k = len(classes_init)
    V = [set(c) for c in classes_init]
    for i in range(k):
        assert is_acyclic(V[i], out, inn), f"Initial class {i} not acyclic!"

    changed = True
    while changed:
        changed = False
        for i in range(k - 1):
            for v in sorted(V[i]):
                if not (inn[v] & V[k - 1]):
                    V[i].remove(v)
                    V[k - 1].add(v)
                    assert is_acyclic(V[k - 1], out, inn), "Sequential init broke acyclicity!"
                    changed = True

    U0 = set().union(*V[:-1]) if k > 1 else set()
    T0 = set(V[k - 1])
    moved_UT = set()
    pivoted = set()
    steps = 0

    while True:
        T = V[k - 1]
        U = set().union(*V[:-1]) if k > 1 else set()
        assert all(inn[u] & T for u in U), "CIC invariant violated!"
        K_k = out_kernel_dag(T, out, inn)
        outU = set().union(*(out[u] for u in U)) if U else set()
        X = T - outU
        srcX = {x for x in X if not (inn[x] & X)}
        P = K_k & srcX
        if not P:
            W = U | (X - K_k)
            assert not (K_k & W)
            assert len(dom1(W, out)) == n
            assert verify_qk(n, out, K_k)
            return K_k, W, U, T, U0, T0, steps

        assert not (P & moved_UT), "No-U->T->U violated!"
        assert not (P & pivoted), "Repeat pivot violated!"
        pivoted |= P

        S_all = set()
        T_rem = T - P
        for i in range(k - 1):
            S_i = {v for v in V[i] if not (inn[v] & (T_rem | S_all))}
            V[i] -= S_i
            S_all |= S_i
        V[0] |= P
        V[k - 1] = T_rem | S_all
        moved_UT |= S_all
        steps += 1
        assert steps <= len(T0), "Exceeded |T0| steps!"
        for i in range(k):
            assert is_acyclic(V[i], out, inn), f"Class {i} lost acyclicity at step {steps}!"


def run_two_kp_block_swap(n, out, inn, U_init, T_init, rng=None, freeze_S0=None):
    """
    Run NEW Theorem 2.1 / 2.2 (Two-KP Block-Swap) with one-shot S^(t),
    arbitrary out-kernel K_2^(t), and arbitrary nonempty subset P^(t) <= K_2^(t) cap src(D[X^(t)]).
    Optional freeze_S0: set of sources of H frozen in U.
    """
    S0 = set(freeze_S0) if freeze_S0 is not None else set()
    U = set(U_init) | S0
    T = set(T_init) - S0

    changed = True
    while changed:
        changed = False
        for v in sorted(U - S0):
            if not (inn[v] & T):
                U.remove(v)
                T.add(v)
                changed = True

    T0 = set(T)
    moved_UT = set()
    pivoted = set()
    steps = 0

    while True:
        assert all(inn[u] & T for u in (U - S0)), "CIC violated in Two-KP Block-Swap!"
        K2 = find_out_kernel(T, out, inn, rng=rng)
        assert K2 is not None, "T lost out-kernel-perfectness!"
        outU = set().union(*(out[u] for u in U)) if U else set()
        X = T - outU
        srcX = {x for x in X if not (inn[x] & X)}
        avail = K2 & srcX
        if not avail:
            W = U | (X - K2)
            assert not (K2 & W)
            assert len(dom1(W, out)) == n
            Q2 = find_out_kernel(W, out, inn, rng=rng)
            assert Q2 is not None, "W lost out-kernel-perfectness!"
            return K2, Q2, U, T, X, W, steps

        if rng is not None and len(avail) > 1:
            av_list = sorted(avail)
            pick_sz = rng.randint(1, len(av_list))
            P = set(rng.sample(av_list, pick_sz))
        else:
            P = set(avail)

        assert not (P & moved_UT), "Theorem 2.1 (No-U->T->U) VIOLATED!"
        assert not (P & pivoted), "Repeat pivot VIOLATED!"
        pivoted |= P

        S = {u for u in (U - S0) if not (inn[u] & (T - P))}
        U = (U - S) | P
        T = (T - P) | S
        moved_UT |= S
        steps += 1
        assert steps <= max(1, len(T0)), "Exceeded |T0| steps!"


# ---------------------------------------------------------------------------
# Generators for adversarial KP / Two-KP / 3-dicolorable SF digraphs
# ---------------------------------------------------------------------------

def add_kp_subgraph(edges, verts, mode, rng, p):
    vlist = list(verts)
    m = len(vlist)
    if m <= 1:
        return
    if mode == 'acyclic':
        for i in range(m):
            for j in range(i + 1, m):
                if rng.random() < p:
                    edges.add((vlist[i], vlist[j]))
    elif mode == 'bipartite':
        side = [rng.randint(0, 1) for _ in range(m)]
        for i in range(m):
            for j in range(m):
                if i != j and side[i] != side[j] and rng.random() < p:
                    edges.add((vlist[i], vlist[j]))
    elif mode == 'symmetric':
        for i in range(m):
            for j in range(i + 1, m):
                if rng.random() < p:
                    edges.add((vlist[i], vlist[j]))
                    edges.add((vlist[j], vlist[i]))
    elif mode == 'layered_kp':
        L = rng.randint(2, 4)
        layer = [rng.randint(0, L - 1) for _ in range(m)]
        for i in range(m):
            for j in range(m):
                if i == j:
                    continue
                if layer[i] < layer[j] and rng.random() < p:
                    edges.add((vlist[i], vlist[j]))
                elif layer[i] == layer[j] and i < j and rng.random() < p:
                    edges.add((vlist[i], vlist[j]))
                    edges.add((vlist[j], vlist[i]))


def gen_two_kp_sf(rng, modeU, modeT, n_min=6, n_max=13, force_gadget=None):
    while True:
        n = rng.randint(n_min, n_max)
        ku = rng.randint(2, n - 2)
        Uv = list(range(ku))
        Tv = list(range(ku, n))
        edges = set()
        p_in = rng.uniform(0.2, 0.65)
        p_cr = rng.uniform(0.15, 0.45)

        if force_gadget == 'digon_U_no_in_T':
            edges.add((0, 1))
            edges.add((1, 0))
            add_kp_subgraph(edges, Uv, 'symmetric', rng, p_in)
            add_kp_subgraph(edges, Tv, modeT, rng, p_in)
            for u in Uv:
                for t in Tv:
                    if rng.random() < p_cr:
                        edges.add((u, t))
                    if u not in (0, 1) and rng.random() < p_cr:
                        edges.add((t, u))
        elif force_gadget == 'c4_U_no_in_T':
            if ku < 4:
                continue
            for a, b in [(0, 1), (1, 2), (2, 3), (3, 0)]:
                edges.add((a, b))
            side = {0: 0, 1: 1, 2: 0, 3: 1}
            for u in Uv[4:]:
                side[u] = rng.randint(0, 1)
            for u1 in Uv:
                for u2 in Uv:
                    if u1 != u2 and side[u1] != side[u2] and rng.random() < p_in:
                        edges.add((u1, u2))
            add_kp_subgraph(edges, Tv, modeT, rng, p_in)
            for u in Uv:
                for t in Tv:
                    if rng.random() < p_cr:
                        edges.add((u, t))
                    if u >= 4 and rng.random() < p_cr:
                        edges.add((t, u))
        elif force_gadget == 'sinks_nonsc':
            add_kp_subgraph(edges, Uv, modeU, rng, p_in)
            add_kp_subgraph(edges, Tv, modeT, rng, p_in)
            for u in Uv:
                for t in Tv:
                    if rng.random() < p_cr:
                        edges.add((u, t))
                    if rng.random() < p_cr:
                        edges.add((t, u))
            sink = n - 1
            edges = {(a, b) for (a, b) in edges if a != sink}
        else:
            add_kp_subgraph(edges, Uv, modeU, rng, p_in)
            add_kp_subgraph(edges, Tv, modeT, rng, p_in)
            for u in Uv:
                for t in Tv:
                    if rng.random() < p_cr:
                        edges.add((u, t))
                    if rng.random() < p_cr:
                        edges.add((t, u))

        out, inn = make_adj(n, edges)
        if is_source_free(n, inn):
            return n, out, inn, set(Uv), set(Tv)


# ---------------------------------------------------------------------------
# Gate 1: Audit of Lane 241 Theorem 4.1 (Acyclic + Kernel-Perfect)
# ---------------------------------------------------------------------------

def gate1_audit_thm41():
    # 1a. Explicit 4v sharpness witness: digon {0,1} in U with zero in-neighbors from T={2,3}
    out4, inn4 = make_adj(4, [(0, 1), (1, 0), (0, 2), (1, 3), (2, 3)])
    assert is_source_free(4, inn4)
    U4, T4 = {0, 1}, {2, 3}
    assert is_acyclic(T4, out4, inn4)
    batch_move = {v for v in U4 if not (inn4[v] & T4)}
    assert batch_move == {0, 1}
    assert not is_acyclic(T4 | batch_move, out4, inn4), "Batch init must break acyclicity!"
    classes4 = [{u} for u in sorted(U4)] + [set(T4)]
    K_k, W, U_fin, T_fin, U0, T0, _ = run_theorem_3a(4, out4, inn4, classes4)
    Q2 = find_out_kernel(W, out4, inn4)
    assert Q2 is not None and verify_strong_p(4, out4, K_k, Q2)

    # 1b. 180 adversarial Acyclic + Kernel-Perfect SF digraphs
    rng = random.Random(24301)
    configs = [
        ('symmetric', 'acyclic', 'digon_U_no_in_T', 45),
        ('bipartite', 'acyclic', 'c4_U_no_in_T', 45),
        ('layered_kp', 'acyclic', 'sinks_nonsc', 45),
        ('symmetric', 'acyclic', None, 45),
    ]
    total = 0
    for modeU, modeT, gadget, cnt in configs:
        for _ in range(cnt):
            n, out, inn, U, T = gen_two_kp_sf(rng, modeU, modeT, n_min=6, n_max=12, force_gadget=gadget)
            assert is_acyclic(T, out, inn)
            classes = [{u} for u in sorted(U)] + [set(T)]
            K_k, W, U_fin, T_fin, U0, T0, _ = run_theorem_3a(n, out, inn, classes)
            U_stay = U_fin & U0
            P_all = U_fin & T0
            for u in U_stay:
                assert not (out[u] & P_all), "Theorem 4.1 zero-arc U0->P_all invariant failed!"
            Q2 = find_out_kernel(W, out, inn)
            assert Q2 is not None, "D[W] failed to have an out-kernel!"
            assert verify_strong_p(n, out, K_k, Q2), "Theorem 4.1 failed Strong-P!"
            total += 1
    print(f"[Gate 1 PASS] Audited Lane 241 Theorem 4.1 (Acyclic+KP): 4v batch-vs-seq sharpness witness + {total}/{total} adversarial SF digraphs (digons/C4 in U with 0 in-nbrs from T, sinks, non-SC, symmetric) -> 100% Strong-P.")


# ---------------------------------------------------------------------------
# Gate 2: Audit of Thm 3.D, 39v Conj 3.2 Refutation, Paley P_7, Thm 4.2
# ---------------------------------------------------------------------------

def gate2_audit_l241_other():
    n39 = 39
    V39 = [set(), set(), set()]
    edges39 = set()
    for i in range(3):
        j = (i + 1) % 3
        l = (i + 2) % 3
        r_i = 13 * i + 0
        a_i = 13 * i + 1
        b_i = 13 * i + 2
        c_i = 13 * i + 3
        r_j = 13 * j + 0
        r_l = 13 * l + 0
        V39[i].update([r_i, a_i, b_i])
        V39[j].add(c_i)
        edges39.add((r_i, r_j))
        edges39.update([(a_i, b_i), (b_i, c_i), (c_i, a_i)])
        edges39.update([(r_l, a_i), (r_l, b_i), (r_l, c_i)])
        for t in range(9):
            s = 13 * i + 4 + t
            V39[j].add(s)
            edges39.add((r_i, s))

    out39, inn39 = make_adj(n39, edges39)
    assert is_source_free(n39, inn39)
    for c in range(3):
        assert is_acyclic(V39[c], out39, inn39)

    rot_stats = []
    for rot in range(3):
        order = [V39[(rot + 1) % 3], V39[(rot + 2) % 3], V39[rot]]
        K_k, W, U_fin, T_fin, _, _, _ = run_theorem_3a(n39, out39, inn39, order)
        assert len(K_k) > n39 // 2, f"Expected |K_k| > 19, got {len(K_k)}"
        j = (rot + 1) % 3
        c3 = {13 * j + 1, 13 * j + 2, 13 * j + 3}
        assert c3.issubset(W)
        for v in c3:
            assert (inn39[v] & W).issubset(c3), "c3 must be a source SCC of D[W]!"
        assert find_out_kernel(c3, out39, inn39) is None
        rot_stats.append((len(K_k), len(W)))

    Q_small = {0, 1} | set(range(13 * 2 + 4, 13 * 2 + 13))
    assert verify_qk(n39, out39, Q_small) and 2 * len(Q_small) <= n39

    # 2b. Paley P_7: (1,2)-dicolorable, satisfies D_2 & SQK, FAILS Strong-P (max 1-dom = 6/7)
    edges_p7 = [(u, v) for u in range(7) for v in range(7) if (v - u) % 7 in (1, 2, 4)]
    out_p7, inn_p7 = make_adj(7, edges_p7)
    assert is_source_free(7, inn_p7)
    I_p7, A_p7, B_p7 = {0}, {1, 2, 3}, {4, 5, 6}
    assert is_independent(I_p7, out_p7)
    assert is_acyclic(A_p7, out_p7, inn_p7) and is_acyclic(B_p7, out_p7, inn_p7)
    for v in range(7):
        assert verify_qk(7, out_p7, {v})
    assert verify_d2(7, out_p7, {0}, {1})
    max_cov = 0
    for i in range(7):
        for j in range(i + 1, 7):
            cov = len(dom1({i}, out_p7) | dom1({j}, out_p7))
            if cov > max_cov:
                max_cov = cov
    assert max_cov == 6, f"Expected max 1-dom coverage 6/7 on P_7, got {max_cov}"

    # 2c. Audit Theorem 4.2 (3-Color Kernel-Peeling Reduction) on 150 random 3-dicolorable SF digraphs
    rng = random.Random(24302)
    qual = 0
    for _ in range(150):
        while True:
            n = rng.randint(6, 14)
            cls = [rng.randint(0, 2) for _ in range(n)]
            if len(set(cls)) < 3:
                continue
            edges = set()
            p = rng.uniform(0.15, 0.45)
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    if cls[i] == cls[j] and i > j:
                        continue
                    if rng.random() < p:
                        edges.add((i, j))
            out, inn = make_adj(n, edges)
            if is_source_free(n, inn):
                break
        V3 = {v for v in range(n) if cls[v] == 2}
        K3 = out_kernel_dag(V3, out, inn)
        N_in_K3 = set().union(*(inn[u] for u in K3)) if K3 else set()
        N_out_K3 = set().union(*(out[u] for u in K3)) if K3 else set()
        R = set(range(n)) - K3 - N_in_K3 - N_out_K3
        if N_in_K3.issubset(dom2(K3, out)) and all(inn[v] & R for v in R) and 2 * len(K3) + len(R) <= n:
            qual += 1
            if R:
                rlist = sorted(R)
                idx = {v: i for i, v in enumerate(rlist)}
                r_edges = [(idx[u], idx[v]) for u in rlist for v in (out[u] & R)]
                out_r, inn_r = make_adj(len(rlist), r_edges)
                U_r = {idx[v] for v in rlist if cls[v] == 0}
                T_r = {idx[v] for v in rlist if cls[v] == 1}
                K_r, Q2_r, _, _, _, _, _ = run_two_kp_block_swap(len(rlist), out_r, inn_r, U_r, T_r)
                Q_r_idx = K_r if len(K_r) <= len(Q2_r) else Q2_r
                Q_R = {rlist[i] for i in Q_r_idx}
            else:
                Q_R = set()
            Q_full = K3 | Q_R
            assert verify_qk(n, out, Q_full) and 2 * len(Q_full) <= n
    assert qual > 0
    print(f"[Gate 2 PASS] Audited Thm 3.D, 39v Z_3-sym Conj 3.2 refutation (rotations |K|,|W|={rot_stats}, small QK |Q|={len(Q_small)}<=19), Paley P_7 (max 1-dom={max_cov}/7), and Thm 4.2 ({qual}/150 qualifying -> 100% small QK).")


# ---------------------------------------------------------------------------
# Gate 3: NEW Theorem 2.1 (Universal No-U->T->U WITHOUT Acyclicity)
# ---------------------------------------------------------------------------

def gate3_new_thm21_no_utu():
    rng = random.Random(24303)
    tested = 0
    max_steps = 0
    for modeU, modeT, cnt in [
        ('bipartite', 'bipartite', 100),
        ('symmetric', 'symmetric', 100),
        ('layered_kp', 'bipartite', 50),
        ('bipartite', 'layered_kp', 50),
    ]:
        for _ in range(cnt):
            n, out, inn, U, T = gen_two_kp_sf(rng, modeU, modeT, n_min=5, n_max=12)
            K2, Q2, _, _, _, _, steps = run_two_kp_block_swap(n, out, inn, U, T, rng=rng)
            assert verify_strong_p(n, out, K2, Q2)
            max_steps = max(max_steps, steps)
            tested += 1
    print(f"[Gate 3 PASS] NEW Theorem 2.1 (Universal No-U->T->U without acyclicity): {tested}/{tested} Two-KP SF digraphs (randomized kernels K2 & subsets P, digons & C4/C6 in BOTH U and T) -> 0 violations, max_steps={max_steps}, 100% Strong-P.")


# ---------------------------------------------------------------------------
# Gate 4: NEW Theorem 2.2 (Two-Kernel-Perfect Partition => Strong-P & SQK)
# ---------------------------------------------------------------------------

def gate4_new_thm22_two_kp():
    rng = random.Random(24304)
    families = [
        ('bipartite', 'bipartite', None, 60),
        ('symmetric', 'symmetric', None, 60),
        ('symmetric', 'bipartite', 'digon_U_no_in_T', 60),
        ('layered_kp', 'layered_kp', 'sinks_nonsc', 60),
    ]
    total = 0
    for modeU, modeT, gadget, cnt in families:
        for _ in range(cnt):
            n, out, inn, U, T = gen_two_kp_sf(rng, modeU, modeT, n_min=6, n_max=13, force_gadget=gadget)
            K2, Q2, _, _, _, _, _ = run_two_kp_block_swap(n, out, inn, U, T)
            assert verify_strong_p(n, out, K2, Q2)
            total += 1

    edges_k5 = [(i, j) for i in range(5) for j in range(5) if i != j]
    out5, inn5 = make_adj(5, edges_k5)
    K2, Q2, _, _, _, _, _ = run_two_kp_block_swap(5, out5, inn5, set(), set(range(5)))
    assert verify_strong_p(5, out5, K2, Q2)
    total += 1
    print(f"[Gate 4 PASS] NEW Theorem 2.2 (Two-KP Partition => Strong-P & SQK): {total}/{total} adversarial SF digraphs across 4 Two-KP families + U=empty K_5^<-> -> 100% Strong-P.")


# ---------------------------------------------------------------------------
# Gate 5: NEW Theorem 3.1 (Single-Vertex Extension of Source-Free Two-KP => D_2 & SQK)
# ---------------------------------------------------------------------------

def solve_single_vertex_ext_sf_twokp(n, out, inn, v, U_h, T_h):
    H_verts = sorted(set(range(n)) - {v})
    idx = {u: i for i, u in enumerate(H_verts)}
    h_edges = [(idx[a], idx[b]) for a in H_verts for b in (out[a] & set(H_verts))]
    out_h, inn_h = make_adj(len(H_verts), h_edges)
    assert is_source_free(len(H_verts), inn_h), "H must be source-free!"
    K2_i, Q2_i, U_i, T_i, _, _, _ = run_two_kp_block_swap(
        len(H_verts), out_h, inn_h,
        {idx[u] for u in U_h}, {idx[u] for u in T_h}
    )
    Q1_H = {H_verts[i] for i in K2_i}
    Q2_H = {H_verts[i] for i in Q2_i}
    U_fin = {H_verts[i] for i in U_i}
    T_fin = {H_verts[i] for i in T_i}

    v_in_q1 = v in dom2(Q1_H, out)
    v_in_q2 = v in dom2(Q2_H, out)
    assert v_in_q1 or v_in_q2, "v must be 2-dominated by at least one of Q1_H, Q2_H!"

    if v_in_q1 and v_in_q2:
        assert verify_d2(n, out, Q1_H, Q2_H)
        return Q1_H, Q2_H, 'direct_D2'
    elif not v_in_q2:
        assert not (inn[v] & U_fin), "U_fin -> v must be empty!"
        Q1, Q2, _, _, _, _, _ = run_two_kp_block_swap(n, out, inn, U_fin | {v}, T_fin)
        assert verify_strong_p(n, out, Q1, Q2)
        return Q1, Q2, 'TwoKP_U_plus_v'
    else:
        assert not (inn[v] & T_fin), "T_fin -> v must be empty!"
        Q1, Q2, _, _, _, _, _ = run_two_kp_block_swap(n, out, inn, U_fin, T_fin | {v})
        assert verify_strong_p(n, out, Q1, Q2)
        return Q1, Q2, 'TwoKP_T_plus_v'


def gate5_new_thm31_single_vertex_d2():
    edges_p7 = [(u, v) for u in range(7) for v in range(7) if (v - u) % 7 in (1, 2, 4)]
    out_p7, inn_p7 = make_adj(7, edges_p7)
    Q1, Q2, br = solve_single_vertex_ext_sf_twokp(7, out_p7, inn_p7, 0, {1, 2, 3}, {4, 5, 6})
    assert br == 'direct_D2' and verify_d2(7, out_p7, Q1, Q2)

    rng = random.Random(24305)
    branches = {'direct_D2': 0, 'TwoKP_U_plus_v': 0, 'TwoKP_T_plus_v': 0}
    for trial in range(200):
        modeU = rng.choice(['acyclic', 'bipartite', 'symmetric'])
        modeT = rng.choice(['acyclic', 'bipartite', 'symmetric'])
        nh, out_h, inn_h, U_h, T_h = gen_two_kp_sf(rng, modeU, modeT, n_min=5, n_max=11)
        n = nh + 1
        v = nh
        edges = {(a, b) for a in range(nh) for b in out_h[a]}
        bias = trial % 3
        p_v = rng.uniform(0.2, 0.5)
        for u in range(nh):
            if rng.random() < p_v:
                edges.add((v, u))
            if bias == 0:
                if rng.random() < p_v:
                    edges.add((u, v))
            elif bias == 1:
                if u in T_h and rng.random() < 0.5:
                    edges.add((u, v))
            else:
                if u in U_h and rng.random() < 0.5:
                    edges.add((u, v))
        if not any(b == v for (_, b) in edges):
            edges.add((rng.randrange(nh), v))
        out, inn = make_adj(n, edges)
        Q1, Q2, br = solve_single_vertex_ext_sf_twokp(n, out, inn, v, U_h, T_h)
        assert verify_d2(n, out, Q1, Q2)
        branches[br] += 1

    assert all(cnt > 0 for cnt in branches.values()), f"Expected all 3 branches hit, got {branches}"
    print(f"[Gate 5 PASS] NEW Theorem 3.1 (Single-Vertex + SF Two-KP => D_2 & SQK): Paley P_7 + 200/200 adversarial SF digraphs -> 100% D_2 (branches={branches}).")


# ---------------------------------------------------------------------------
# Gate 6: NEW Theorem 3.2 (Arbitrary Independent I + SF Two-KP H criterion + S_0 != empty trichotomy)
# ---------------------------------------------------------------------------

def gate6_new_thm32_general_I():
    rng = random.Random(24306)
    direct_d2 = 0
    strong_p_i0_empty = 0
    total_sf_h = 0

    for _ in range(150):
        nh, out_h, inn_h, U_h, T_h = gen_two_kp_sf(rng, 'bipartite', 'bipartite', n_min=5, n_max=10)
        kI = rng.randint(2, 4)
        n = nh + kI
        I_set = set(range(nh, n))
        edges = {(a, b) for a in range(nh) for b in out_h[a]}
        p_v = rng.uniform(0.15, 0.45)
        for iv in I_set:
            for u in range(nh):
                if rng.random() < p_v:
                    edges.add((iv, u))
                if rng.random() < p_v:
                    edges.add((u, iv))
            if not any(b == iv for (_, b) in edges):
                edges.add((rng.randrange(nh), iv))
        out, inn = make_adj(n, edges)
        assert is_source_free(n, inn)

        K2_h, Q2_h, U_fin, T_fin, _, _, _ = run_two_kp_block_swap(nh, out_h, inn_h, U_h, T_h)
        I1 = I_set - dom2(K2_h, out)
        I2 = I_set - dom2(Q2_h, out)
        I0 = I_set - I1 - I2
        assert not (I1 & I2), "I1 cap I2 must be empty!"
        for iv in I1:
            assert not (inn[iv] & T_fin), "T_fin -> I1 must be empty!"
        for iv in I2:
            assert not (inn[iv] & U_fin), "U_fin -> I2 must be empty!"

        if not I1 and not I2:
            assert verify_d2(n, out, K2_h, Q2_h)
            direct_d2 += 1
        elif not I0:
            Q1, Q2, _, _, _, _, _ = run_two_kp_block_swap(n, out, inn, U_fin | I2, T_fin | I1)
            assert verify_strong_p(n, out, Q1, Q2)
            strong_p_i0_empty += 1
        total_sf_h += 1

    s0_tested = 0
    s0_resolved_by_twokp_or_direct = 0
    s0_residual_exact = 0
    while s0_tested < 100:
        n = rng.randint(6, 11)
        nh = n - 1
        v = nh
        ku = rng.randint(2, nh - 2)
        U_h, T_h = set(range(ku)), set(range(ku, nh))
        edges = set()
        add_kp_subgraph(edges, U_h, 'acyclic', rng, 0.35)
        add_kp_subgraph(edges, T_h, 'acyclic', rng, 0.35)
        for u in U_h:
            for t in T_h:
                if rng.random() < 0.25:
                    edges.add((u, t))
                if rng.random() < 0.25:
                    edges.add((t, u))
        edges = {(a, b) for (a, b) in edges if b != 0}
        edges.add((v, 0))
        for u in range(nh):
            if u != 0 and rng.random() < 0.25:
                edges.add((v, u))
            if rng.random() < 0.25:
                edges.add((u, v))
        out, inn = make_adj(n, edges)
        if not is_source_free(n, inn):
            continue
        out_h = [out[i] & set(range(nh)) for i in range(nh)]
        inn_h = [inn[i] & set(range(nh)) for i in range(nh)]
        S0 = {u for u in range(nh) if not inn_h[u]}
        assert S0
        s0_tested += 1
        K2_h, Q2_h, U_fin, T_fin, _, _, _ = run_two_kp_block_swap(nh, out_h, inn_h, U_h, T_h, freeze_S0=S0)
        if not (inn[v] & U_fin):
            Q1, Q2, _, _, _, _, _ = run_two_kp_block_swap(n, out, inn, U_fin | {v}, T_fin)
            assert verify_strong_p(n, out, Q1, Q2)
            s0_resolved_by_twokp_or_direct += 1
        elif not (inn[v] & T_fin):
            Q1, Q2, _, _, _, _, _ = run_two_kp_block_swap(n, out, inn, U_fin, T_fin | {v})
            assert verify_strong_p(n, out, Q1, Q2)
            s0_resolved_by_twokp_or_direct += 1
        elif verify_qk(n, out, K2_h) and verify_qk(n, out, Q2_h):
            assert verify_d2(n, out, K2_h, Q2_h)
            s0_resolved_by_twokp_or_direct += 1
        else:
            assert verify_qk(n, out, Q2_h)
            assert not (inn[v] & K2_h)
            assert (inn[v] & U_fin) and (inn[v] & (T_fin - K2_h))
            s0_residual_exact += 1

    print(f"[Gate 6 PASS] NEW Theorem 3.2: {total_sf_h}/{total_sf_h} arbitrary-I + SF Two-KP invariants verified (direct_D2={direct_d2}, I0=empty Strong-P={strong_p_i0_empty}); S_0!=empty trichotomy 100/100 exact (resolved={s0_resolved_by_twokp_or_direct}, exact_residual={s0_residual_exact}).")


if __name__ == "__main__":
    gate1_audit_thm41()
    gate2_audit_l241_other()
    gate3_new_thm21_no_utu()
    gate4_new_thm22_two_kp()
    gate5_new_thm31_single_vertex_d2()
    gate6_new_thm32_general_I()
    print("\nALL 6 GATES PASSED (exit 0).")
