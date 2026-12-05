#!/usr/bin/env python3
"""
SQK Lane 265 — Self-Contained Exact Integer / fractions.Fraction Verification Suite
Gates:
  1. Target 1.1: Theorem A (Strong-P + NEW FSP* strengthening) on 150 SF digraphs + Sink-Part Lift counterexample.
  2. Target 1.2: Theorem B (Safe-Feedback FSP Lift) on D15_SC + 120 diverse SF digraphs.
  3. Target 1.3: D15_SC exact 56 QKs, min FSP support size = 4 (algebraic + exhaustive + E|Q|=17/4 witness),
                 and L-Force(u) validity & benchmark audit (W7_Pure, P_7, D15_SC).
  4. Target 2.1: NEW Theorem D (Universal Independent-Plus-Out-Kernel Strong-P & FSP) on 500 diverse SF digraphs
                 + NEW Lemma 2.1 (Universal I-Residual QK Lift) on 100 SF digraphs.
  5. Target 2.2: Exact Fraction FSP & Strong-P on 200 hard (1,2)-dicolorable SF digraphs without Safe-Feedback.
  6. Target 3:   Adversarial audit of L-Pure + L-Seed-S_v + L-Force on OK-free sink-free SC digraphs:
                 (a) 12v 2hub12 (strictly misses (0,1), degrades t* from 6/7 to 5/6 under peeled & unpeeled L-Force),
                 (b) 11v OK-free SC D_adv11 (valid FSP dist mu_{R_0} on R_0=C_4 yields 0 valid L-Force(0) QKs).
"""

import random
from fractions import Fraction
from itertools import combinations


def make_digraph(n, arcs):
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out_adj[u].add(v)
            in_adj[v].add(u)
    return n, out_adj, in_adj


def is_sf(n, in_adj):
    return all(len(in_adj[v]) > 0 for v in range(n))


def is_sink_free(n, out_adj):
    return all(len(out_adj[v]) > 0 for v in range(n))


def is_sc(n, out_adj):
    for s in range(n):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in out_adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


def closed_out(n, out_adj, S):
    res = set(S)
    for u in S:
        res |= out_adj[u]
    return res


def two_out(n, out_adj, S):
    return closed_out(n, out_adj, closed_out(n, out_adj, S))


def is_indep(out_adj, S):
    S = set(S)
    return all(not (out_adj[u] & S) for u in S)


def is_qk(n, out_adj, S):
    return is_indep(out_adj, S) and len(two_out(n, out_adj, S)) == n


def is_out_kernel(n, out_adj, S):
    return is_indep(out_adj, S) and len(closed_out(n, out_adj, S)) == n


def all_qks(n, out_adj):
    out_m = [0] * n
    in_m = [0] * n
    for u in range(n):
        for v in out_adj[u]:
            out_m[u] |= (1 << v)
            in_m[v] |= (1 << u)
    adj_m = [out_m[u] | in_m[u] | (1 << u) for u in range(n)]
    full = (1 << n) - 1
    qks = []

    def dfs(idx, cur_mask, avail_mask):
        if idx == n:
            c1 = cur_mask
            m = cur_mask
            while m:
                lb = m & -m
                c1 |= out_m[lb.bit_length() - 1]
                m ^= lb
            c2 = c1
            m = c1
            while m:
                lb = m & -m
                c2 |= out_m[lb.bit_length() - 1]
                m ^= lb
            if c2 == full:
                qks.append(tuple(i for i in range(n) if (cur_mask >> i) & 1))
            return
        dfs(idx + 1, cur_mask, avail_mask)
        if (avail_mask >> idx) & 1:
            dfs(idx + 1, cur_mask | (1 << idx), avail_mask & ~adj_m[idx])

    dfs(0, 0, full)
    return qks


def has_out_kernel(n, out_adj):
    for q in all_qks(n, out_adj):
        if len(closed_out(n, out_adj, q)) == n:
            return True, q
    return False, None


def induced_sub(n, out_adj, keep_set):
    verts = sorted(keep_set)
    idx = {v: i for i, v in enumerate(verts)}
    arcs = [(idx[u], idx[v]) for u in verts for v in out_adj[u] if v in idx]
    return verts, make_digraph(len(verts), arcs)


def sf_core(n, out_adj, keep_set):
    S = set(keep_set)
    while True:
        in_deg = {v: 0 for v in S}
        for u in S:
            for v in out_adj[u]:
                if v in S:
                    in_deg[v] += 1
        srcs = {v for v, d in in_deg.items() if d == 0}
        if not srcs:
            break
        S -= srcs
    return S


def exact_fsp_lp(n, out_adj, qks, fsp_star=False):
    """Exact Fraction two-phase simplex solver with Bland's rule."""
    m_q = len(qks)
    if m_q == 0:
        return None, None, None, None
    num_rows = n + 2
    col_t = m_q
    col_sv0 = m_q + 1
    col_ssz = m_q + n + 1
    num_vars = m_q + n + 2

    A = [[Fraction(0)] * num_vars for _ in range(num_rows)]
    b = [Fraction(0)] * num_rows
    for j, q in enumerate(qks):
        qset = set(q)
        c1 = closed_out(n, out_adj, qset)
        for v in range(n):
            if fsp_star:
                if v in qset:
                    A[v][j] = Fraction(-2)
                elif v in c1:
                    A[v][j] = Fraction(-1)
            else:
                if v in c1:
                    A[v][j] = Fraction(-1)
        A[n][j] = Fraction(len(q))
        A[n + 1][j] = Fraction(1)
    for v in range(n):
        A[v][col_t] = Fraction(1)
        A[v][col_sv0 + v] = Fraction(1)
    A[n][col_ssz] = Fraction(1)
    b[n] = Fraction(n, 2)
    b[n + 1] = Fraction(1)

    col_art = num_vars
    total_cols = num_vars + 1
    T = [row + [Fraction(0), b[i]] for i, row in enumerate(A)]
    T[n + 1][col_art] = Fraction(1)
    basis = [col_sv0 + v for v in range(n)] + [col_ssz, col_art]

    def pivot(tab, bas, r, c):
        piv = tab[r][c]
        row_r = [val / piv for val in tab[r]]
        tab[r] = row_r
        for i in range(len(tab)):
            if i != r and tab[i][c] != 0:
                fac = tab[i][c]
                tab[i] = [tab[i][j] - fac * row_r[j] for j in range(len(row_r))]
        bas[r] = c

    def simplex(tab, bas, obj_row_idx, max_cols):
        while True:
            enter = -1
            for j in range(max_cols):
                if tab[obj_row_idx][j] > 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(num_rows):
                aij = tab[i][enter]
                if aij > 0:
                    ratio = tab[i][-1] / aij
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and bas[i] < bas[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return False
            pivot(tab, bas, leave, enter)

    obj1 = [Fraction(0)] * (total_cols + 1)
    obj1[col_art] = Fraction(-1)
    for j in range(total_cols + 1):
        obj1[j] += T[n + 1][j]
    T.append(obj1)
    simplex(T, basis, num_rows, total_cols)
    if T[num_rows][-1] < 0:
        return None, None, None, None

    if col_art in basis:
        r = basis.index(col_art)
        for j in range(num_vars):
            if T[r][j] != 0:
                pivot(T, basis, r, j)
                break

    T2 = [row[:col_art] + [row[-1]] for row in T[:num_rows]]
    obj2 = [Fraction(0)] * (num_vars + 1)
    obj2[col_t] = Fraction(1)
    for i, bcol in enumerate(basis):
        if obj2[bcol] != 0:
            fac = obj2[bcol]
            for j in range(num_vars + 1):
                obj2[j] -= fac * T2[i][j]
    T2.append(obj2)
    simplex(T2, basis, num_rows, num_vars)

    sol = [Fraction(0)] * num_vars
    for i, bcol in enumerate(basis):
        sol[bcol] = T2[i][-1]
    t_opt = sol[col_t]
    weights = {qks[j]: sol[j] for j in range(m_q) if sol[j] > 0}
    dual_w = [-T2[num_rows][col_sv0 + v] for v in range(n)]
    dual_lam = -T2[num_rows][col_ssz]
    return t_opt, weights, dual_w, dual_lam


def verify_fsp_dist(n, out_adj, dist):
    """Directly verify an exact Fraction FSP distribution dict {tuple(Q): Fraction(p)}."""
    assert sum(dist.values()) == 1, "Weights do not sum to 1"
    assert all(p >= 0 for p in dist.values()), "Negative weight"
    exp_sz = Fraction(0)
    cov = [Fraction(0)] * n
    for q, p in dist.items():
        assert is_qk(n, out_adj, q), f"{q} is not a valid QK"
        exp_sz += p * len(q)
        for v in closed_out(n, out_adj, q):
            cov[v] += p
    assert exp_sz <= Fraction(n, 2), f"E|Q|={exp_sz} > {n}/2"
    min_cov = min(cov)
    assert min_cov >= Fraction(1, 2), f"min_cov={min_cov} < 1/2"
    return exp_sz, min_cov


def build_P7():
    return make_digraph(7, [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)])


def build_D15_SC():
    arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    for i in range(7):
        arcs.append((i, i + 7))
        arcs.append((i + 7, 14))
    arcs.append((14, 0))
    for i in range(1, 7):
        arcs.append((i, 14))
    return make_digraph(15, arcs)


def gen_lifts(n, out_adj, in_adj):
    V = set(range(n))
    lp, ls, lfp, lfu = set(), set(), set(), set()
    for v in range(n):
        Av = closed_out(n, out_adj, {v})
        # L-Pure(v)
        R = sf_core(n, out_adj, V - Av)
        if not R:
            if is_qk(n, out_adj, (v,)):
                lp.add((v,))
        else:
            verts, (nr, outR, _) = induced_sub(n, out_adj, R)
            for qr_idx in all_qks(nr, outR):
                qr = {verts[i] for i in qr_idx}
                cand = tuple(sorted(qr if (qr & in_adj[v]) else (qr | {v})))
                if is_qk(n, out_adj, cand):
                    lp.add(cand)
        # L-Seed-S_v(v)
        rem = V - Av
        Sv = {x for x in rem if not (in_adj[x] & rem)}
        Bv = Av | closed_out(n, out_adj, Sv)
        R2 = sf_core(n, out_adj, V - Bv)
        if not R2:
            q0 = set(Sv)
            cand = tuple(sorted(q0 if (q0 & in_adj[v]) else (q0 | {v})))
            if is_qk(n, out_adj, cand):
                ls.add(cand)
        else:
            verts, (nr, outR, _) = induced_sub(n, out_adj, R2)
            for qr_idx in all_qks(nr, outR):
                q0 = Sv | {verts[i] for i in qr_idx}
                cand = tuple(sorted(q0 if (q0 & in_adj[v]) else (q0 | {v})))
                if is_qk(n, out_adj, cand):
                    ls.add(cand)
        # L-Force(v) peeled and unpeeled
        Bu = Av | in_adj[v]
        rem_u = V - Bu
        Ru = sf_core(n, out_adj, rem_u)
        for target, Sset in [(Ru, lfp), (rem_u, lfu)]:
            if not target:
                if is_qk(n, out_adj, (v,)):
                    Sset.add((v,))
            else:
                verts, (nr, outR, _) = induced_sub(n, out_adj, target)
                for qr_idx in all_qks(nr, outR):
                    cand = tuple(sorted({v} | {verts[i] for i in qr_idx}))
                    if is_qk(n, out_adj, cand):
                        Sset.add(cand)
    return lp, ls, lfp, lfu


# =========================================================================
# GATE 1: Target 1.1 — Theorem A (+ NEW FSP* Strengthening & Sink-Part CE)
# =========================================================================
def gate1_theorem_a():
    rng = random.Random(26501)
    edge_stats = {"gt_half": 0, "eq_half": 0, "q2_eq_k": 0, "has_digon": 0, "has_sink": 0, "non_sc": 0}
    for trial in range(150):
        if trial < 50:
            nH, outH, _ = build_P7()
            k = rng.randint(1, 10)
        elif trial < 75:
            # Force |K| = n/2 or |K| > n/2
            nH = rng.randint(3, 6)
            arcsH = [(u, v) for u in range(nH) for v in range(nH) if u != v and rng.random() < 0.35]
            nH, outH, _ = make_digraph(nH, arcsH)
            k = nH if trial % 2 == 0 else nH + rng.randint(1, 4)
        elif trial < 100:
            # Disconnected 2-component SF digraphs
            nH = 6
            arcsH = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
            nH, outH, _ = make_digraph(nH, arcsH)
            k = 4
        else:
            nH = rng.randint(3, 7)
            arcsH = [(u, v) for u in range(nH) for v in range(nH) if u != v and rng.random() < 0.35]
            nH, outH, _ = make_digraph(nH, arcsH)
            k = rng.randint(1, 6)
        n = k + nH
        arcs = [(u + k, v + k) for u in range(nH) for v in outH[u]]
        if 75 <= trial < 100:
            # Keep 2 disconnected components: K0={0,1}<->H0={4,5,6}, K1={2,3}<->H1={7,8,9}
            for h in [4, 5, 6]:
                arcs.append((rng.choice([0, 1]), h))
            for h in [7, 8, 9]:
                arcs.append((rng.choice([2, 3]), h))
            for x in [0, 1]:
                arcs.append((rng.choice([4, 5, 6]), x))
            for x in [2, 3]:
                arcs.append((rng.choice([7, 8, 9]), x))
        else:
            for h in range(k, n):
                arcs.append((rng.randrange(k), h))
                for x in range(k):
                    if rng.random() < 0.2:
                        arcs.append((x, h))
            for x in range(k):
                arcs.append((rng.randrange(k, n), x))
                for h in range(k, n):
                    if rng.random() < 0.2:
                        arcs.append((h, x))
        n, outD, inD = make_digraph(n, arcs)
        assert is_sf(n, inD)
        K = set(range(k))
        assert is_out_kernel(n, outD, K)
        Q2 = {next(x for x in K if h in outD[x]) for h in range(k, n)}
        assert is_qk(n, outD, K) and is_qk(n, outD, Q2)
        assert len(K) + len(Q2) <= n
        assert len(closed_out(n, outD, K) | closed_out(n, outD, Q2)) == n
        # Verify FSP* (2 p_v + q_v >= 1 for all v)
        c1K = closed_out(n, outD, K)
        c1Q2 = closed_out(n, outD, Q2)
        for v in range(n):
            pv = Fraction((1 if v in K else 0) + (1 if v in Q2 else 0), 2)
            qv = Fraction((1 if (v in c1K and v not in K) else 0) + (1 if (v in c1Q2 and v not in Q2) else 0), 2)
            assert 2 * pv + qv >= 1, f"FSP* failed at v={v}"
        if 2 * k > n: edge_stats["gt_half"] += 1
        if 2 * k == n: edge_stats["eq_half"] += 1
        if Q2 == K: edge_stats["q2_eq_k"] += 1
        if any(u in outD[v] for u in range(n) for v in outD[u]): edge_stats["has_digon"] += 1
        if not is_sink_free(n, outD): edge_stats["has_sink"] += 1
        if not is_sc(n, outD): edge_stats["non_sc"] += 1

    # Sink-part lift counterexample: D0 = C2 {0,1} -> k=2, S = {2} U P7 {3..9} with 2 <-> P7
    arcs_sp = [(0, 1), (1, 0), (0, 2), (1, 2)]
    for i in range(7):
        arcs_sp.append((2, 3 + i))
        arcs_sp.append((3 + i, 2))
        for d in (1, 2, 4):
            arcs_sp.append((3 + i, 3 + (i + d) % 7))
    nsp, outsp, insp = make_digraph(10, arcs_sp)
    assert is_sf(nsp, insp)
    # S = {2..9} is a sink-part with out-kernel K = {2}
    assert all(outsp[u].issubset(set(range(2, 10))) for u in range(2, 10))
    verts_S, (nS, outS, _) = induced_sub(nsp, outsp, set(range(2, 10)))
    assert is_out_kernel(nS, outS, {0})  # vertex 2
    # For every QK Q0 of D0 = C2 ({0} or {1}), R(Q0) = S \ N^+_D(Q0) = P7, which is OK-free!
    for q0 in [(0,), (1,)]:
        R_q0 = set(range(2, 10)) - closed_out(nsp, outsp, q0)
        assert R_q0 == set(range(3, 10))
        _, (nr, outR, _) = induced_sub(nsp, outsp, R_q0)
        assert not has_out_kernel(nr, outR)[0]
    print(f"[Gate 1 PASS] Theorem A + FSP* verified on 150/150 SF digraphs {edge_stats}; Sink-Part CE verified.")


# =========================================================================
# GATE 2: Target 1.2 — Theorem B (Safe-Feedback FSP Lift)
# =========================================================================
def theorem_b_lift(n, outD, inD, Iset, Hset, mu_H):
    """Constructive exact Fraction Theorem B lift."""
    # Check Safe-Feedback condition
    for qH in mu_H:
        qHset = set(qH)
        for x in Iset:
            if outD[x] & qHset:
                assert inD[x] & qHset, f"Safe-Feedback violated at x={x}, Q_H={qH}"
    # Compute p_A, p_B, p_C for each x in I
    pA = {x: Fraction(0) for x in Iset}
    pB = {x: Fraction(0) for x in Iset}
    pC = {x: Fraction(0) for x in Iset}
    q_info = {}
    for qH, prob in mu_H.items():
        c1 = closed_out(n, outD, qH)
        c2 = closed_out(n, outD, c1)
        A_q = Iset & c1
        B_q = (Iset - c1) & c2
        C_q = Iset - c2
        q_info[qH] = (A_q, B_q, C_q)
        for x in A_q: pA[x] += prob
        for x in B_q: pB[x] += prob
        for x in C_q: pC[x] += prob
    alpha = {}
    for x in Iset:
        assert pA[x] + pB[x] >= Fraction(1, 2)
        if pB[x] == 0 or pA[x] + pC[x] >= Fraction(1, 2):
            alpha[x] = Fraction(0)
        else:
            alpha[x] = (Fraction(1, 2) - pA[x] - pC[x]) / pB[x]
            assert Fraction(0) < alpha[x] < Fraction(1)
    # Coupled finite rational mixture over threshold u in [0, 1]
    mu_D = {}
    for qH, prob in mu_H.items():
        _, B_q, C_q = q_info[qH]
        thresholds = sorted({Fraction(0), Fraction(1)} | {alpha[x] for x in B_q})
        for i in range(len(thresholds) - 1):
            lo, hi = thresholds[i], thresholds[i + 1]
            w = prob * (hi - lo)
            if w == 0:
                continue
            S_u = {x for x in B_q if alpha[x] >= hi}
            Q = tuple(sorted(set(qH) | C_q | S_u))
            mu_D[Q] = mu_D.get(Q, Fraction(0)) + w
    return mu_D, pA, pB, pC, alpha


def gate2_theorem_b():
    # 2a. Recover D15_SC FSP via I'={7..13}, H'=P7 U {14}
    n15, out15, in15 = build_D15_SC()
    I15 = set(range(7, 14))
    H15 = set(range(7)) | {14}
    mu_H15 = {(i,): Fraction(1, 7) for i in range(7)}
    mu_D15, _, _, _, _ = theorem_b_lift(n15, out15, in15, I15, H15, mu_H15)
    exp15, min15 = verify_fsp_dist(n15, out15, mu_D15)
    assert exp15 == Fraction(4) and min15 == Fraction(4, 7)

    # 2b. 120 diverse SF digraphs hitting all 3 branches
    rng = random.Random(26502)
    branches = {"pB0": 0, "ge_half": 0, "lt_half": 0}
    for trial in range(120):
        # Build SF H (cycle/P7/random SF) with exact FSP mu_H
        if trial < 40:
            nH, outH, inH = build_P7()
            mu_H = {(i,): Fraction(1, 7) for i in range(7)}
        else:
            nH = rng.randint(3, 6)
            arcsH = [(i, (i + 1) % nH) for i in range(nH)]
            for u in range(nH):
                for v in range(nH):
                    if u != v and rng.random() < 0.25:
                        arcsH.append((u, v))
            nH, outH, inH = make_digraph(nH, arcsH)
            qksH = all_qks(nH, outH)
            tH, mu_H, _, _ = exact_fsp_lp(nH, outH, qksH)
            assert tH is not None and tH >= Fraction(1, 2)
        nI = rng.randint(1, 5)
        n = nH + nI
        arcs = [(u, v) for u in range(nH) for v in outH[u]]
        for x in range(nH, n):
            # At least 1 in-arc from H
            h0 = rng.randrange(nH)
            arcs.append((h0, x))
            for h in range(nH):
                if rng.random() < 0.25:
                    arcs.append((h, x))
            # Digon-back arcs (safe feedback!)
            in_x = [u for u, v in arcs if v == x]
            for h in in_x:
                if rng.random() < 0.5:
                    arcs.append((x, h))
        n, outD, inD = make_digraph(n, arcs)
        assert is_sf(n, inD)
        mu_D, pA, pB, pC, _ = theorem_b_lift(n, outD, inD, set(range(nH, n)), set(range(nH)), mu_H)
        verify_fsp_dist(n, outD, mu_D)
        for x in range(nH, n):
            if pB[x] == 0: branches["pB0"] += 1
            elif pA[x] + pC[x] >= Fraction(1, 2): branches["ge_half"] += 1
            else: branches["lt_half"] += 1
    assert all(v > 0 for v in branches.values())
    print(f"[Gate 2 PASS] Theorem B verified on D15_SC (E|Q|=4, cov=4/7) + 120/120 SF digraphs {branches}.")


# =========================================================================
# GATE 3: Target 1.3 — D15_SC Min Support Size = 4 & L-Force(u) Audit
# =========================================================================
def gate3_d15_and_lforce():
    # 3a. D15_SC: 56 QKs, no support <= 3 FSP, explicit support-4 FSP with E|Q|=17/4
    n15, out15, in15 = build_D15_SC()
    assert is_sf(n15, in15) and is_sink_free(n15, out15) and is_sc(n15, out15)
    qks15 = all_qks(n15, out15)
    assert len(qks15) == 56
    # Every QK has 14 not in Q and |Q cap P7| == 1
    for q in qks15:
        assert 14 not in q and len(set(q) & set(range(7))) == 1
    # Exhaustively verify no subset T of P7 of size <= 3 admits coverage >= 1/2 on P7
    n7, out7, in7 = build_P7()
    for k in (1, 2, 3):
        for T in combinations(range(7), k):
            t_sub, _, _, _ = exact_fsp_lp(7, out7, [(i,) for i in T])
            assert t_sub < Fraction(1, 2), f"Unexpected support-{k} FSP on P7: {T}"
    # Explicit uniform support-4 FSP on D15_SC with E|Q| = 17/4
    sup4_dist = {
        (0, 9, 10, 12, 13): Fraction(1, 4),
        (1, 7, 11, 13): Fraction(1, 4),
        (2, 7, 8, 12): Fraction(1, 4),
        (5, 8, 10, 11): Fraction(1, 4),
    }
    exp4, min4 = verify_fsp_dist(n15, out15, sup4_dist)
    assert exp4 == Fraction(17, 4) and min4 == Fraction(1, 2)

    # 3b. L-Force(u) audit on W7_Pure, P_7, D15_SC
    arcs_w7 = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3), (3, 4), (3, 5), (3, 6), (4, 0), (5, 0), (6, 0)]
    nw7, outw7, inw7 = make_digraph(7, arcs_w7)
    lp, ls, lfp, lfu = gen_lifts(nw7, outw7, inw7)
    assert exact_fsp_lp(nw7, outw7, sorted(lp))[0] == Fraction(0)
    assert exact_fsp_lp(nw7, outw7, sorted(lp | ls))[0] == Fraction(5, 6)
    assert exact_fsp_lp(nw7, outw7, sorted(lp | ls | lfp | lfu))[0] == Fraction(5, 6)

    for name, (nn, outD, inD), expected in [
        ("P_7", (n7, out7, in7), Fraction(4, 7)),
        ("D15_SC", (n15, out15, in15), Fraction(4, 7)),
    ]:
        lp, ls, lfp, lfu = gen_lifts(nn, outD, inD)
        t_all = exact_fsp_lp(nn, outD, sorted(lp | ls | lfp | lfu))[0]
        assert t_all == expected, f"{name}: got {t_all}, expected {expected}"
        # Verify exact validity boundary on every L-Force(u) candidate:
        V = set(range(nn))
        for u in range(nn):
            Bu = closed_out(nn, outD, {u}) | inD[u]
            rem = V - Bu
            if rem:
                verts, (nr, outR, _) = induced_sub(nn, outD, rem)
                for qr_idx in all_qks(nr, outR):
                    Q = {u} | {verts[i] for i in qr_idx}
                    assert is_indep(outD, Q)
                    cond = (inD[u] - closed_out(nn, outD, {u})).issubset(two_out(nn, outD, Q))
                    assert is_qk(nn, outD, Q) == cond
    print(f"[Gate 3 PASS] D15_SC min support=4 certified (E|Q|=17/4); L-Force validity & W7_Pure(5/6), P7(4/7), D15_SC(4/7) PASS.")


# =========================================================================
# GATE 4: Target 2.1 — NEW Theorem D (500 SF digraphs) & Lemma 2.1 (100)
# =========================================================================
def gate4_theorem_d():
    rng = random.Random(26504)
    passed = 0
    for trial in range(500):
        mode = trial % 5
        if mode == 0:
            nM, outM, _ = build_P7()
            nK, nI = rng.randint(1, 10), rng.randint(1, 8)
        elif mode == 1:
            nM = rng.randint(1, 4)
            arcsM = [(u, v) for u in range(nM) for v in range(nM) if u != v and rng.random() < 0.5]
            nM, outM, _ = make_digraph(nM, arcsM)
            nK, nI = rng.randint(nM + 2, nM + 8), rng.randint(1, 6)
        elif mode == 2:
            nM = rng.randint(2, 6)
            arcsM = [(u, v) for u in range(nM) for v in range(nM) if u != v and (u % 2 == v % 2) and rng.random() < 0.5]
            nM, outM, _ = make_digraph(nM, arcsM)
            nK, nI = rng.randint(2, 6), rng.randint(2, 6)
        elif mode == 3:
            nM, outM = 0, []
            nK, nI = rng.randint(1, 6), rng.randint(1, 6)
        else:
            nM = rng.randint(1, 6)
            arcsM = [(u, v) for u in range(nM) for v in range(nM) if u != v and rng.random() < 0.35]
            nM, outM, _ = make_digraph(nM, arcsM)
            nK, nI = rng.randint(1, 7), rng.randint(0, 7)

        n = nI + nK + nM
        I = list(range(nI))
        K = list(range(nI, nI + nK))
        M = list(range(nI + nK, n))
        arcs = [(u + nI + nK, v + nI + nK) for u in range(nM) for v in outM[u]]
        for m in M:
            arcs.append((rng.choice(K), m))
            for k in K:
                if rng.random() < 0.2: arcs.append((k, m))
        for m in M:
            for k in K:
                if rng.random() < 0.25: arcs.append((m, k))
        for x in I:
            for h in K + M:
                if rng.random() < 0.2: arcs.append((x, h))
                if rng.random() < 0.2: arcs.append((h, x))
        n, outD, inD = make_digraph(n, arcs)
        for x in I:
            if not inD[x]:
                src = rng.choice(K + M)
                outD[src].add(x); inD[x].add(src)
        for k in K:
            if not inD[k]:
                pool = I + M
                if not pool: continue
                src = rng.choice(pool)
                outD[src].add(k); inD[k].add(src)
        if not is_sf(n, inD):
            continue

        Iset, Kset, Mset = set(I), set(K), set(M)
        U = Iset - closed_out(n, outD, Kset)
        Q1 = (Kset - closed_out(n, outD, U)) | U
        targets = Mset | (Iset & closed_out(n, outD, Kset))
        Q0_star = {next(k for k in Kset if v in outD[k]) for v in targets}
        Q0_dstar = Q0_star | (Kset & closed_out(n, outD, U))

        assert is_qk(n, outD, Q1) and is_qk(n, outD, Q0_dstar)
        assert len(Q0_dstar) + len(Q1) <= n
        assert len(closed_out(n, outD, Q0_dstar) | closed_out(n, outD, Q1)) == n
        passed += 1
    assert passed == 500

    # Lemma 2.1 (Universal I-Residual QK Lift) on 100 SF digraphs
    lem_cnt = 0
    for _ in range(100):
        n = rng.randint(6, 10)
        nI = rng.randint(1, 4)
        arcs = []
        for u in range(n):
            for v in range(n):
                if u != v and not (u < nI and v < nI) and rng.random() < 0.28:
                    arcs.append((u, v))
        n, outD, inD = make_digraph(n, arcs)
        Iset = set(range(nI))
        R = set(range(n)) - closed_out(n, outD, Iset)
        if not R:
            assert is_qk(n, outD, Iset)
        else:
            verts, (nr, outR, _) = induced_sub(n, outD, R)
            qksR = all_qks(nr, outR)
            assert len(qksR) > 0
            qr = {verts[i] for i in qksR[0]}
            Q = qr | (Iset - closed_out(n, outD, qr))
            assert is_qk(n, outD, Q) and Iset.issubset(closed_out(n, outD, Q))
        lem_cnt += 1
    print(f"[Gate 4 PASS] NEW Theorem D verified on {passed}/500 diverse SF digraphs; Lemma 2.1 on {lem_cnt}/100.")


# =========================================================================
# GATE 5: Target 2.2 — 200 Hard (1,2)-Dicolorable SF Digraphs (No Safe-FB)
# =========================================================================
def gate5_12_dicolorable():
    rng = random.Random(26505)
    for label, force_H_sf in [("H SF, NO Safe-FB", True), ("src(H)!=empty, NO Safe-FB", False)]:
        tested = 0
        while tested < 100:
            nI, nH1, nH2 = rng.randint(2, 4), rng.randint(2, 4), rng.randint(2, 4)
            n = nI + nH1 + nH2
            I = list(range(nI))
            H1 = list(range(nI, nI + nH1))
            H2 = list(range(nI + nH1, n))
            H = H1 + H2
            arcs = []
            for grp in (H1, H2):
                for i in range(len(grp)):
                    for j in range(i + 1, len(grp)):
                        if rng.random() < 0.45:
                            arcs.append((grp[i], grp[j]))
            for u in H1:
                for v in H2:
                    if rng.random() < 0.35: arcs.append((u, v))
                    if rng.random() < 0.35: arcs.append((v, u))
            if force_H_sf:
                inH = {v: 0 for v in H}
                for _, v in arcs: inH[v] += 1
                for v in H:
                    if inH[v] == 0:
                        arcs.append((rng.choice(H2 if v in H1 else H1), v))
            for x in I:
                for h in H:
                    r = rng.random()
                    if r < 0.25: arcs.append((x, h))
                    elif r < 0.50: arcs.append((h, x))
                    elif r < 0.55: arcs.append((x, h)); arcs.append((h, x))
            nD, outD, inD = make_digraph(n, arcs)
            if not is_sf(nD, inD):
                continue
            Hset = set(H)
            if not force_H_sf and all(any(u in Hset for u in inD[h]) for h in H):
                continue
            if not any(outD[x] - inD[x] for x in I):
                continue
            qks = all_qks(nD, outD)
            t, _, _, _ = exact_fsp_lp(nD, outD, qks)
            assert t is not None and t >= Fraction(1, 2), f"FSP failed on {label}"
            tested += 1
    print("[Gate 5 PASS] 200/200 hard (1,2)-dicolorable SF digraphs without Safe-Feedback passed exact Fraction FSP.")


# =========================================================================
# GATE 6: Target 3 — Adversarial Audit of L-Pure + L-Seed-S_v + L-Force
# =========================================================================
def gate6_target3_adversarial():
    # 6a. 12v OK-free SC sink-free 2hub12: L-Pure + L-Seed-S_v + L-Force (peeled & unpeeled)
    #     strictly misses (0, 1) and degrades t* from 6/7 to 5/6
    X1, R1, X2, R2 = [2, 3, 4], [5, 6], [7, 8, 9], [10, 11]
    arcs12 = []
    for x in X1:
        arcs12.append((0, x))
        for r in R1: arcs12.append((x, r))
    arcs12 += [(2, 3), (3, 4), (4, 2), (5, 6), (6, 5), (5, 1), (6, 1)]
    for x in X2:
        arcs12.append((1, x))
        for r in R2: arcs12.append((x, r))
    arcs12 += [(7, 8), (8, 9), (9, 7), (10, 11), (11, 10), (10, 0), (11, 0)]
    n12, out12, in12 = make_digraph(12, arcs12)
    assert is_sf(n12, in12) and is_sink_free(n12, out12) and is_sc(n12, out12)
    assert not has_out_kernel(n12, out12)[0]
    qks12 = all_qks(n12, out12)
    lp, ls, lfp, lfu = gen_lifts(n12, out12, in12)
    U12 = sorted(lp | ls | lfp | lfu)
    assert (0, 1) in qks12 and (0, 1) not in U12
    t_full12 = exact_fsp_lp(n12, out12, qks12)[0]
    t_u12 = exact_fsp_lp(n12, out12, U12)[0]
    assert t_full12 == Fraction(6, 7) and t_u12 == Fraction(5, 6)

    # 6b. 11v OK-free SC sink-free D_adv11: R_0 = C_4 admits valid FSP dist mu_{R_0} = delta_{4,6} (t*=1)
    #     whose L-Force(0) lift yields ZERO valid QKs (100% validity failure on N^-(0)\N^+[0])!
    #     Vertices: 0=u, 1=y (1->0), 2=x (0->2), 7=z (3->7->1, 7->0), R_0={3,4,5,6} (C4),
    #               plus C3 {8,9,10} attached to break all out-kernels while staying inside B_0!
    #     Wait: keep {8,9,10} = C3 with 0 -> {8,9,10} -> 2 -> 3, and 4 -> 8 -> 9 -> 10 -> 8?
    #     Even cleaner: 0->2, 2->{3,8}, 8->9->10->8, {8,9,10}->0, 3->4->5->6->3, 3->7->1->0, 7->0, 1->8, 6->2!
    #     Check B_0 = {0, 2, 1, 7, 8, 9, 10}, so V \ B_0 = {3, 4, 5, 6} = C4!
    arcs11 = [
        (0, 2), (2, 3), (2, 8), (2, 9), (2, 10),
        (8, 9), (9, 10), (10, 8),
        (8, 0), (9, 0), (10, 0),
        (3, 4), (4, 5), (5, 6), (6, 3),
        (3, 7), (7, 1), (1, 0), (7, 0), (1, 8), (6, 2),
    ]
    n11, out11, in11 = make_digraph(11, arcs11)
    assert is_sf(n11, in11) and is_sink_free(n11, out11) and is_sc(n11, out11)
    assert not has_out_kernel(n11, out11)[0], "D_adv11 unexpectedly has an out-kernel"
    B0 = closed_out(n11, out11, {0}) | in11[0]
    R0 = set(range(n11)) - B0
    assert R0 == {3, 4, 5, 6}
    verts0, (nr0, outR0, _) = induced_sub(n11, out11, R0)
    # Verify mu_good = delta_{(3,5)} and mu_bad = delta_{(4,6)} are BOTH valid FSP (t*=1) on R0=C4
    verify_fsp_dist(nr0, outR0, {(0, 2): Fraction(1)})  # {3, 5}
    verify_fsp_dist(nr0, outR0, {(1, 3): Fraction(1)})  # {4, 6}
    # Under mu_good: {0, 3, 5} IS a valid QK of D_adv11
    assert is_qk(n11, out11, {0, 3, 5})
    # Under mu_bad: {0, 4, 6} FAILS 2-coverage at vertex 1 in N^-(0)\N^+[0]!
    assert not is_qk(n11, out11, {0, 4, 6})
    assert 1 in (in11[0] - closed_out(n11, out11, {0}))
    assert 1 not in two_out(n11, out11, {0, 4, 6})
    print("[Gate 6 PASS] 12v OK-free SC 2hub12 (Full=6/7 -> U=5/6, misses (0,1)) & 11v OK-free SC D_adv11 (100% adversarial mu_{R_0} L-Force validity failure) certified.")


if __name__ == "__main__":
    gate1_theorem_a()
    gate2_theorem_b()
    gate3_d15_and_lforce()
    gate4_theorem_d()
    gate5_12_dicolorable()
    gate6_target3_adversarial()
    print("\nALL 6/6 EXACT VERIFICATION GATES PASSED (EXIT 0).")
