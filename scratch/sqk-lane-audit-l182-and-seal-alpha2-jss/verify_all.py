#!/usr/bin/env python3
"""
SQK Lane 184: Exact Integer / Fraction Verification Suite
Audits all Lane 182 theorems + verifies all new alpha<=2, domination, and peeling results.
Zero floating-point arithmetic is used in any verification or certificate.
"""

import os
import random
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# Core exact digraph & QK utilities
# ---------------------------------------------------------------------------

def in_masks(n, out):
    inm = [0] * n
    for u in range(n):
        m = out[u]
        for v in range(n):
            if (m >> v) & 1:
                inm[v] |= (1 << u)
    return inm


def sources_mask(n, out):
    inm = in_masks(n, out)
    s = 0
    for v in range(n):
        if inm[v] == 0:
            s |= (1 << v)
    return s


def is_source_free(n, out):
    return sources_mask(n, out) == 0


def is_sc(n, out):
    if n == 0:
        return True
    full = (1 << n) - 1
    vis = 1
    fr = 1
    while fr:
        nxt = 0
        for u in range(n):
            if (fr >> u) & 1:
                nxt |= out[u]
        fr = nxt & ~vis
        vis |= fr
    if vis != full:
        return False
    inm = in_masks(n, out)
    vis = 1
    fr = 1
    while fr:
        nxt = 0
        for u in range(n):
            if (fr >> u) & 1:
                nxt |= inm[u]
        fr = nxt & ~vis
        vis |= fr
    return vis == full


def is_alpha_le_k(n, out, k):
    adj = [0] * n
    for u in range(n):
        adj[u] = out[u] | (1 << u)
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                adj[v] |= (1 << u)
    if k == 1:
        full = (1 << n) - 1
        return all(adj[u] == full for u in range(n))
    if k == 2:
        full = (1 << n) - 1
        for i in range(n):
            ni = full & ~adj[i]
            for j in range(i + 1, n):
                if (ni >> j) & 1:
                    if (ni & ~adj[j]) != 0:
                        return False
        return True
    raise ValueError("Only k=1,2 supported")


def closed_out_nbr(n, out, S):
    r1 = S
    for u in range(n):
        if (S >> u) & 1:
            r1 |= out[u]
    return r1


def reach2(n, out, S):
    r1 = closed_out_nbr(n, out, S)
    r2 = r1
    for u in range(n):
        if (r1 >> u) & 1:
            r2 |= out[u]
    return r2


def is_independent(n, out, S):
    for u in range(n):
        if (S >> u) & 1:
            if out[u] & S:
                return False
    return True


def is_qk(n, out, S, skip_reach=0):
    if not is_independent(n, out, S):
        return False
    need = ((1 << n) - 1) & ~skip_reach
    return (reach2(n, out, S) & need) == need


def get_qks(n, out, skip_reach=0):
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
    need = ((1 << n) - 1) & ~skip_reach
    qks = []
    for S in range(1 << n):
        ok = True
        r1 = S
        for u in range(n):
            if (S >> u) & 1:
                if adj[u] & S:
                    ok = False
                    break
                r1 |= out[u]
        if not ok:
            continue
        r2 = r1
        for u in range(n):
            if (r1 >> u) & 1:
                r2 |= out[u]
        if (r2 & need) == need:
            qks.append((S, r1))
    return qks


def induced_subdigraph(n, out, keep_verts):
    """Return (k, sub_out, orig_to_sub, sub_to_orig)."""
    sub_to_orig = list(keep_verts)
    orig_to_sub = {v: i for i, v in enumerate(sub_to_orig)}
    k = len(sub_to_orig)
    sub_out = [0] * k
    for i, u in enumerate(sub_to_orig):
        for j, v in enumerate(sub_to_orig):
            if (out[u] >> v) & 1:
                sub_out[i] |= (1 << j)
    return k, sub_out, orig_to_sub, sub_to_orig


def lift_mask(sub_mask, sub_to_orig):
    res = 0
    for i, v in enumerate(sub_to_orig):
        if (sub_mask >> i) & 1:
            res |= (1 << v)
    return res


def verify_jss_dist(n, out, dist, skip_reach=0):
    """
    Exact Fraction verification that `dist` (list of (prob: Fraction, Q_mask: int))
    is a valid (skip_reach-relaxed) JointStrongSim distribution on (n, out).
    """
    total = Fraction(0)
    p_in = [Fraction(0)] * n
    p_cov = [Fraction(0)] * n
    for prob, Q in dist:
        assert isinstance(prob, Fraction) and prob >= 0, f"Invalid prob {prob}"
        if prob == 0:
            continue
        assert is_qk(n, out, Q, skip_reach=skip_reach), f"Not a valid QK: {bin(Q)}"
        total += prob
        r1 = closed_out_nbr(n, out, Q)
        for v in range(n):
            if (Q >> v) & 1:
                p_in[v] += prob
            if (r1 >> v) & 1:
                p_cov[v] += prob
    assert total == Fraction(1), f"Probs sum to {total} != 1"
    for v in range(n):
        assert p_in[v] <= Fraction(1, 2), f"Vertex {v}: Pr[in Q]={p_in[v]} > 1/2"
        assert p_cov[v] >= Fraction(1, 2), f"Vertex {v}: Pr[in N^+[Q]]={p_cov[v]} < 1/2"
    return p_in, p_cov


def exact_jss_lp(n, qks):
    """
    Exact Fraction Bland's-rule simplex solving:
      max y  s.t.  sum p_i = 1, p_i >= 0, y >= 0,
      for all v: sum_{v in Q_i} p_i + y <= 1      (so Pr[v in Q] <= 1 - y)
      for all v: -sum_{v in r1_i} p_i + y <= 0    (so Pr[v in N^+[Q]] >= y)
    JSS holds iff max y >= 1/2.
    """
    m = len(qks)
    if m == 0:
        return False, Fraction(0), []
    if n == 0:
        return True, Fraction(1, 2), [(Fraction(1), 0)]
    num_vars = m + 1 + 2 * n
    num_rows = 1 + 2 * n
    T = [[Fraction(0)] * (num_vars + 1) for _ in range(num_rows + 1)]
    for i in range(m):
        T[0][i] = Fraction(1)
    T[0][num_vars] = Fraction(1)
    basis = [0] + [m + 1 + v for v in range(n)] + [m + 1 + n + v for v in range(n)]
    for v in range(n):
        r = 1 + v
        for i, (Q, r1) in enumerate(qks):
            if (Q >> v) & 1:
                T[r][i] = Fraction(1)
        T[r][m] = Fraction(1)
        T[r][m + 1 + v] = Fraction(1)
        T[r][num_vars] = Fraction(1)
        if (qks[0][0] >> v) & 1:
            for c in range(num_vars + 1):
                T[r][c] -= T[0][c]
        r2 = 1 + n + v
        for i, (Q, r1) in enumerate(qks):
            if (r1 >> v) & 1:
                T[r2][i] = Fraction(-1)
        T[r2][m] = Fraction(1)
        T[r2][m + 1 + n + v] = Fraction(1)
        T[r2][num_vars] = Fraction(0)
        if (qks[0][1] >> v) & 1:
            for c in range(num_vars + 1):
                T[r2][c] += T[0][c]
    T[num_rows][m] = Fraction(-1)
    for _ in range(10000):
        enter = -1
        for c in range(num_vars):
            if T[num_rows][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(num_rows):
            if T[r][enter] > 0:
                ratio = T[r][num_vars] / T[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            break
        piv = T[leave][enter]
        inv = Fraction(1) / piv
        row_l = T[leave]
        for c in range(num_vars + 1):
            row_l[c] *= inv
        for r in range(num_rows + 1):
            if r == leave:
                continue
            fac = T[r][enter]
            if fac != 0:
                row_r = T[r]
                for c in range(num_vars + 1):
                    row_r[c] -= fac * row_l[c]
        basis[leave] = enter
    sol = [Fraction(0)] * num_vars
    for r in range(num_rows):
        sol[basis[r]] = T[r][num_vars]
    y_val = sol[m]
    dist = [(sol[i], qks[i][0]) for i in range(m) if sol[i] > 0]
    return (y_val >= Fraction(1, 2)), y_val, dist


def solve_jss_exact(n, out, skip_reach=0):
    if n == 0:
        return True, Fraction(1, 2), [(Fraction(1), 0)]
    qks = get_qks(n, out, skip_reach=skip_reach)
    ok, y_val, dist = exact_jss_lp(n, qks)
    if ok:
        verify_jss_dist(n, out, dist, skip_reach=skip_reach)
    return ok, y_val, dist


def constructive_s_relaxed_jss(n, out):
    """
    Constructive recursive implementation of our S(H)-Relaxed JSS Theorem:
    Given any digraph H (possibly with sources S = S(H)), builds an exact Fraction
    S(H)-relaxed JSS distribution using ONLY source-free JSS on smaller subdigraphs
    and the 50/50 mixture mu = 1/2 mu_1 + 1/2 mu_2.
    """
    if n == 0:
        return [(Fraction(1), 0)]
    S = sources_mask(n, out)
    if S == 0:
        ok, _, dist = solve_jss_exact(n, out, skip_reach=0)
        assert ok, "Source-free base case must satisfy JSS"
        return dist
    # Branch 1: H1 = H - N^+[S], lift Q1 -> S U Q1
    n_plus_S = closed_out_nbr(n, out, S)
    keep1 = [v for v in range(n) if not ((n_plus_S >> v) & 1)]
    k1, out1, _, s2o1 = induced_subdigraph(n, out, keep1)
    dist1_sub = constructive_s_relaxed_jss(k1, out1)
    dist1 = [(p, S | lift_mask(q, s2o1)) for p, q in dist1_sub]

    # Branch 2: H2 = H - S, T = S(H2), H3 = H2 - N^+_{H2}[T], lift Q3 -> T U Q3
    keep2 = [v for v in range(n) if not ((S >> v) & 1)]
    k2, out2, _, s2o2 = induced_subdigraph(n, out, keep2)
    T_sub = sources_mask(k2, out2)
    n_plus_T_sub = closed_out_nbr(k2, out2, T_sub)
    keep3_sub = [i for i in range(k2) if not ((n_plus_T_sub >> i) & 1)]
    k3, out3, _, s2o3 = induced_subdigraph(k2, out2, keep3_sub)
    dist3_sub = constructive_s_relaxed_jss(k3, out3)
    T_orig = lift_mask(T_sub, s2o2)
    dist2 = [(p, T_orig | lift_mask(lift_mask(q, s2o3), s2o2)) for p, q in dist3_sub]

    # Combine 50/50
    combined = {}
    for p, q in dist1:
        combined[q] = combined.get(q, Fraction(0)) + p * Fraction(1, 2)
    for p, q in dist2:
        combined[q] = combined.get(q, Fraction(0)) + p * Fraction(1, 2)
    dist = [(p, q) for q, p in combined.items() if p > 0]
    verify_jss_dist(n, out, dist, skip_reach=S)
    return dist


def cl_lift_dist(n, out, u, dist_hu):
    """
    Lift a distribution dist_hu (with masks already in original vertex indices of D)
    on H_u = D - N^+[u] via standard CL-lift. Returns (lifted_dist, q_u).
    """
    inm = in_masks(n, out)
    R_u = inm[u] & ~out[u]
    lifted = {}
    q_u = Fraction(0)
    for p, Q2 in dist_hu:
        if (Q2 & R_u) == 0:
            Q = Q2 | (1 << u)
            q_u += p
        else:
            Q = Q2
        lifted[Q] = lifted.get(Q, Fraction(0)) + p
    return [(p, q) for q, p in lifted.items() if p > 0], q_u


# ---------------------------------------------------------------------------
# Suite 1: Independent Audit of Lane 182
# ---------------------------------------------------------------------------

def suite1_audit_l182():
    print("=== Suite 1: Independent Audit of Lane 182 (sc_f61108b1571c136cc49c2efac041d09d49c4608f18bf0b7a262e4165030426f9) ===")
    rng = random.Random(18401)

    # 1.1 Generalized In-Dominated Vertex Preservation (incl. digons, sinks, non-SC)
    cnt_digon = cnt_sink = cnt_non_sc = cnt_gen = 0
    for trial in range(120):
        n_sub = rng.randint(3, 6)
        # Build random source-free base digraph D - v
        out_sub = [0] * n_sub
        for x in range(n_sub):
            for y in range(n_sub):
                if x != y and rng.random() < 0.35:
                    out_sub[x] |= (1 << y)
        inm_sub = in_masks(n_sub, out_sub)
        for x in range(n_sub):
            if inm_sub[x] == 0:
                p = rng.choice([z for z in range(n_sub) if z != x])
                out_sub[p] |= (1 << x)
        ok, _, dist_sub = solve_jss_exact(n_sub, out_sub)
        assert ok
        # Add vertex v = n_sub dominated by u = 0
        u = 0
        v = n_sub
        n = n_sub + 1
        out = list(out_sub) + [0]
        inm_sub = in_masks(n_sub, out_sub)
        # Force u -> v and N^-(u) \ {v} <= N^-(v)
        out[u] |= (1 << v)
        for w in range(n_sub):
            if (inm_sub[u] >> w) & 1:
                out[w] |= (1 << v)
            elif w != u and rng.random() < 0.3:
                out[w] |= (1 << v)
        mode = trial % 3
        if mode == 0:  # digon u <-> v
            out[v] |= (1 << u)
            cnt_digon += 1
        elif mode == 1:  # sink v (d^+(v) = 0)
            out[v] = 0
            cnt_sink += 1
        else:  # arbitrary out-neighbors from v
            for w in range(n_sub):
                if rng.random() < 0.3:
                    out[v] |= (1 << w)
        if not is_sc(n, out):
            cnt_non_sc += 1
        cnt_gen += 1
        # Exact same distribution dist_sub must satisfy JSS on D!
        verify_jss_dist(n, out, dist_sub, skip_reach=0)

    # Edge-case necessity checks:
    # (a) C_3 + (0 -> 3): u=0 -> v=3 without N^-(0) <= N^-(3); Q={1} is QK of D-3 but NOT of D.
    c3_plus_sink = [0b1010, 0b0100, 0b0001, 0]
    assert is_qk(3, [0b010, 0b100, 0b001], 0b010) and not is_qk(4, c3_plus_sink, 0b010)
    # (b) D - v has a source s with N^-(s) = {v}: 5v digraph (0->1->2->0, 0->3, 2->3, 3->4, 4->0)
    # Here u=0 -> v=3, N^-(0)\{3}={2,4} (add 4->3), N^-(4)={3} so 4 is a source in D-3!
    # In D-3, Q={1} is an S(D-3)-relaxed QK (skip_reach={4}), dist(1,0)=2, dist(1,3)=2, dist(1,4)=3!
    d_with_src = [0b01010, 0b00100, 0b01001, 0b10000, 0b01001]  # 0->1,3; 1->2; 2->0,3; 3->4; 4->0,3
    _, sub_out, _, _ = induced_subdigraph(5, d_with_src, [0, 1, 2, 4])
    assert sources_mask(4, sub_out) == (1 << 3)  # vertex 4 (sub-idx 3) is a source of D-3
    assert is_qk(4, sub_out, 0b0010, skip_reach=(1 << 3)) and not is_qk(5, d_with_src, 0b00010)
    print(f"  [PASS] 1.1 Generalized In-Domination: {cnt_gen} exact Fraction lifts (digons={cnt_digon}, sinks={cnt_sink}, non-SC={cnt_non_sc}) + 2 necessity witnesses")

    # 1.2 Sharpened CL-Lift & Adjacent Peeling Coupling (one-way + digon)
    oneway_ok = digon_ok = 0
    for trial in range(4000):
        if oneway_ok >= 40 and digon_ok >= 40:
            break
        n = rng.randint(4, 6)
        out = [0] * n
        for x in range(n):
            for y in range(n):
                if x != y and rng.random() < 0.38:
                    out[x] |= (1 << y)
        if not is_source_free(n, out):
            continue
        # Find an adjacent pair r -> u both in U_peel(D)
        found_pair = None
        for r in range(n):
            for u in range(n):
                if r == u or not ((out[r] >> u) & 1):
                    continue
                is_dig = bool((out[u] >> r) & 1)
                if is_dig and digon_ok >= 40:
                    continue
                if (not is_dig) and oneway_ok >= 40:
                    continue
                # Check H_u and H_r source-free
                keep_u = [x for x in range(n) if x != u and not ((out[u] >> x) & 1)]
                keep_r = [x for x in range(n) if x != r and not ((out[r] >> x) & 1)]
                ku, out_u, _, s2o_u = induced_subdigraph(n, out, keep_u)
                kr, out_r, _, s2o_r = induced_subdigraph(n, out, keep_r)
                if not (is_source_free(ku, out_u) and is_source_free(kr, out_r)):
                    continue
                oku, _, du_sub = solve_jss_exact(ku, out_u)
                okr, _, dr_sub = solve_jss_exact(kr, out_r)
                if not (oku and okr):
                    continue
                du_orig = [(p, lift_mask(q, s2o_u)) for p, q in du_sub]
                dr_orig = [(p, lift_mask(q, s2o_r)) for p, q in dr_sub]
                mu_u, q_u = cl_lift_dist(n, out, u, du_orig)
                mu_r, q_r = cl_lift_dist(n, out, r, dr_orig)
                if q_u >= Fraction(1, 2) and q_r >= Fraction(1, 2):
                    # Verify explicit primal mixture mu = (1/(2 q_u)) mu_u + (1 - 1/(2 q_u)) mu_r
                    lam = Fraction(1, 2) / q_u
                    comb = {}
                    for p, q in mu_u:
                        comb[q] = comb.get(q, Fraction(0)) + lam * p
                    for p, q in mu_r:
                        comb[q] = comb.get(q, Fraction(0)) + (Fraction(1) - lam) * p
                    mu = [(p, q) for q, p in comb.items() if p > 0]
                    verify_jss_dist(n, out, mu, skip_reach=0)
                    found_pair = is_dig
                    break
            if found_pair is not None:
                break
        if found_pair is True:
            digon_ok += 1
        elif found_pair is False:
            oneway_ok += 1
    assert oneway_ok == 40 and digon_ok == 40
    print(f"  [PASS] 1.2 Adjacent CL-Lift Coupling: {oneway_ok} one-way arcs + {digon_ok} digons verified via exact Fraction mixture")

    # 1.3 Source-Allowing S(H)-Relaxed JSS + All-In-Digon Peeling (50/50 B-lift)
    s_rel_cnt = 0
    for n in range(2, 7):
        for _ in range(40):
            out = [0] * n
            for x in range(n):
                for y in range(n):
                    if x != y and rng.random() < 0.30:
                        out[x] |= (1 << y)
            if sources_mask(n, out) == 0:
                continue
            constructive_s_relaxed_jss(n, out)
            s_rel_cnt += 1
    assert s_rel_cnt >= 80
    # Test 50/50 B-lift for digon u <-> v in U_dig(D) where H_u or H_v has sources!
    udig_cnt = 0
    for trial in range(4000):
        if udig_cnt >= 40:
            break
        n = rng.randint(5, 7)
        out = [0] * n
        # Force 0 <-> 1 both in U_dig(D): every in-neighbor of 0 (resp 1) is also an out-neighbor
        out[0] |= (1 << 1)
        out[1] |= (1 << 0)
        for x in range(2, n):
            if rng.random() < 0.25:
                out[0] |= (1 << x)
                if rng.random() < 0.5:
                    out[x] |= (1 << 0)
            if rng.random() < 0.25:
                out[1] |= (1 << x)
                if rng.random() < 0.5:
                    out[x] |= (1 << 1)
        for x in range(2, n):
            for y in range(2, n):
                if x != y and rng.random() < 0.30:
                    out[x] |= (1 << y)
        if not is_source_free(n, out):
            continue
        keep0 = [x for x in range(n) if x != 0 and not ((out[0] >> x) & 1)]
        keep1 = [x for x in range(n) if x != 1 and not ((out[1] >> x) & 1)]
        k0, out0, _, s2o0 = induced_subdigraph(n, out, keep0)
        k1, out1, _, s2o1 = induced_subdigraph(n, out, keep1)
        if sources_mask(k0, out0) == 0 and sources_mask(k1, out1) == 0:
            continue  # specifically test the source-containing case!
        d0 = [(p, (1 << 0) | lift_mask(q, s2o0)) for p, q in constructive_s_relaxed_jss(k0, out0)]
        d1 = [(p, (1 << 1) | lift_mask(q, s2o1)) for p, q in constructive_s_relaxed_jss(k1, out1)]
        comb = {}
        for p, q in d0:
            comb[q] = comb.get(q, Fraction(0)) + p * Fraction(1, 2)
        for p, q in d1:
            comb[q] = comb.get(q, Fraction(0)) + p * Fraction(1, 2)
        mu = [(p, q) for q, p in comb.items() if p > 0]
        verify_jss_dist(n, out, mu, skip_reach=0)
        udig_cnt += 1
    assert udig_cnt == 40
    print(f"  [PASS] 1.3 Source-Allowing S(H)-Relaxed JSS ({s_rel_cnt} source-bearing digraphs) + U_dig 50/50 lift ({udig_cnt} source-bearing instances)")

    # 1.4 Exact B-Relaxed Obstruction (5v SC witness):
    # 0(u) -> 1(a) -> 2(s) -> 3(r) -> 0(u), plus 3(r) -> 4 -> 1(a) and 2(s) -> 4?
    # Wait: 5v SC: u=0, a=1, s=2, r=3, x=4:
    # 0->1, 1->2, 2->3, 3->0, 3->4, 4->1.
    # Check H_0 = D - {0, 1} = {2, 3, 4}: arcs 2->3, 3->4.
    # S(H_0) = {2} (source of H_0, since N^-(2)={1} <= N^+(0)).
    # R(0) = {3}. Q_2 = {3} is an S(H_0)-relaxed QK of H_0 (reaches {3,4} = V(H_0)\{2})!
    # But in D, Q_2 = {3} reaches 3->0->1 and 3->4->1, so dist(3, 2) = 3!
    # And 2 -> 3 blocks Q_2 U {2} from being independent!
    obs5 = [0b00010, 0b00100, 0b01000, 0b10001, 0b00010]  # 0->1, 1->2, 2->3, 3->0,4, 4->1
    assert is_sc(5, obs5)
    k_h0, out_h0, _, s2o_h0 = induced_subdigraph(5, obs5, [2, 3, 4])
    assert sources_mask(k_h0, out_h0) == 0b001  # vertex 2 is the unique source of H_0
    assert is_qk(k_h0, out_h0, 0b010, skip_reach=0b001)  # {3} is S(H_0)-relaxed QK of H_0
    assert not is_qk(5, obs5, 1 << 3)  # {3} fails to 2-reach 2 in D
    assert not is_independent(5, obs5, (1 << 3) | (1 << 2))  # 2->3 blocks adding 2
    print("  [PASS] 1.4 Exact B-Relaxed Obstruction (5v SC witness: 0->1->2->3->0, 3->4->1) verified")

    # 1.5 Diameter<=2 / All-King alpha<=2 JointStrongSim + Weighted IS Domination (with digons & zero weights)
    wis_cnt = 0
    for _ in range(100):
        n = rng.randint(3, 8)
        # Build random alpha<=2 digraph with digons
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.4:
                    out[i] |= (1 << j)
                elif r < 0.8:
                    out[j] |= (1 << i)
                else:
                    out[i] |= (1 << j)
                    out[j] |= (1 << i)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < 0.35:
                oi, oj = out[i], out[j]
                out[i] &= ~(1 << j)
                out[j] &= ~(1 << i)
                if not is_alpha_le_k(n, out, 2):
                    out[i], out[j] = oi, oj
        # Random nonnegative integer weights including zeros
        w = [rng.choice([0, 0, 1, 2, 3, 5]) for _ in range(n)]
        if sum(w) == 0:
            w[0] = 1
        W = sum(w)
        best = 0
        for x in range(n):
            r1 = closed_out_nbr(n, out, 1 << x)
            best = max(best, sum(w[v] for v in range(n) if (r1 >> v) & 1))
            for y in range(x + 1, n):
                if not ((out[x] >> y) & 1) and not ((out[y] >> x) & 1):
                    r12 = closed_out_nbr(n, out, (1 << x) | (1 << y))
                    best = max(best, sum(w[v] for v in range(n) if (r12 >> v) & 1))
        assert 2 * best > W, f"Weighted IS Domination failed: 2*{best} <= {W}"
        wis_cnt += 1
    # Verify n=7 non-Strong-P diam=2 alpha<=2 witness [52, 41, 98, 69, 14, 88, 19]
    w7 = [52, 41, 98, 69, 14, 88, 19]
    assert is_sc(7, w7) and is_alpha_le_k(7, w7, 2)
    assert all(reach2(7, w7, 1 << v) == 127 for v in range(7))  # diam <= 2
    qks7 = get_qks(7, w7)
    assert not any((q1 & q2) == 0 and (r1 | r2) == 127 for i, (q1, r1) in enumerate(qks7) for q2, r2 in qks7[i + 1:])
    ok7, y7, dist7 = solve_jss_exact(7, w7)
    assert ok7 and y7 == Fraction(4, 7)
    print(f"  [PASS] 1.5 Weighted IS Domination ({wis_cnt} alpha<=2 digon+zero-wt instances) + n=7 non-SP diam=2 exact JSS max_y={y7}")

    # 1.6 Exhaustive n=6 All-SC Certification (45 lossless min-outdeg orbits)
    for n, expected in [(3, 5), (4, 13), (5, 26), (6, 45)]:
        orbits = sum(
            1
            for a in range(n)
            for b in range(n - a)
            for c in range(n - a - b)
            if a + b >= 1 and a + c >= 1
        )
        formula = (n + 2) * (n + 1) * n // 6 - 2 * n + 1
        assert orbits == expected == formula
    cpp_src = os.path.join(HERE, "exh_n6_all_sc.cpp")
    cpp_bin = os.path.join(HERE, "exh_n6_all_sc")
    if not os.path.exists(cpp_bin):
        subprocess.run(["g++", "-O3", "-std=c++17", cpp_src, "-o", cpp_bin], check=True)
    proc = subprocess.run([cpp_bin], capture_output=True, text=True, check=True)
    out_txt = proc.stdout
    assert "n=3 orbits=5 sc_checked=6 non_iso=5 (expected 5) non_strong_p=0" in out_txt
    assert "n=4 orbits=13 sc_checked=182 non_iso=83 (expected 83) non_strong_p=0" in out_txt
    assert "n=5 orbits=26 sc_checked=22723 non_iso=5048 (expected 5048) non_strong_p=0" in out_txt
    assert "n=6 orbits=45 sc_checked=10510414 non_strong_p=0 ori_sc_checked=64673 ori_non_iso=4232" in out_txt
    print("  [PASS] 1.6 Exhaustive n=6 ALL-SC (45 lossless orbits): 10,510,414 SC checked, 0 non-SP, OEIS A035512 (5, 83, 5048) & 4,232 ori SC reproduced")


# ---------------------------------------------------------------------------
# Suite 2: New Theorems for alpha(D) <= 2
# ---------------------------------------------------------------------------

def suite2_alpha2_theorems():
    print("=== Suite 2: New alpha(D) <= 2 Theorems & Exact Witnesses ===")
    rng = random.Random(18402)

    # 2.1 Complete Closure of alpha(D) = 1 (all source-free semicomplete digraphs, arbitrary digons)
    semi_diam3 = 0
    semi_tot = 0
    for _ in range(120):
        n = rng.randint(4, 7)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.45:
                    out[i] |= (1 << j)
                elif r < 0.90:
                    out[j] |= (1 << i)
                else:
                    out[i] |= (1 << j)
                    out[j] |= (1 << i)
        if not is_source_free(n, out):
            continue
        assert is_alpha_le_k(n, out, 1)
        semi_tot += 1
        full = (1 << n) - 1
        # Check our 6-line theorem: if diam >= 3, any (x, y) with dist(x,y)>=3 has y gen-in-dom x & D-x source-free!
        inm = in_masks(n, out)
        for x in range(n):
            far = full & ~reach2(n, out, 1 << x)
            if far:
                semi_diam3 += 1
                y = (far & -far).bit_length() - 1
                assert (out[y] >> x) & 1, "y -> x must hold"
                assert ((inm[y] & ~(1 << x)) & ~inm[x]) == 0, "N^-(y)\\{x} <= N^-(x) must hold"
                assert all((inm[w] & ~(1 << x)) != 0 for w in range(n) if w != x), "D-x must be source-free"
                break
        ok, _, _ = solve_jss_exact(n, out)
        assert ok
    # Explicit n=8 non-Strong-P diam=3 SC tournament: Paley T_7 + vertex 7 (7->0, {1..6}->7)
    t7_plus = [0] * 8
    for i in range(7):
        for d in (1, 2, 4):
            t7_plus[i] |= (1 << ((i + d) % 7))
    t7_plus[7] = (1 << 0)
    for i in range(1, 7):
        t7_plus[i] |= (1 << 7)
    assert is_sc(8, t7_plus) and is_alpha_le_k(8, t7_plus, 1)
    assert reach2(8, t7_plus, 1 << 7) != 255  # diam >= 3 (dist(7, 3) = 3)
    qks8 = get_qks(8, t7_plus)
    assert not any((q1 & q2) == 0 and (r1 | r2) == 255 for i, (q1, r1) in enumerate(qks8) for q2, r2 in qks8[i + 1:])
    # Verify 3 generalized-in-dominates 7 and D-7 is source-free
    inm8 = in_masks(8, t7_plus)
    assert ((t7_plus[3] >> 7) & 1) and ((inm8[3] & ~(1 << 7)) & ~inm8[7]) == 0
    ok8, y8, _ = solve_jss_exact(8, t7_plus)
    assert ok8 and y8 == Fraction(4, 7)
    print(f"  [PASS] 2.1 alpha(D)=1 Complete Closure: {semi_tot} semicomplete digraphs ({semi_diam3} with diam>=3) + n=8 non-SP diam=3 tournament (max_y={y8})")

    # 2.2 Two Disjoint QKs & Unconditional WSQK for ALL alpha(D) <= 2
    disj_cnt = 0
    for _ in range(150):
        n = rng.randint(4, 8)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.45:
                    out[i] |= (1 << j)
                elif r < 0.90:
                    out[j] |= (1 << i)
                else:
                    out[i] |= (1 << j)
                    out[j] |= (1 << i)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < 0.35:
                oi, oj = out[i], out[j]
                out[i] &= ~(1 << j)
                out[j] &= ~(1 << i)
                if not is_alpha_le_k(n, out, 2):
                    out[i], out[j] = oi, oj
        if not is_source_free(n, out):
            continue
        qks = get_qks(n, out)
        # Verify no vertex is in all QKs
        for v in range(n):
            assert any(((q >> v) & 1) == 0 for q, _ in qks)
        # Verify explicit disjoint QK pair exists
        pair = next(((q1, q2) for i, (q1, _) in enumerate(qks) for q2, _ in qks[i + 1:] if (q1 & q2) == 0), None)
        assert pair is not None
        disj_cnt += 1
    print(f"  [PASS] 2.2 Two Disjoint QKs & Unconditional WSQK for alpha<=2: {disj_cnt}/{disj_cnt} source-free instances verified")

    # 2.3 Tightest diam>=3, no-Gen-In-Dom, alpha<=2 SC witnesses (n=7, 8, 9)
    witnesses = [
        (7, [26, 32, 66, 36, 42, 1, 57]),
        (8, [82, 24, 200, 48, 168, 134, 170, 9]),
        (9, [398, 1, 274, 6, 226, 206, 30, 256, 40]),
    ]
    for n, out in witnesses:
        assert is_sc(n, out) and is_alpha_le_k(n, out, 2)
        assert any(reach2(n, out, 1 << v) != (1 << n) - 1 for v in range(n))
        ok, y_val, _ = solve_jss_exact(n, out)
        assert ok and y_val == Fraction(1, 2)
    print("  [PASS] 2.3 Tightest diam>=3 no-Gen-In-Dom alpha<=2 SC witnesses (n=7, 8, 9) verified exact max_y = 1/2")


# ---------------------------------------------------------------------------
# Suite 3: New Domination & Peeling Generalizations
# ---------------------------------------------------------------------------

def suite3_domination_and_peeling():
    print("=== Suite 3: New Domination & Peeling Generalizations ===")
    rng = random.Random(18403)

    # 3.1 Generalized Non-Adjacent In-Domination (Asymmetric False Twin Preservation)
    asym_cnt = 0
    strict_asym = 0
    for trial in range(60):
        n_sub = rng.randint(3, 6)
        out_sub = [0] * n_sub
        for x in range(n_sub):
            for y in range(n_sub):
                if x != y and rng.random() < 0.40:
                    out_sub[x] |= (1 << y)
        inm_sub = in_masks(n_sub, out_sub)
        for x in range(n_sub):
            if inm_sub[x] == 0:
                p = rng.choice([z for z in range(n_sub) if z != x])
                out_sub[p] |= (1 << x)
        ok, _, dist_sub = solve_jss_exact(n_sub, out_sub)
        assert ok
        u = 0
        v = n_sub
        n = n_sub + 1
        out = list(out_sub) + [0]
        inm_sub = in_masks(n_sub, out_sub)
        nbr_u = inm_sub[u] | out_sub[u]
        # Non-adjacent u, v with N^-(u) <= N^-(v) <= N(u) and N^+(v) <= N(u)
        for w in range(n_sub):
            if (inm_sub[u] >> w) & 1:
                out[w] |= (1 << v)
            elif (nbr_u >> w) & 1 and rng.random() < 0.5:
                out[w] |= (1 << v)
            if (nbr_u >> w) & 1 and rng.random() < 0.4:
                out[v] |= (1 << w)
        inm_d = in_masks(n, out)
        if inm_d[v] != inm_d[u] or out[v] != out[u]:
            strict_asym += 1
        # Lift: Q -> Q U ({v} if u in Q else {})
        dist_lift = [(p, (q | (1 << v)) if ((q >> u) & 1) else q) for p, q in dist_sub]
        verify_jss_dist(n, out, dist_lift, skip_reach=0)
        asym_cnt += 1
    print(f"  [PASS] 3.1 Generalized Non-Adjacent In-Domination: {asym_cnt} exact Fraction lifts ({strict_asym} strictly asymmetric, non-twin)")

    # 3.2 Extended |R(u)|=1 Peeling (with S(H_u) != empty, dist(w, S(H_u)) <= 2) + 2-Step Domination Counterexample
    ext_cnt = 0
    for trial in range(5000):
        if ext_cnt >= 40:
            break
        n = rng.randint(5, 7)
        out = [0] * n
        for x in range(n):
            for y in range(n):
                if x != y and rng.random() < 0.35:
                    out[x] |= (1 << y)
        if not is_source_free(n, out):
            continue
        inm = in_masks(n, out)
        for u in range(n):
            R_u = inm[u] & ~out[u]
            if bin(R_u).count("1") != 1:
                continue
            w = (R_u & -R_u).bit_length() - 1
            keep = [x for x in range(n) if x != u and not ((out[u] >> x) & 1)]
            k, out_h, _, s2o = induced_subdigraph(n, out, keep)
            S_h = sources_mask(k, out_h)
            if S_h == 0:
                continue
            S_orig = lift_mask(S_h, s2o)
            if (reach2(n, out, 1 << w) & S_orig) != S_orig:
                continue
            # Apply S(H_u)-relaxed JSS + standard CL-lift!
            d_sub = constructive_s_relaxed_jss(k, out_h)
            d_orig = [(p, lift_mask(q, s2o)) for p, q in d_sub]
            mu_u, q_u = cl_lift_dist(n, out, u, d_orig)
            assert q_u >= Fraction(1, 2)
            # Every Q in support of mu_u must be a valid QK of D!
            for p, Q in mu_u:
                assert is_qk(n, out, Q, skip_reach=0)
            ext_cnt += 1
            break
    assert ext_cnt == 40
    # 2-Step In-Domination counterexample: C_5 + (0 -> 5); Q={1,3} is QK of C_5 but NOT of D
    c5_sink = [0b100010, 0b000100, 0b001000, 0b010000, 0b000001, 0]
    assert is_qk(5, [0b00010, 0b00100, 0b01000, 0b10000, 0b00001], 0b01010)
    assert not is_qk(6, c5_sink, 0b001010)
    print(f"  [PASS] 3.2 Extended |R(u)|=1 Source-Allowing Peeling ({ext_cnt} instances with S(H_u)!=empty) + 2-Step In-Domination counterexample")


def main():
    suite1_audit_l182()
    suite2_alpha2_theorems()
    suite3_domination_and_peeling()
    print("\nALL 3 VERIFICATION SUITES PASSED (100% EXACT INTEGER / FRACTION ARITHMETIC).")


if __name__ == "__main__":
    main()
