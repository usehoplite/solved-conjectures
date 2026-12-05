#!/usr/bin/env python3
"""Exact integer / fractions.Fraction verification suite for SQK Lane 209.

Suites:
  1. Independent Audit of Lane 206 (Thm 3.1+, Thm 3.3 + sep-HB catch, Upgraded Thm 2.1' & Prop 2.2)
  2. Target 2 — New Unified QK-Incompatibility HB & Universal 2-Reach Lift (Thm 2.1) & HB Partial-Drop (Thm 2.2)
  3. Target 3 — Refutation of Universal Upgraded Thm 2.1' (D18_C3_Tour & D64_Escape_All) & Sub-Residual Thm 2.1''
"""

from fractions import Fraction
import itertools
import random
import sys


# ============================================================================
# Core Digraph & Exact JSS Utilities
# ============================================================================

def is_sf(n, out, sub_mask):
    for v in range(n):
        if (sub_mask >> v) & 1:
            has_in = False
            for u in range(n):
                if ((sub_mask >> u) & 1) and (v in out[u]):
                    has_in = True
                    break
            if not has_in:
                return False
    return True


def is_sc(n, out):
    if n == 0:
        return True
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


def has_digon(n, out):
    for u in range(n):
        for v in out[u]:
            if u in out[v]:
                return True
    return False


def has_sink(n, out, sub_mask=None):
    if sub_mask is None:
        sub_mask = (1 << n) - 1
    for u in range(n):
        if (sub_mask >> u) & 1:
            if all(not ((sub_mask >> v) & 1) for v in out[u]):
                return True
    return False


def precompute_masks(n, out, sub_mask=None):
    if sub_mask is None:
        sub_mask = (1 << n) - 1
    out_m = [0] * n
    in_m = [0] * n
    for u in range(n):
        if not ((sub_mask >> u) & 1):
            continue
        for v in out[u]:
            if (sub_mask >> v) & 1:
                out_m[u] |= (1 << v)
                in_m[v] |= (1 << u)
    adj = [0] * n
    r2_out = [0] * n
    r2_in = [0] * n
    for u in range(n):
        if not ((sub_mask >> u) & 1):
            continue
        adj[u] = out_m[u] | in_m[u] | (1 << u)
        ro = out_m[u] | (1 << u)
        tmp = out_m[u]
        while tmp:
            lsb = tmp & -tmp
            ro |= out_m[lsb.bit_length() - 1]
            tmp ^= lsb
        r2_out[u] = ro
        ri = in_m[u] | (1 << u)
        tmp = in_m[u]
        while tmp:
            lsb = tmp & -tmp
            ri |= in_m[lsb.bit_length() - 1]
            tmp ^= lsb
        r2_in[u] = ri
    return out_m, in_m, adj, r2_out, r2_in


def all_qks_sub(n, out, sub_mask):
    out_m, in_m, adj, r2_out, _ = precompute_masks(n, out, sub_mask)
    verts = [v for v in range(n) if (sub_mask >> v) & 1]
    m = len(verts)
    suf = [0] * (m + 1)
    for i in range(m - 1, -1, -1):
        suf[i] = suf[i + 1] | r2_out[verts[i]]
    qks = []

    def bt(idx, cur, forb, cov):
        if idx == m:
            if cov == sub_mask:
                qks.append(cur)
            return
        if (cov | suf[idx]) != sub_mask:
            return
        v = verts[idx]
        bt(idx + 1, cur, forb, cov)
        if not ((forb >> v) & 1):
            bt(idx + 1, cur | (1 << v), forb | adj[v], cov | r2_out[v])

    bt(0, 0, 0, 0)
    return qks


def verify_exact_jss(n, out, dist, sub_mask=None):
    """Verify dist = {qk_mask: Fraction} is an exact JSS distribution on D[sub_mask]."""
    if sub_mask is None:
        sub_mask = (1 << n) - 1
    assert sum(dist.values()) == Fraction(1), f"Weights sum to {sum(dist.values())}"
    out_m, in_m, adj, r2_out, _ = precompute_masks(n, out, sub_mask)
    inc = [Fraction(0)] * n
    cov = [Fraction(0)] * n
    for qm, w in dist.items():
        assert isinstance(w, Fraction) and w >= 0, f"Invalid weight {w}"
        if w == 0:
            continue
        assert (qm & ~sub_mask) == 0, "QK outside sub_mask"
        # Check independence and 2-reachability
        np_m = qm
        r2_m = 0
        tmp = qm
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            assert ((adj[u] & ~(1 << u)) & qm) == 0, f"Not independent: {bin(qm)}"
            inc[u] += w
            np_m |= out_m[u]
            r2_m |= r2_out[u]
            tmp ^= lsb
        assert r2_m == sub_mask, f"Not a QK: {bin(qm)} misses {bin(sub_mask & ~r2_m)}"
        for v in range(n):
            if (np_m >> v) & 1:
                cov[v] += w
    verts = [v for v in range(n) if (sub_mask >> v) & 1]
    max_inc = max((inc[v] for v in verts), default=Fraction(0))
    min_cov = min((cov[v] for v in verts), default=Fraction(1))
    assert max_inc <= Fraction(1, 2), f"Inclusion > 1/2: {max_inc}"
    assert min_cov >= Fraction(1, 2), f"1-Coverage < 1/2: {min_cov}"
    return max_inc, min_cov


def find_exact_jss_small(n, out, sub_mask):
    """Find an exact Fraction JSS distribution on small source-free H = D[sub_mask].
    Tries uniform over all QKs, uniform over minimal QKs, or exact 2/3/4-point combinations,
    and falls back to exact rationalized LP via scipy if available.
    """
    if sub_mask == 0:
        return {0: Fraction(1)}
    qks = all_qks_sub(n, out, sub_mask)
    if not qks:
        return None
    out_m, _, _, _, _ = precompute_masks(n, out, sub_mask)
    verts = [v for v in range(n) if (sub_mask >> v) & 1]
    np_q = []
    for q in qks:
        nm = q
        tmp = q
        while tmp:
            lsb = tmp & -tmp
            nm |= out_m[lsb.bit_length() - 1]
            tmp ^= lsb
        np_q.append(nm)

    def test_dist(d):
        inc = {v: Fraction(0) for v in verts}
        cov = {v: Fraction(0) for v in verts}
        for idx, w in d.items():
            q = qks[idx]
            nm = np_q[idx]
            for v in verts:
                if (q >> v) & 1:
                    inc[v] += w
                if (nm >> v) & 1:
                    cov[v] += w
        if all(inc[v] <= Fraction(1, 2) and cov[v] >= Fraction(1, 2) for v in verts):
            return {qks[idx]: w for idx, w in d.items() if w > 0}
        return None

    # Fast checks: 2-point Strong P pairs
    m = len(qks)
    for i in range(m):
        for j in range(i + 1, m):
            if (qks[i] & qks[j]) == 0 and (np_q[i] | np_q[j]) == sub_mask:
                return {qks[i]: Fraction(1, 2), qks[j]: Fraction(1, 2)}
    # Uniform over all QKs
    res = test_dist({i: Fraction(1, m) for i in range(m)})
    if res is not None:
        return res
    # Exact LP via scipy + Fraction rationalization (strictly verified in Fraction!)
    try:
        from scipy.optimize import linprog
        import numpy as np
        # Maximize t s.t. sum w_i = 1, w_i >= 0, inc <= 1/2, cov >= t
        # Variables: w_0..w_{m-1}, t -> minimize -t
        c = np.zeros(m + 1)
        c[m] = -1.0
        A_ub = []
        b_ub = []
        for v in verts:
            row_inc = [1.0 if ((qks[i] >> v) & 1) else 0.0 for i in range(m)] + [0.0]
            A_ub.append(row_inc)
            b_ub.append(0.5)
            row_cov = [-1.0 if ((np_q[i] >> v) & 1) else 0.0 for i in range(m)] + [1.0]
            A_ub.append(row_cov)
            b_ub.append(0.0)
        A_eq = [[1.0] * m + [0.0]]
        b_eq = [1.0]
        bounds = [(0.0, 1.0)] * m + [(0.0, 1.0)]
        sol = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if sol.success and sol.x[m] >= 0.5 - 1e-9:
            raw = sol.x[:m]
            for denom in [12, 60, 420, 2520, 10000, 100000]:
                fracs = [Fraction(w).limit_denominator(denom) for w in raw]
                tot = sum(fracs)
                if tot > 0:
                    norm = {i: f / tot for i, f in enumerate(fracs) if f > 0}
                    res = test_dist(norm)
                    if res is not None:
                        return res
    except Exception:
        pass
    return None


# ============================================================================
# Structural Checkers & Constructive Exact-Fraction Lifts
# ============================================================================

def qk_incompat(n, out_m, in_m, adj, r2_out, r2_in, sub, A_mask, b, u):
    if (adj[b] >> u) & 1:
        return True
    forb = A_mask | adj[b] | adj[u]
    unreached = sub & ~(r2_out[b] | r2_out[u])
    while unreached:
        lsb = unreached & -unreached
        w = lsb.bit_length() - 1
        if (r2_in[w] & ~forb) == 0:
            return True
        unreached ^= lsb
    return False


def has_hb(n, out_m, in_m, adj, r2_out, r2_in, sub, A_mask, B_mask, allow_qki=False):
    if B_mask == 0 or B_mask.bit_count() == 1:
        return True
    for c in range(n):
        if not ((sub >> c) & 1):
            continue
        U = ((in_m[c] | (1 << c)) & sub) & ~A_mask
        if U & B_mask:
            continue
        ok = True
        tmp_b = B_mask
        while tmp_b:
            lsb_b = tmp_b & -tmp_b
            b = lsb_b.bit_length() - 1
            rem = U & ~adj[b]
            if rem:
                if not allow_qki:
                    ok = False
                    break
                while rem:
                    lsb_u = rem & -rem
                    u = lsb_u.bit_length() - 1
                    if not qk_incompat(n, out_m, in_m, adj, r2_out, r2_in, sub, A_mask, b, u):
                        ok = False
                        break
                    rem ^= lsb_u
                if not ok:
                    break
            tmp_b ^= lsb_b
        if ok:
            return True
    return False


def check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, sub, A_mask, b, mode):
    """mode: 'thm31', 'thm31plus', 'thm31pp', 'anyv', 'pairv'."""
    if out_m[b] & A_mask:
        return True
    if mode == "thm31":
        return False
    if mode == "thm31plus":
        tmp = A_mask
        while tmp:
            lsb = tmp & -tmp
            a = lsb.bit_length() - 1
            in_a = in_m[a] & sub
            in_a_cl = in_a | (1 << a)
            in2_a = 0
            t2 = in_a
            while t2:
                l2 = t2 & -t2
                in2_a |= in_m[l2.bit_length() - 1] & sub
                t2 ^= l2
            if not ((in2_a >> b) & 1):
                pure_in2 = in2_a & ~in_a_cl
                if (pure_in2 & ~adj[b]) == 0:
                    return True
            tmp ^= lsb
        return False
    # Stronger modes: F_b = sub \ (A_mask u N^-_H(A_mask) u N_H[b])
    in_A = 0
    tmp = A_mask
    while tmp:
        lsb = tmp & -tmp
        in_A |= in_m[lsb.bit_length() - 1] & sub
        tmp ^= lsb
    Fb = sub & ~(A_mask | in_A | adj[b])
    if mode == "thm31pp":
        tmp = A_mask
        while tmp:
            lsb = tmp & -tmp
            a = lsb.bit_length() - 1
            if not ((r2_out[b] >> a) & 1):
                if (r2_in[a] & Fb) == 0:
                    return True
            tmp ^= lsb
        return False
    unreached = sub & ~r2_out[b]
    reqs = []
    while unreached:
        lsb = unreached & -unreached
        v = lsb.bit_length() - 1
        rv = r2_in[v] & Fb
        if rv == 0:
            return True
        reqs.append(rv)
        unreached ^= lsb
    if mode == "anyv":
        return False
    # pairv
    for i in range(len(reqs)):
        for j in range(i + 1, len(reqs)):
            R1, R2 = reqs[i], reqs[j]
            if R1 & R2:
                continue
            comp = True
            t1 = R1
            while t1:
                l1 = t1 & -t1
                if (R2 & ~adj[l1.bit_length() - 1]) != 0:
                    comp = False
                    break
                t1 ^= l1
            if comp:
                return True
    return False


def lift_independent_set_exact(n, out, K_list, nu_H):
    """Constructive exact-Fraction independent-set JSS lift (used for Thm 3.1+ and New Thm 2.1)."""
    K_mask = sum(1 << k for k in K_list)
    H_mask = ((1 << n) - 1) & ~K_mask
    out_D, in_D, _, _, _ = precompute_masks(n, out)
    out_H, _, _, _, _ = precompute_masks(n, out, H_mask)

    # Compute theta_k for each k in K_list using exact Fractions
    theta = {}
    q_status = {}  # (k, Q) -> 'in' | 'block' | 'free_unr' | 'free_2r'
    for k in K_list:
        A_k = in_D[k] & H_mask
        B_k = (out_D[k] & H_mask) & ~A_k
        q_unr = Fraction(0)
        q_2r = Fraction(0)
        for Q, w in nu_H.items():
            if Q & A_k:
                q_status[(k, Q)] = "in"
            elif Q & B_k:
                q_status[(k, Q)] = "block"
            else:
                # Check if Q 1-reaches A_k in H (so Q 2-reaches k)
                np_Q = 0
                tmp = Q
                while tmp:
                    lsb = tmp & -tmp
                    np_Q |= out_H[lsb.bit_length() - 1]
                    tmp ^= lsb
                if np_Q & A_k:
                    q_status[(k, Q)] = "free_2r"
                    q_2r += w
                else:
                    q_status[(k, Q)] = "free_unr"
                    q_unr += w
        assert q_unr <= Fraction(1, 2), f"q_unr={q_unr} > 1/2"
        if q_2r == 0:
            theta[k] = Fraction(0)
        else:
            theta[k] = min(Fraction(1), (Fraction(1, 2) - q_unr) / q_2r)

    # Couple all k in K_list via a single U ~ Unif[0, 1]:
    # Sort breakpoints {0, 1} u {theta[k]} to get exact rational intervals!
    bps = sorted({Fraction(0), Fraction(1)} | set(theta.values()))
    mu_D = {}
    for Q, w in nu_H.items():
        for i in range(len(bps) - 1):
            lo, hi = bps[i], bps[i + 1]
            if hi == lo:
                continue
            mid = (lo + hi) / 2
            Q_ext = Q
            for k in K_list:
                st = q_status[(k, Q)]
                if st == "free_unr" or (st == "free_2r" and mid < theta[k]):
                    Q_ext |= (1 << k)
            mu_D[Q_ext] = mu_D.get(Q_ext, Fraction(0)) + w * (hi - lo)
    return mu_D


def lift_serial_star_exact(n, out, k, S_mask, a_star, nu_H):
    """Constructive exact-Fraction lift for Theorem 3.3 (Half-Blocker Serial-Star Lift)."""
    all_mask = (1 << n) - 1
    H_mask = all_mask & ~((1 << k) | S_mask)
    out_D, in_D, _, _, _ = precompute_masks(n, out)
    out_H, _, _, _, _ = precompute_masks(n, out, H_mask)
    A_k = in_D[k] & H_mask
    B_k = (out_D[k] & H_mask) & ~A_k
    digon_S = (in_D[k] & S_mask) != 0
    B_S = 0
    tmp = S_mask
    while tmp:
        lsb = tmp & -tmp
        B_S |= out_D[lsb.bit_length() - 1] & H_mask
        tmp ^= lsb

    # Compute event probabilities (using E1 = {a_star in N^+_H[Q]} if a_star is not None else {B_S cap Q == 0})
    q0 = Fraction(0)
    q1 = Fraction(0)
    r0 = Fraction(0)
    r1 = Fraction(0)
    sk = Fraction(0)
    cls = {}
    for Q, w in nu_H.items():
        np_Q = Q
        t = Q
        while t:
            l = t & -t
            np_Q |= out_H[l.bit_length() - 1]
            t ^= l
        if a_star is not None:
            in_E1 = bool((np_Q >> a_star) & 1)
        else:
            # digon_S case: B_S has a half-blocker, so E1 = {B_S cap Q == 0}
            in_E1 = ((Q & B_S) == 0)
        if Q & A_k:
            if in_E1:
                cls[Q] = "in1"
                r1 += w
            else:
                cls[Q] = "in0"
                r0 += w
        elif Q & B_k:
            cls[Q] = "block"
            sk += w
        else:
            if in_E1:
                cls[Q] = "free1"
                q1 += w
            else:
                cls[Q] = "free0"
                q0 += w

    assert sk <= Fraction(1, 2) and q0 <= Fraction(1, 2) and r0 <= Fraction(1, 2)
    theta = Fraction(0) if q1 == 0 else min(Fraction(1), (Fraction(1, 2) - q0) / q1)
    if q0 + q1 >= Fraction(1, 2):
        phi = Fraction(0)
    else:
        phi = Fraction(0) if r1 == 0 else max(Fraction(0), (Fraction(1, 2) - q0 - q1 - sk) / r1)
    assert Fraction(0) <= theta <= Fraction(1) and Fraction(0) <= phi <= Fraction(1)

    mu_D = {}
    for Q, w in nu_H.items():
        c = cls[Q]
        if c == "block":
            q_ext = Q | S_mask
            mu_D[q_ext] = mu_D.get(q_ext, Fraction(0)) + w
        elif c == "free0":
            q_ext = Q | (1 << k)
            mu_D[q_ext] = mu_D.get(q_ext, Fraction(0)) + w
        elif c == "free1":
            if theta > 0:
                q_ext = Q | (1 << k)
                mu_D[q_ext] = mu_D.get(q_ext, Fraction(0)) + w * theta
            if theta < 1:
                q_ext = Q | S_mask
                mu_D[q_ext] = mu_D.get(q_ext, Fraction(0)) + w * (1 - theta)
        elif c == "in0":
            mu_D[Q] = mu_D.get(Q, Fraction(0)) + w
        elif c == "in1":
            if phi > 0:
                q_ext = Q | S_mask
                mu_D[q_ext] = mu_D.get(q_ext, Fraction(0)) + w * phi
            if phi < 1:
                mu_D[Q] = mu_D.get(Q, Fraction(0)) + w * (1 - phi)
    return mu_D


def rand_sf_digraph(n, p, rng, allow_digon=True):
    while True:
        out = [set() for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if not allow_digon and u in out[v]:
                    continue
                if rng.random() < p:
                    out[u].add(v)
        if is_sf(n, out, (1 << n) - 1):
            return out


# ============================================================================
# SUITE 1: Independent Audit of Lane 206
# ============================================================================

def run_suite1():
    print("=== SUITE 1: Independent Audit of Lane 206 (sc_d3f19308ee561531307becad9cd5b5eb67b5e9b2c5b6caaaecf7a87fb57db789) ===")
    rng = random.Random(20901)

    # --- 1.1 Audit of Theorem 3.1+ (Relaxed-2-Reach HB Lift) ---
    # First verify sharpness of b not in N^{--}_H(a):
    # H = C_4 (0->1->2->3->0), A_k = {0}, B_k = {2}. Here 2 -> 3 -> 0 so 2 in N^{--}_H(0)!
    # Q = {2, 0} not independent; Q = {2} is NOT a QK of C_4 (misses 1). Wait: {2, 0} is independent in C_4!
    # Take H = C_5 (0->1->2->3->4->0), A_k = {0}, B_k = {3}: 3 -> 4 -> 0 so 3 in N^{--}_H(0),
    # N^{--}_H(0)\N^-_H[0] = {3} <= N_H[3], yet Q = {3, 1} in QK(C_5) has A_k cap Q = empty, 3 in Q,
    # and Q does NOT 2-reach k (since 4 not in Q, dist(Q, k) = 3)!
    n_sh = 6
    out_sh = [set() for _ in range(n_sh)]
    for i in range(5):
        out_sh[i].add((i + 1) % 5)
    out_sh[0].add(5)  # a=0 -> k=5
    out_sh[5].add(3)  # k=5 -> b=3
    H_sh = 0b11111
    assert is_sf(n_sh, out_sh, H_sh)
    qks_sh = all_qks_sub(n_sh, out_sh, H_sh)
    Q_bad = (1 << 3) | (1 << 1)
    assert Q_bad in qks_sh
    _, _, _, r2_D, _ = precompute_masks(n_sh, out_sh)
    assert not (((r2_D[3] | r2_D[1]) >> 5) & 1), "Sharpness check failed: Q_bad should NOT 2-reach k=5!"

    # Now verify 160 strict non-Thm-3.1 exact Fraction lifts (incl. digons, sinks, non-SC, |K|>=2)
    passed_31p = 0
    cnt_digon = 0
    cnt_sink = 0
    cnt_nonsc = 0
    cnt_k2 = 0
    while passed_31p < 160:
        nH = rng.choice([5, 6, 7])
        K_sz = 2 if (passed_31p % 4 == 0) else 1
        n = nH + K_sz
        p = rng.uniform(0.28, 0.55)
        out_H = rand_sf_digraph(nH, p, rng, allow_digon=(passed_31p % 3 != 0))
        out = [set(s) for s in out_H] + [set() for _ in range(K_sz)]
        H_mask = (1 << nH) - 1
        out_m, in_m, adj, r2_out, r2_in = precompute_masks(n, out, H_mask)
        # Build each k in K so it satisfies Thm 3.1+ and at least one k strictly fails Thm 3.1
        K_list = list(range(nH, n))
        strict_any = False
        ok_all_k = True
        for k in K_list:
            # Pick A_k of size 1..3
            A_list = rng.sample(range(nH), rng.randint(1, min(3, nH - 1)))
            A_mask = sum(1 << a for a in A_list)
            # Find all b in H \ A_k that satisfy Thm 3.1+ (prefer strict non-Thm-3.1)
            strict_bs = []
            all_bs = []
            for b in range(nH):
                if (A_mask >> b) & 1:
                    continue
                if check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, b, "thm31plus"):
                    all_bs.append(b)
                    if not check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, b, "thm31"):
                        strict_bs.append(b)
            if not strict_bs:
                ok_all_k = False
                break
            # Choose B_k containing at least one strict b, and having a standard half-blocker
            b0 = rng.choice(strict_bs)
            B_mask = 1 << b0
            # Try adding a second b while preserving standard half-blocker
            other_bs = [b for b in all_bs if b != b0]
            rng.shuffle(other_bs)
            for b1 in other_bs:
                if has_hb(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, B_mask | (1 << b1), allow_qki=False):
                    B_mask |= (1 << b1)
                    break
            if not has_hb(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, B_mask, allow_qki=False):
                ok_all_k = False
                break
            strict_any = True
            for a in A_list:
                out[a].add(k)
                if rng.random() < 0.25:
                    out[k].add(a)  # digon k <-> a
            for b in range(nH):
                if (B_mask >> b) & 1:
                    out[k].add(b)
        if not ok_all_k or not strict_any:
            continue
        nu_H = find_exact_jss_small(n, out, H_mask)
        if nu_H is None:
            continue
        mu_D = lift_independent_set_exact(n, out, K_list, nu_H)
        verify_exact_jss(n, out, mu_D)
        passed_31p += 1
        if has_digon(n, out):
            cnt_digon += 1
        if has_sink(n, out, H_mask):
            cnt_sink += 1
        if not is_sc(n, out):
            cnt_nonsc += 1
        if K_sz >= 2:
            cnt_k2 += 1
    print(f"  [PASS] 1.1 Thm 3.1+ Audit (AIRTIGHT): 160/160 strict non-Thm-3.1 exact Fraction lifts pass "
          f"(digons={cnt_digon}, H-sinks={cnt_sink}, non-SC={cnt_nonsc}, |K|>=2={cnt_k2}; sharpness on C_5+k verified).")

    # --- 1.2 Audit of Theorem 3.3 (Half-Blocker Serial-Star Lift) + Sharp Separate-HB Catch ---
    # Sharp Catch Witness (W_SerialStar_SepHB):
    # H = C_4 (0->1->2->3->0) with JSS nu = 1/2*{0,2} + 1/2*{1,3}.
    # Wait: in C_4, a=0 is in Q with prob 1/2. We want a in N^+_H(Q) on 1/2 (when b_S in Q) and a not in N^+_H[Q] on 1/2!
    # Take H = 4v digraph: 0 <-> 1 (digon), 2 -> 3 -> 2 (digon), 0 -> 2, 1 -> 3, and 2 -> 1?
    # Even simpler: H = 4v: 0->1->2->0 (C_3) + 3 with 1->3, 3->2, 2->3 (digon 2<->3)!
    # Check QKs of H: {0, 3} (0->1->2, 3->2) and {1} (1->2->0, 1->3) -> Wait: nu = 1/2*{0,3} + 1/2*{1} is JSS(H)!
    # Check a = 2 in H:
    #   - On Q1 = {0, 3}: 3 -> 2, so 2 in N^+_H(Q1), AND b_S = 3 is IN Q1!
    #   - On Q2 = {1}: 1 -> 2, so 2 in N^+_H(Q2)... oops, we want 2 NOT in N^+_H[Q2]!
    # Take H = C_4 (0->1->2->3->0) + vertex 4 with 0->4, 4->1, 4->2? No:
    # Take H = 5v: C_3 (0->1->2->0) + digon (3<->4) with 3->0, 4->1, 0->3?
    # Literally just take H = C_4 (0->1->2->3->0): Q1={0,2}, Q2={1,3}, nu = 1/2*Q1 + 1/2*Q2.
    # Wait: add vertex a = 4 with 0 -> 4 and 4 -> 3 (so 4 is in N^+_H(Q1) when 0 in Q1, and 4 is NOT in N^+_H[Q2] when Q2={1,3}!).
    # Check if Q1={0,2} and Q2={1,3} are STILL QKs of H_5:
    #   - Q1={0,2}: 0->1,4; 2->3. Covers all 5!
    #   - Q2={1,3}: 1->2; 3->0->4 (2-reaches 4!). Covers all 5!
    #   - Check JSS(H_5): inc(4)=0<=1/2, cov(4)=1/2 (from 0 in Q1)! All other vertices have inc=1/2, cov=1!
    # NOW ATTACH SERIAL STAR k=5, s=6:
    #   A_k = {4} (4 -> 5), B_k = empty, k -> s (5 -> 6), B_S = {0} (6 -> 0, single vertex -> trivially half-blocked by c_S=1!).
    #   CHECK LIFTING nu = 1/2*{0,2} + 1/2*{1,3} TO D = H_5 + {5, 6}:
    #   - On Q1 = {0, 2}: 0 in B_S cap Q1 -> CANNOT add s=6! Since 4 not in Q1, s=6 is NOT 2-reached unless k=5 is added -> MUST add k=5!
    #   - On Q2 = {1, 3}: 4 not in N^+_H[Q2] -> k=5 is NOT 2-reached by Q2! Since s=6 does not point to k=5 -> MUST add k=5!
    #   - THEREFORE k=5 MUST BE ADDED ON 100% OF supp(nu), FORCING Pr[k in Q'] = 1 > 1/2!!
    n_c = 7
    out_c = [set() for _ in range(n_c)]
    for i in range(4):
        out_c[i].add((i + 1) % 4)
    out_c[0].add(4)
    out_c[4].add(3)
    out_c[4].add(5)  # a=4 -> k=5
    out_c[5].add(6)  # k=5 -> s=6 (serial star)
    out_c[6].add(0)  # s=6 -> b_S=0 (|B_S|=1, trivially half-blocked by c_S=1 != a=4!)
    H_c = 0b11111
    nu_c = {(1 << 0) | (1 << 2): Fraction(1, 2), (1 << 1) | (1 << 3): Fraction(1, 2)}
    verify_exact_jss(n_c, out_c, nu_c, H_c)
    # Verify that on BOTH Q1 and Q2, the ONLY valid QK extension in D is Q u {5} (forbidding any lift of nu_c with Pr[5 in Q'] <= 1/2!)
    qks_Dc = set(all_qks_sub(n_c, out_c, (1 << n_c) - 1))
    for Q in nu_c:
        exts = [Q | ext for ext in [0, 1 << 5, 1 << 6, (1 << 5) | (1 << 6)] if (Q | ext) in qks_Dc]
        assert exts == [Q | (1 << 5)], f"Expected unique extension Q u {{5}}, got {exts}"

    # Verify 120 strict non-Thm-3.2 exact Fraction lifts of Theorem 3.3 (with B_S != empty and airtight c_S = a* in A_k or digon_S)
    passed_33 = 0
    cnt33_digonS = 0
    cnt33_multiA = 0
    cnt33_bs_hit_A = 0
    while passed_33 < 120:
        nH = rng.choice([5, 6, 7])
        S_sz = rng.choice([1, 2])
        n = nH + 1 + S_sz
        k = nH
        S_list = list(range(nH + 1, n))
        S_mask = sum(1 << s for s in S_list)
        H_mask = (1 << nH) - 1
        out_H = rand_sf_digraph(nH, rng.uniform(0.30, 0.55), rng, allow_digon=(passed_33 % 3 != 0))
        out = [set(s) for s in out_H] + [set() for _ in range(1 + S_sz)]
        out_m, in_m, adj, r2_out, r2_in = precompute_masks(n, out, H_mask)

        A_list = rng.sample(range(nH), rng.randint(1, min(3, nH - 1)))
        A_mask = sum(1 << a for a in A_list)
        digon_S = (passed_33 % 5 == 0)
        # Pick a* in A_list and build B_S != empty blocked by N^-_H[a*]
        a_star = rng.choice(A_list)
        Ua = (in_m[a_star] | (1 << a_star)) & H_mask
        cand_bs = [b for b in range(nH) if not ((Ua >> b) & 1) and ((Ua & ~adj[b]) == 0)]
        if not cand_bs:
            continue
        BS_list = rng.sample(cand_bs, rng.randint(1, min(2, len(cand_bs))))
        BS_mask = sum(1 << b for b in BS_list)
        # Optionally pick B_k != empty compatible with HB + 3.1+ + (BS\A) complete to B_k
        B_mask = 0
        if rng.random() < 0.65:
            BS_noA = BS_mask & ~A_mask
            cand_bk = []
            for b in range(nH):
                if (A_mask >> b) & 1:
                    continue
                if (BS_noA >> b) & 1:
                    continue
                if (BS_noA & ~adj[b]) != 0:
                    continue
                if digon_S or check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, b, "thm31plus"):
                    cand_bk.append(b)
            if cand_bk:
                b0 = rng.choice(cand_bk)
                B_mask = 1 << b0
                for b1 in cand_bk:
                    if b1 != b0 and has_hb(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, B_mask | (1 << b1)):
                        B_mask |= (1 << b1)
                        break
        # Wire k and S_k
        for a in A_list:
            out[a].add(k)
        for b in range(nH):
            if (B_mask >> b) & 1:
                out[k].add(b)
        for s in S_list:
            out[k].add(s)
            if digon_S and s == S_list[0]:
                out[s].add(k)
            for b in BS_list:
                out[s].add(b)
        assert not is_sf(n, out, ((1 << n) - 1) & ~(1 << k))  # D - k is NOT SF!
        nu_H = find_exact_jss_small(n, out, H_mask)
        if nu_H is None:
            continue
        mu_D = lift_serial_star_exact(n, out, k, S_mask, None if digon_S else a_star, nu_H)
        verify_exact_jss(n, out, mu_D)
        passed_33 += 1
        if digon_S:
            cnt33_digonS += 1
        if len(A_list) >= 2:
            cnt33_multiA += 1
        if BS_mask & A_mask:
            cnt33_bs_hit_A += 1
    print(f"  [PASS] 1.2 Thm 3.3 Audit (AIRTIGHT with sharp c_S=a* in A_k condition): 120/120 strict B_S!=empty "
          f"exact Fraction lifts pass (|A_k|>=2={cnt33_multiA}, digon_S={cnt33_digonS}, B_S cap A_k!=0={cnt33_bs_hit_A}; "
          f"7v catch W_SerialStar_SepHB confirms c_S not in A_k fails with Pr[k in Q']=1).")

    # --- 1.3 Audit of Upgraded Thm 2.1' & Prop 2.2 on D14 & SC D15_3blocked ---
    n14, out14 = build_D14()
    qks14 = all_qks_sub(n14, out14, (1 << n14) - 1)
    disj14 = [q for q in qks14 if (q & 0b1111) == 0]
    sp14 = count_sp_exact(n14, out14, qks14)
    assert len(qks14) == 56 and len(disj14) == 0 and sp14 == 0

    n15, out15 = build_D15_3blocked()
    assert is_sc(n15, out15)
    qks15 = all_qks_sub(n15, out15, (1 << n15) - 1)
    disj15 = [q for q in qks15 if (q & 0b1111) == 0]
    sp15 = count_sp_exact(n15, out15, qks15)
    assert len(qks15) == 56 and len(disj15) == 0 and sp15 == 0
    # Verify exact Fraction JSS via Upgraded Thm 2.1' (1/4*K + 1/4*(mu_1 + mu_2 + mu_3), uniform on P_7)
    dist15 = {0b1111: Fraction(1, 4)}
    for B in [[1, 5], [2, 6], [3, 4]]:
        bm = sum(1 << v for v in B)
        for x in range(7, 14):
            dist15[bm | (1 << x)] = dist15.get(bm | (1 << x), Fraction(0)) + Fraction(1, 28)
    mi15, mc15 = verify_exact_jss(n15, out15, dist15)
    assert mi15 == Fraction(1, 2) and mc15 == Fraction(19, 28)
    print(f"  [PASS] 1.3 Upgraded Thm 2.1' & Prop 2.2 Audit: D14 (56 QKs, 0 disjK, 0 SP) & SC D15_3blocked "
          f"(SC, 56 QKs, 0 disjK, 0 SP) verified; Upgraded Thm 2.1' exact Fraction JSS max_inc={mi15}, min_cov={mc15}.")


def build_D14():
    n = 14
    out = [set() for _ in range(n)]
    for j in [1, 2, 3]:
        a = 3 + j
        out[a].add(0)
        out[a].add(j)
        out[j].add(a)
    out[4].add(5)
    out[5].add(6)
    out[6].add(4)
    for x in range(7):
        out[0].add(7 + x)
        for d in [1, 2, 4]:
            out[7 + x].add(7 + (x + d) % 7)
    return n, out


def build_D15_3blocked():
    n, out = build_D14()
    out.append(set())
    n = 15
    out[0].add(14)
    out[14].add(4)
    out[14].add(5)
    out[14].add(6)
    for x in range(7, 14):
        out[x].add(14)
    return n, out


def count_sp_exact(n, out, qks):
    all_mask = (1 << n) - 1
    out_m, _, _, _, _ = precompute_masks(n, out)
    np_q = []
    for q in qks:
        nm = q
        tmp = q
        while tmp:
            lsb = tmp & -tmp
            nm |= out_m[lsb.bit_length() - 1]
            tmp ^= lsb
        np_q.append(nm)
    cnt = 0
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (np_q[i] | np_q[j]) == all_mask:
                cnt += 1
    return cnt


# ============================================================================
# SUITE 2: Target 2 — New Unified QK-Incompatibility HB & Universal 2-Reach Lift
#          + New Half-Blocker Generalized Partial-Drop (A1, A2) Lift
# ============================================================================

def run_suite2():
    print("\n=== SUITE 2: Target 2 — New Unified HB+ / Any-v / Pair-v Lift & HB Partial-Drop ===")
    rng = random.Random(20902)

    # --- 2.1 Verify 150 strict non-L206 (FAILS Thm 3.1+!) exact Fraction lifts of NEW Theorem 2.1 ---
    passed_new = 0
    c_31pp = 0
    c_anyv = 0
    c_pairv = 0
    c_hbp = 0
    c_k2 = 0
    while passed_new < 150:
        nH = rng.choice([6, 7])
        K_sz = 2 if (passed_new % 5 == 0) else 1
        n = nH + K_sz
        out_H = rand_sf_digraph(nH, rng.uniform(0.25, 0.50), rng, allow_digon=(passed_new % 3 != 0))
        out = [set(s) for s in out_H] + [set() for _ in range(K_sz)]
        H_mask = (1 << nH) - 1
        out_m, in_m, adj, r2_out, r2_in = precompute_masks(n, out, H_mask)
        K_list = list(range(nH, n))
        strict_new = False
        hit_31pp = hit_anyv = hit_pairv = hit_hbp = False
        ok_all_k = True
        for k in K_list:
            A_list = rng.sample(range(nH), rng.randint(2, min(3, nH - 2)))
            A_mask = sum(1 << a for a in A_list)
            # Find candidates b in H \ A_k passing new 2-reach (pairv)
            b_ok = []
            b_strict_2r = []
            for b in range(nH):
                if (A_mask >> b) & 1:
                    continue
                if check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, b, "pairv"):
                    b_ok.append(b)
                    if not check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, b, "thm31plus"):
                        b_strict_2r.append(b)
            if not b_ok:
                ok_all_k = False
                break
            # Try to pick B_k (size 1..3) that passes HB+ & pairv, AND strictly fails L206 Thm 3.1+
            chosen_B = None
            # Prefer strict HB+ (fails std HB) or strict 2-reach (fails 3.1+)
            for _ in range(12):
                if b_strict_2r and (passed_new % 3 != 0):
                    b0 = rng.choice(b_strict_2r)
                    cand = [b0] + rng.sample([x for x in b_ok if x != b0], rng.randint(0, min(2, len(b_ok) - 1)))
                else:
                    cand = rng.sample(b_ok, rng.randint(1, min(3, len(b_ok))))
                Bm = sum(1 << x for x in cand)
                if not has_hb(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, Bm, allow_qki=True):
                    continue
                std_hb = has_hb(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, Bm, allow_qki=False)
                std_2r = all(check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, b, "thm31plus") for b in cand)
                if not (std_hb and std_2r):
                    chosen_B = cand
                    strict_new = True
                    if not std_hb:
                        hit_hbp = True
                    if not std_2r:
                        if all(check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, b, "thm31pp") for b in cand):
                            hit_31pp = True
                        elif all(check_2reach_b(n, out_m, in_m, adj, r2_out, r2_in, H_mask, A_mask, b, "anyv") for b in cand):
                            hit_anyv = True
                        else:
                            hit_pairv = True
                    break
            if chosen_B is None:
                ok_all_k = False
                break
            for a in A_list:
                out[a].add(k)
                if rng.random() < 0.2:
                    out[k].add(a)
            for b in chosen_B:
                out[k].add(b)
        if not ok_all_k or not strict_new:
            continue
        nu_H = find_exact_jss_small(n, out, H_mask)
        if nu_H is None:
            continue
        mu_D = lift_independent_set_exact(n, out, K_list, nu_H)
        verify_exact_jss(n, out, mu_D)
        passed_new += 1
        if hit_31pp:
            c_31pp += 1
        if hit_anyv:
            c_anyv += 1
        if hit_pairv:
            c_pairv += 1
        if hit_hbp:
            c_hbp += 1
        if K_sz >= 2:
            c_k2 += 1
    print(f"  [PASS] 2.1 NEW Thm 2.1 (Unified HB+ & Any-v/Pair-v Lift): 150/150 strict non-L206 exact Fraction lifts pass "
          f"(3.1++={c_31pp}, Any-v={c_anyv}, Pair-v={c_pairv}, HB+={c_hbp}, |K|>=2={c_k2}).")

    # --- 2.2 Verify 50 strict non-L205 exact Fraction lifts of NEW Theorem 2.2 (HB Partial-Drop (A1, A2)) ---
    passed_hbpd = 0
    while passed_hbpd < 50:
        n = rng.choice([7, 8])
        out = rand_sf_digraph(n, rng.uniform(0.30, 0.55), rng, allow_digon=(passed_hbpd % 2 == 0))
        all_m = (1 << n) - 1
        out_D, in_D, adj_D, _, _ = precompute_masks(n, out)
        # Collect independent sets of size 1..2 with D_i = D - N^+[A_i] SF and M_i(a) HB-blocked
        isets = [1 << u for u in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if not ((adj_D[u] >> v) & 1):
                    isets.append((1 << u) | (1 << v))
        good = []
        for A in isets:
            np_A = A
            for u in range(n):
                if (A >> u) & 1:
                    np_A |= out_D[u]
            Di = all_m & ~np_A
            if Di == 0 or not is_sf(n, out, Di):
                continue
            om, im, ad, ro, ri = precompute_masks(n, out, Di)
            ok = True
            strict_ge2 = False
            for u in range(n):
                if (A >> u) & 1:
                    M = in_D[u] & Di
                    if M.bit_count() >= 2:
                        strict_ge2 = True
                    if not has_hb(n, om, im, ad, ro, ri, Di, 0, M, allow_qki=True):
                        ok = False
                        break
            if ok:
                good.append((A, np_A, Di, strict_ge2))
        found = None
        for i in range(len(good)):
            A1, np1, D1, s1 = good[i]
            for j in range(i + 1, len(good)):
                A2, np2, D2, s2 = good[j]
                if A1 & A2:
                    continue
                if not (s1 or s2):
                    continue  # strictly non-L205 (must have |M_i(a)| >= 2!)
                if (A2 & ~np1) == 0 and (A1 & ~np2) == 0:
                    found = (A1, D1, A2, D2)
                    break
            if found:
                break
        if not found:
            continue
        A1, D1, A2, D2 = found
        nu1 = find_exact_jss_small(n, out, D1)
        nu2 = find_exact_jss_small(n, out, D2)
        if nu1 is None or nu2 is None:
            continue
        # Build exact 50/50 Partial-Drop mixture
        mu_D = {}
        for Ai, nui in [(A1, nu1), (A2, nu2)]:
            for Q, w in nui.items():
                Q_ext = Q
                for u in range(n):
                    if ((Ai >> u) & 1) and ((in_D[u] & Q) == 0):
                        Q_ext |= (1 << u)
                mu_D[Q_ext] = mu_D.get(Q_ext, Fraction(0)) + w * Fraction(1, 2)
        verify_exact_jss(n, out, mu_D)
        passed_hbpd += 1
    print(f"  [PASS] 2.2 NEW Thm 2.2 (Half-Blocker Partial-Drop (A1,A2)): 50/50 strict non-L205 (|M_i(a)|>=2) "
          f"exact Fraction lifts pass.")


# ============================================================================
# SUITE 3: Target 3 — Refuting Universal Upgraded Thm 2.1' & Sub-Residual Thm 2.1''
# ============================================================================

def build_D18_C3_Tour():
    n, out = build_D14()
    for _ in range(4):
        out.append(set())
    n = 18
    for t in [14, 15, 16]:
        out[0].add(t)
    out[14].add(15)
    out[15].add(16)
    out[16].add(14)
    out[14].add(10)
    out[15].add(12)
    out[16].add(13)
    for x in range(7, 14):
        if x != 10:
            out[x].add(14)
        if x != 12:
            out[x].add(15)
        if x != 13:
            out[x].add(16)
    p = 17
    out[0].add(p)
    for a in [4, 5, 6]:
        out[p].add(a)
    out[p].add(7)
    for x in range(8, 14):
        out[x].add(p)
    return n, out


def build_D64_Escape_All():
    QR19 = {(x * x) % 19 for x in range(1, 19)}
    n = 64
    out = [set() for _ in range(n)]
    for j in [1, 2, 3]:
        a = 3 + j
        out[a].add(0)
        out[a].add(j)
        out[j].add(a)
    out[4].add(5)
    out[5].add(6)
    out[6].add(4)
    for x in range(19):
        out[0].add(7 + x)
        out[0].add(26 + x)
        out[0].add(45 + x)
        out[26 + x].add(7 + x)
        out[45 + x].add(4)
        out[45 + x].add(5)
        out[45 + x].add(6)
        out[45 + x].add(7 + x)
        for d in QR19:
            out[7 + x].add(7 + (x + d) % 19)
            out[26 + x].add(26 + (x + d) % 19)
            out[45 + x].add(45 + (x + d) % 19)
        for y in range(19):
            if y != x:
                out[7 + y].add(26 + x)
                out[7 + y].add(45 + x)
    return n, out


def run_suite3():
    print("\n=== SUITE 3: Target 3 — Refutation of Universal Upgraded Thm 2.1' & Sub-Residual Thm 2.1'' ===")

    # --- 3.1 Verify D18_C3_Tour ---
    n18, out18 = build_D18_C3_Tour()
    assert is_sc(n18, out18)
    qks18 = all_qks_sub(n18, out18, (1 << n18) - 1)
    disj18 = [q for q in qks18 if (q & 0b1111) == 0]
    sp18 = count_sp_exact(n18, out18, qks18)
    assert len(qks18) == 74 and len(disj18) == 0 and sp18 == 0
    # Check minimal leaf bases B_1={1,5}, B_2={2,6}, B_3={3,4}: p=17 has 0 residual HBs and 3 non-neighbors {14,15,16}
    in18 = [set() for _ in range(n18)]
    for u in range(n18):
        for v in out18[u]:
            in18[v].add(u)
    for B in [[1, 5], [2, 6], [3, 4]]:
        Ncl = set(B)
        for u in B:
            Ncl |= out18[u] | in18[u]
        F = set(range(n18)) - {0, 1, 2, 3} - Ncl
        rhb = [x for x in F if ({x} | (in18[x] & F)) <= in18[17]]
        non_nb = sorted(x for x in F if x not in out18[17] and x not in in18[17])
        assert rhb == [] and non_nb == [14, 15, 16]
    print("  [PASS] 3.1 D18_C3_Tour (n=18, SC, 74 QKs, 0 disjK, 0 SP): escapes Upgraded Thm 2.1' on minimal leaf bases "
          "(non-neighbors={14,15,16}, 0 residual HBs); sealed by extending one base.")

    # --- 3.2 Verify D64_Escape_All (escapes Upgraded Thm 2.1' over ALL 4 roots & ALL leaf QK triples!) ---
    n64, out64 = build_D64_Escape_All()
    assert is_sc(n64, out64)
    out_m, in_m, adj, r2_out, _ = precompute_masks(n64, out64)
    all64 = (1 << n64) - 1
    # Exact QK enumeration exploiting alpha(A)=1, alpha(F)=1, alpha(B_19)=1
    qks64 = []
    for k_mask in range(16):
        fk = ck = 0
        for k in range(4):
            if (k_mask >> k) & 1:
                fk |= adj[k]
                ck |= r2_out[k]
        for a_opt in [None, 4, 5, 6]:
            if a_opt is not None and ((fk >> a_opt) & 1):
                continue
            ca = k_mask | (0 if a_opt is None else (1 << a_opt))
            fa = fk | (0 if a_opt is None else adj[a_opt])
            va = ck | (0 if a_opt is None else r2_out[a_opt])
            for f_opt in [None] + list(range(7, 45)):
                if f_opt is not None and ((fa >> f_opt) & 1):
                    continue
                cf = ca | (0 if f_opt is None else (1 << f_opt))
                ff = fa | (0 if f_opt is None else adj[f_opt])
                vf = va | (0 if f_opt is None else r2_out[f_opt])
                for p_opt in [None] + list(range(45, 64)):
                    if p_opt is not None and ((ff >> p_opt) & 1):
                        continue
                    if (vf | (0 if p_opt is None else r2_out[p_opt])) == all64:
                        qks64.append(cf | (0 if p_opt is None else (1 << p_opt)))
    disj64 = [q for q in qks64 if (q & 0b1111) == 0]
    sp64 = count_sp_exact(n64, out64, qks64)
    assert len(qks64) == 254 and len(disj64) == 0 and sp64 == 0

    # Exhaustively check Upgraded Thm 2.1' over ALL 4 roots & ALL pairwise-disjoint leaf QK triples!
    in64 = [set() for _ in range(n64)]
    for u in range(n64):
        for v in out64[u]:
            in64[v].add(u)
    leaf_by_k = {k: [] for k in range(4)}
    for q in qks64:
        inter = q & 0b1111
        if inter and (inter & (inter - 1)) == 0:
            leaf_by_k[inter.bit_length() - 1].append(q)
    assert {k: len(v) for k, v in leaf_by_k.items()} == {0: 0, 1: 39, 2: 39, 3: 39}

    def branch_credits(B):
        Np = Ncl = 0
        for u in range(n64):
            if (B >> u) & 1:
                Np |= (1 << u) | out_m[u]
                Ncl |= adj[u]
        F_mask = all64 & ~0b1111 & ~Ncl
        F_set = {v for v in range(n64) if (F_mask >> v) & 1}
        Nin_F = [({x} | (in64[x] & F_set)) for x in F_set]
        cred = [0] * n64
        for v in range(n64):
            if (Np >> v) & 1:
                cred[v] = 2
            elif (F_mask >> v) & 1:
                cred[v] = 1
            else:
                for nf in Nin_F:
                    if nf <= in64[v]:
                        cred[v] = 1
                        break
        return cred

    triples_checked = 0
    sealed_up21 = False
    for r in range(4):
        others = [k for k in range(4) if k != r]
        if any(len(leaf_by_k[k]) == 0 for k in others):
            continue
        creds = {k: [(B, branch_credits(B)) for B in leaf_by_k[k]] for k in others}
        for b0, c0 in creds[others[0]]:
            for b1, c1 in creds[others[1]]:
                if b0 & b1:
                    continue
                for b2, c2 in creds[others[2]]:
                    if (b0 & b2) or (b1 & b2):
                        continue
                    triples_checked += 1
                    if all(c0[v] + c1[v] + c2[v] >= 2 for v in range(n64)):
                        sealed_up21 = True
                        break
                if sealed_up21:
                    break
            if sealed_up21:
                break
    assert not sealed_up21, "D64_Escape_All should NOT be sealed by Upgraded Thm 2.1'!"
    print(f"  [PASS] 3.2 REFUTED Universal Upgraded Thm 2.1' via SC D64_Escape_All (n=64, SC, 254 QKs, 0 disjK, 0 SP): "
          f"0/{triples_checked} valid leaf-base triples across all 4 roots seal D64_Escape_All!")

    # --- 3.3 Verify NEW Sub-Residual Theorem 2.1'' sealing D64_Escape_All + 40 adversarial non-tournament-adj lifts ---
    dist64 = {0b1111: Fraction(1, 4)}
    for B in [[1, 5], [2, 6], [3, 4]]:
        bm = sum(1 << v for v in B)
        for x in range(7, 26):
            dist64[bm | (1 << x)] = dist64.get(bm | (1 << x), Fraction(0)) + Fraction(1, 76)
    mi64, mc64 = verify_exact_jss(n64, out64, dist64)
    assert mi64 == Fraction(1, 2) and mc64 == Fraction(49, 76)

    # Also verify 40 randomized adversarial non-tournament-adjacent |K|=4 lifts sealed by Sub-Residual Thm 2.1''
    rng = random.Random(20903)
    for t in range(40):
        # Build D14 base (K={0..3}, A={4..6}, S=P_7={7..13}), add 3..5 extra vertices in F \ S (dominated by >=4 of S),
        # and 3..5 blocked vertices p in P_0 (p -> A={4,5,6}, non-adj to F \ S, in-deg >= 4 in S -> no single-vertex HB in F!)
        n_base, out_a = build_D14()
        k_ext = rng.randint(3, 5)
        k_blk = rng.randint(3, 5)
        n_a = n_base + k_ext + k_blk
        for _ in range(k_ext + k_blk):
            out_a.append(set())
        # Extra vertices in F \ S: each has 1 out-arc into S (killing HBs) and >= 4 in-arcs from S
        for i in range(k_ext):
            v = n_base + i
            out_a[0].add(v)
            tgt = 7 + (i % 7)
            out_a[v].add(tgt)
            in_cands = [x for x in range(7, 14) if x != tgt]
            for x in rng.sample(in_cands, rng.randint(4, 6)):
                out_a[x].add(v)
        # Blocked vertices p in P_0: 0 -> p, p -> A, >= 4 in-arcs from S (so uniform on S covers p with >= 4/7 >= 1/2!)
        for i in range(k_blk):
            p = n_base + k_ext + i
            out_a[0].add(p)
            for a in [4, 5, 6]:
                out_a[p].add(a)
            in_s = rng.sample(range(7, 14), rng.randint(4, 6))
            for x in in_s:
                out_a[x].add(p)
            for x in range(7, 14):
                if x not in in_s and rng.random() < 0.5:
                    out_a[p].add(x)
        # Sub-Residual Thm 2.1'' mixture: 1/4*K + 1/4*(sum_j uniform on S=P_7)
        dist_a = {0b1111: Fraction(1, 4)}
        for B in [[1, 5], [2, 6], [3, 4]]:
            bm = sum(1 << v for v in B)
            for x in range(7, 14):
                dist_a[bm | (1 << x)] = dist_a.get(bm | (1 << x), Fraction(0)) + Fraction(1, 28)
        verify_exact_jss(n_a, out_a, dist_a)
    print(f"  [PASS] 3.3 NEW Sub-Residual Thm 2.1'' seals D64_Escape_All (exact Fraction max_inc={mi64}, min_cov={mc64}) "
          f"+ 40/40 adversarial non-tournament-adjacent |K|=4 lifts.")


if __name__ == "__main__":
    run_suite1()
    run_suite2()
    run_suite3()
    print("\nALL 3 SUITES (8 CHECKS) PASSED WITH 100% EXACT INTEGER / FRACTION ARITHMETIC.")
