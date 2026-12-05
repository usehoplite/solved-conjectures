#!/usr/bin/env python3
"""
Exact integer / fractions.Fraction verifier for SQK Lane 182:
  - Target 1: Independent Audit of Lane 180 (Thms 2.1, 2.2, 2.3, 2.4 + all 4,232 n=6 oriented SC certs).
  - Target 2: Universal Induction & New Structural Theorems (Generalized In-Domination,
              Sharpened CL-Lift & Adjacent Peeling Coupling, Source-Allowing All-In-Digon Peeling,
              Exact B-Relaxed Obstruction & Extended CL-Lift).
  - Target 3: Diameter<=2 / All-King alpha<=2 JointStrongSim + n=6 All-SC (arbitrary digons) cross-checks.
"""

from fractions import Fraction
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------- Core Digraph Primitives (bitmask representation) ----------

def in_masks(n, out):
    ins = [0] * n
    for u in range(n):
        m = out[u]
        for v in range(n):
            if (m >> v) & 1:
                ins[v] |= (1 << u)
    return ins


def is_source_free(n, out):
    ins = in_masks(n, out)
    return all(ins[v] != 0 for v in range(n))


def is_strongly_connected(n, out):
    if n == 0:
        return True
    all_m = (1 << n) - 1
    vis = 1
    fr = 1
    while fr:
        nxt = 0
        for u in range(n):
            if (fr >> u) & 1:
                nxt |= out[u]
        nxt &= ~vis
        vis |= nxt
        fr = nxt
    if vis != all_m:
        return False
    ins = in_masks(n, out)
    vis = 1
    fr = 1
    while fr:
        nxt = 0
        for u in range(n):
            if (fr >> u) & 1:
                nxt |= ins[u]
        nxt &= ~vis
        vis |= nxt
        fr = nxt
    return vis == all_m


def is_independent(n, out, mask):
    for u in range(n):
        if (mask >> u) & 1:
            if out[u] & mask:
                return False
    return True


def closed_out_nbr(n, out, mask):
    r = mask
    for u in range(n):
        if (mask >> u) & 1:
            r |= out[u]
    return r


def two_reach(n, out, mask):
    r1 = closed_out_nbr(n, out, mask)
    r2 = r1
    for u in range(n):
        if (r1 >> u) & 1:
            r2 |= out[u]
    return r2


def all_qks(n, out):
    all_m = (1 << n) - 1
    if n == 0:
        return [0]
    qks = []
    for mask in range(1, 1 << n):
        if is_independent(n, out, mask) and two_reach(n, out, mask) == all_m:
            qks.append(mask)
    return qks


def find_strong_p_dist(n, out):
    """Return exact Fraction distribution {qk_mask: Fraction} if Strong P(D) holds, else None."""
    if n == 0:
        return {0: Fraction(1)}
    all_m = (1 << n) - 1
    qks = all_qks(n, out)
    nplus = [closed_out_nbr(n, out, q) for q in qks]
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (nplus[i] | nplus[j]) == all_m:
                return {qks[i]: Fraction(1, 2), qks[j]: Fraction(1, 2)}
    return None


def verify_jss_dist(n, out, dist, relaxed_B=0):
    """Verify in exact Fraction arithmetic that dist is a valid (B-relaxed) JointStrongSim dist."""
    assert sum(dist.values()) == Fraction(1), f"probs sum to {sum(dist.values())}"
    all_m = (1 << n) - 1
    target_reach = all_m & ~relaxed_B
    p_in = [Fraction(0)] * n
    p_cov = [Fraction(0)] * n
    for q, prob in dist.items():
        assert prob >= 0, f"negative prob {prob}"
        if prob == 0:
            continue
        assert is_independent(n, out, q), f"Q={bin(q)} not independent"
        assert (two_reach(n, out, q) & target_reach) == target_reach, (
            f"Q={bin(q)} fails to 2-reach V\\B"
        )
        nplus = closed_out_nbr(n, out, q)
        for v in range(n):
            if (q >> v) & 1:
                p_in[v] += prob
            if (nplus >> v) & 1:
                p_cov[v] += prob
    for v in range(n):
        assert p_in[v] <= Fraction(1, 2), f"v={v}: Pr[v in Q]={p_in[v]} > 1/2"
        assert p_cov[v] >= Fraction(1, 2), f"v={v}: Pr[v in N^+[Q]]={p_cov[v]} < 1/2"
    return p_in, p_cov


def induced_subdigraph(n, out, keep_verts):
    """Return (k, sub_out, keep_verts) where keep_verts[i] is original vertex id."""
    idx = {v: i for i, v in enumerate(keep_verts)}
    k = len(keep_verts)
    sub_out = [0] * k
    for i, u in enumerate(keep_verts):
        m = out[u]
        for j, v in enumerate(keep_verts):
            if (m >> v) & 1:
                sub_out[i] |= (1 << j)
    return k, sub_out


def build_b_relaxed_dist(n, out, B_mask):
    """
    Constructive implementation of Lane 177 Lemma 2.1 (B-Relaxed JointStrongSim)
    for small digraphs (n <= 6) where every nonempty source-free induced subdigraph
    satisfies Strong P(D). Returns exact Fraction distribution on V(H).
    """
    if n == 0:
        return {0: Fraction(1)}
    ins = in_masks(n, out)
    sources = [v for v in range(n) if ins[v] == 0]
    if not sources:
        d = find_strong_p_dist(n, out)
        assert d is not None, "Expected Strong P on small source-free induced subdigraph"
        return d
    s = sources[0]
    assert (B_mask >> s) & 1, "Source outside B"
    # Branch 1: H1 = H - N^+[s], B1 = (B union S(H1)) cap V(H1)
    nplus_s = (1 << s) | out[s]
    keep1 = [v for v in range(n) if not ((nplus_s >> v) & 1)]
    k1, out1 = induced_subdigraph(n, out, keep1)
    ins1 = in_masks(k1, out1)
    B1 = 0
    for i, v in enumerate(keep1):
        if ((B_mask >> v) & 1) or ins1[i] == 0:
            B1 |= (1 << i)
    d1_sub = build_b_relaxed_dist(k1, out1, B1)
    # Lift Q1 -> {s} U Q1
    dist = {}
    for q_sub, prob in d1_sub.items():
        q_orig = (1 << s)
        for i, v in enumerate(keep1):
            if (q_sub >> i) & 1:
                q_orig |= (1 << v)
        dist[q_orig] = dist.get(q_orig, Fraction(0)) + prob * Fraction(1, 2)

    # Branch 2: H2 = H - {s}, peel any new sources W = S(H2) \ B iteratively?
    # Recall Lane 177 Lemma 2.1: H - s has source set S(H-s) <= B U N^+(s).
    # Let W = S(H-s) \ B <= N^+(s). Note W is an independent set with no in-arcs in H-s!
    # Actually in H - s, every w in W has in-degree 0 in H - s, so setting
    # H2 = (H - s) - N^+[W] with B2 = (B U S(H2)) cap V(H2), and lifting Q2 -> W U Q2!
    keep_ms = [v for v in range(n) if v != s]
    k_ms, out_ms = induced_subdigraph(n, out, keep_ms)
    ins_ms = in_masks(k_ms, out_ms)
    W_orig = [keep_ms[i] for i in range(k_ms) if ins_ms[i] == 0 and not ((B_mask >> keep_ms[i]) & 1)]
    W_mask = 0
    for w in W_orig:
        W_mask |= (1 << w)
    forbid2 = (1 << s) | closed_out_nbr(n, out, W_mask)
    keep2 = [v for v in range(n) if not ((forbid2 >> v) & 1)]
    k2, out2 = induced_subdigraph(n, out, keep2)
    ins2 = in_masks(k2, out2)
    B2 = 0
    for i, v in enumerate(keep2):
        if ((B_mask >> v) & 1) or ins2[i] == 0:
            B2 |= (1 << i)
    d2_sub = build_b_relaxed_dist(k2, out2, B2)
    for q_sub, prob in d2_sub.items():
        q_orig = W_mask
        for i, v in enumerate(keep2):
            if (q_sub >> i) & 1:
                q_orig |= (1 << v)
        dist[q_orig] = dist.get(q_orig, Fraction(0)) + prob * Fraction(1, 2)

    verify_jss_dist(n, out, dist, relaxed_B=B_mask)
    return dist


# ---------- Suite 1: Independent Audit of Lane 180 ----------

def suite1_audit_l180():
    print("=== Suite 1: Independent Audit of Lane 180 ===")
    rng = random.Random(18201)

    # 1.1 Theorem 2.1: Two-Vector <-> Single-Vector (P, M, w) identity
    for trial in range(100):
        n = rng.randint(2, 6)
        out = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    out[u] |= (1 << v)
        a = [Fraction(rng.randint(0, 10), rng.randint(1, 5)) for _ in range(n)]
        b = [Fraction(rng.randint(0, 10), rng.randint(1, 5)) for _ in range(n)]
        c = [min(a[v], b[v]) for v in range(n)]
        P = [v for v in range(n) if a[v] > b[v]]
        M = [v for v in range(n) if a[v] <= b[v]]
        w = [abs(a[v] - b[v]) for v in range(n)]
        half_ab = (sum(a) + sum(b)) * Fraction(1, 2)
        half_w = sum(w) * Fraction(1, 2)
        for q in all_qks(n, out):
            nplus = closed_out_nbr(n, out, q)
            lhs_ab = sum(a[v] for v in range(n) if (nplus >> v) & 1) + sum(
                b[v] for v in range(n) if not ((q >> v) & 1)
            )
            lhs_pm = sum(w[v] for v in P if (nplus >> v) & 1) + sum(
                w[v] for v in M if not ((q >> v) & 1)
            )
            extra = sum(c[v] for v in range(n) if ((nplus & ~q) >> v) & 1)
            assert (lhs_ab - half_ab) == (lhs_pm - half_w) + extra
            assert extra >= 0
    print("  [PASS] Thm 2.1: Two-Vector <-> Single-Vector (P,M,w) exact identity on 100 digraphs (incl. digons/sinks/sources)")

    # 1.2 Theorem 2.2: Source-Free Out-Neighborhood Peeling / CL-Lift + Sharpened R(u) cap M bound
    cl_checked = 0
    r_le_1_checked = 0
    while cl_checked < 150:
        n = rng.randint(3, 6)
        out = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    out[u] |= (1 << v)
        if not is_source_free(n, out):
            continue
        ins = in_masks(n, out)
        for u in range(n):
            nplus_u = (1 << u) | out[u]
            keep = [v for v in range(n) if not ((nplus_u >> v) & 1)]
            k, sub_out = induced_subdigraph(n, out, keep)
            if not is_source_free(k, sub_out):
                continue
            nu = find_strong_p_dist(k, sub_out)
            assert nu is not None
            R_orig = ins[u] & ~out[u]
            # Lift nu via CL-lift
            lifted = {}
            q_prob = Fraction(0)
            for q_sub, prob in nu.items():
                q_orig = 0
                for i, v in enumerate(keep):
                    if (q_sub >> i) & 1:
                        q_orig |= (1 << v)
                if (q_orig & R_orig) == 0:
                    q_tilde = q_orig | (1 << u)
                    q_prob += prob
                else:
                    q_tilde = q_orig
                assert is_independent(n, out, q_tilde)
                assert two_reach(n, out, q_tilde) == (1 << n) - 1
                lifted[q_tilde] = lifted.get(q_tilde, Fraction(0)) + prob
            # Check exact marginals
            p_in = [Fraction(0)] * n
            p_cov = [Fraction(0)] * n
            for qt, prob in lifted.items():
                np_t = closed_out_nbr(n, out, qt)
                for v in range(n):
                    if (qt >> v) & 1:
                        p_in[v] += prob
                    if (np_t >> v) & 1:
                        p_cov[v] += prob
            assert p_in[u] == q_prob and p_cov[u] == Fraction(1)
            for v in range(n):
                if (out[u] >> v) & 1:
                    assert p_in[v] == Fraction(0) and p_cov[v] >= q_prob
                elif v != u:
                    assert p_in[v] <= Fraction(1, 2) and p_cov[v] >= Fraction(1, 2)
                    if (R_orig >> v) & 1:
                        assert Fraction(1) - p_in[v] >= q_prob  # Sharpened R(u) cap M bound!
            if bin(R_orig).count("1") <= 1:
                assert q_prob >= Fraction(1, 2)
                r_le_1_checked += 1
            cl_checked += 1
            break
    assert r_le_1_checked >= 20
    print(f"  [PASS] Thm 2.2: CL-lift + sharpened R(u) bound verified on {cl_checked} instances ({r_le_1_checked} with |R|<=1)")

    # 1.3 Theorem 2.3: False Twins, True Twins (d^-_{D-v}(u)>=1 and =0), Asym Dominated, & Generalized In-Dominated
    ft_cnt = tt_pos_cnt = tt_zero_cnt = gen_indom_cnt = 0
    for trial in range(40):
        # Build random source-free D' on n'=4..5
        n0 = rng.randint(3, 5)
        while True:
            out0 = [0] * n0
            for u in range(n0):
                for v in range(n0):
                    if u != v and rng.random() < 0.4:
                        out0[u] |= (1 << v)
            if is_source_free(n0, out0):
                break
        mu0 = find_strong_p_dist(n0, out0)
        assert mu0 is not None
        u = rng.randrange(n0)
        v = n0
        n = n0 + 1

        # Case 1: False Twin v of u
        out_ft = list(out0) + [out0[u]]
        for x in range(n0):
            if (out0[x] >> u) & 1:
                out_ft[x] |= (1 << v)
        mu_ft = {}
        for q, prob in mu0.items():
            q2 = q | (1 << v) if ((q >> u) & 1) else q
            mu_ft[q2] = mu_ft.get(q2, Fraction(0)) + prob
        verify_jss_dist(n, out_ft, mu_ft)
        ft_cnt += 1

        # Case 2a: True (Digon) Twin v of u with d^-_{D-v}(u) >= 1
        out_tt = list(out0) + [out0[u] | (1 << u)]
        out_tt[u] |= (1 << v)
        for x in range(n0):
            if x != u and ((out0[x] >> u) & 1):
                out_tt[x] |= (1 << v)
        verify_jss_dist(n, out_tt, mu0)
        tt_pos_cnt += 1

        # Case 3 (Generalized In-Dominated): u->v, N^-(u)\{v} <= N^-(v), arbitrary N^+(v)
        out_gd = list(out0) + [0]
        out_gd[u] |= (1 << v)
        if rng.random() < 0.5:
            out_gd[v] |= (1 << u)  # allow digon u<->v
        for x in range(n0):
            if x != u:
                if ((out0[x] >> u) & 1) or rng.random() < 0.3:
                    out_gd[x] |= (1 << v)
                if rng.random() < 0.5:
                    out_gd[v] |= (1 << x)  # arbitrary out-neighbors of v NOT in N^+(u)!
        verify_jss_dist(n, out_gd, mu0)
        gen_indom_cnt += 1

    # Case 2b: True Twin with d^-_{D-v}(u) = 0 (source-SCC digon {u, v}) via B-relaxed lift on D - N^+[u]
    for trial in range(25):
        # Build H_rest on 3..4 vertices (possibly with sources!) and attach digon {0, 1} pointing to S(H_rest) and random others
        m = rng.randint(2, 4)
        out = [0] * (m + 2)
        out[0] = (1 << 1)
        out[1] = (1 << 0)
        for i in range(m):
            for j in range(m):
                if i != j and rng.random() < 0.35:
                    out[i + 2] |= (1 << (j + 2))
        ins = in_masks(m + 2, out)
        for i in range(2, m + 2):
            if ins[i] == 0 or rng.random() < 0.4:
                out[0] |= (1 << i)
                out[1] |= (1 << i)
        assert is_source_free(m + 2, out)
        nplus_0 = (1 << 0) | out[0]
        keep = [x for x in range(m + 2) if not ((nplus_0 >> x) & 1)]
        k, sub_out = induced_subdigraph(m + 2, out, keep)
        sub_ins = in_masks(k, sub_out)
        B_sub = 0
        for i in range(k):
            if sub_ins[i] == 0:
                B_sub |= (1 << i)
        nu = build_b_relaxed_dist(k, sub_out, B_sub)
        dist = {}
        for q_sub, prob in nu.items():
            q_orig = 0
            for i, x in enumerate(keep):
                if (q_sub >> i) & 1:
                    q_orig |= (1 << x)
            dist[q_orig | (1 << 0)] = dist.get(q_orig | (1 << 0), Fraction(0)) + prob * Fraction(1, 2)
            dist[q_orig | (1 << 1)] = dist.get(q_orig | (1 << 1), Fraction(0)) + prob * Fraction(1, 2)
        verify_jss_dist(m + 2, out, dist)
        tt_zero_cnt += 1
    print(
        f"  [PASS] Thm 2.3 + Generalized In-Domination: FT={ft_cnt}, TT(d->=1)={tt_pos_cnt}, "
        f"TT(d-=0 via B-lift)={tt_zero_cnt}, Gen-In-Dom={gen_indom_cnt}"
    )

    # 1.4 Theorem 2.4: alpha <= 2 Weighted IS Domination (exact Fraction constructive check)
    a2_checked = 0
    while a2_checked < 200:
        n = rng.randint(3, 8)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.42:
                    out[i] |= (1 << j)
                elif r < 0.84:
                    out[j] |= (1 << i)
                else:
                    out[i] |= (1 << j)
                    out[j] |= (1 << i)
        # Delete random pairs while preserving alpha <= 2
        for _ in range(rng.randint(1, n)):
            u, v = rng.sample(range(n), 2)
            ou, ov = out[u], out[v]
            out[u] &= ~(1 << v)
            out[v] &= ~(1 << u)
            # check alpha <= 2
            ok = True
            for a in range(n):
                for b in range(a + 1, n):
                    if ((out[a] >> b) & 1) or ((out[b] >> a) & 1):
                        continue
                    for c in range(b + 1, n):
                        if not (((out[a] >> c) & 1) or ((out[c] >> a) & 1) or ((out[b] >> c) & 1) or ((out[c] >> b) & 1)):
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    break
            if not ok:
                out[u], out[v] = ou, ov
        w = [Fraction(rng.randint(0, 7), rng.randint(1, 3)) for _ in range(n)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        # Constructive witness from our proof of Thm 2.4
        found = False
        half_w = sum(w) * Fraction(1, 2)
        for x in range(n):
            np_x = closed_out_nbr(n, out, 1 << x)
            if sum(w[v] for v in range(n) if (np_x >> v) & 1) > half_w:
                found = True
                break
            non_nbr = [y for y in range(n) if y != x and not ((out[x] >> y) & 1) and not ((out[y] >> x) & 1)]
            for y in non_nbr:
                np_xy = closed_out_nbr(n, out, (1 << x) | (1 << y))
                if sum(w[v] for v in range(n) if (np_xy >> v) & 1) > half_w:
                    found = True
                    break
            if found:
                break
        assert found, "Thm 2.4 failed!"
        a2_checked += 1
    print(f"  [PASS] Thm 2.4: alpha<=2 Weighted IS Domination strict > w(P)/2 on {a2_checked} digraphs")

    # 1.5 Exhaustive 4,232 n=6 oriented SC certificates (exact integer verification)
    cert_path = os.path.join(HERE, "n6_ori_sc_certs.txt")
    assert os.path.exists(cert_path), f"Missing {cert_path}"
    seen_codes = set()
    all6 = (1 << 6) - 1
    with open(cert_path) as f:
        for line in f:
            parts = line.strip().split()
            if not parts:
                continue
            code, q1, q2 = int(parts[0]), int(parts[1]), int(parts[2])
            assert code not in seen_codes, f"Duplicate code {code}"
            seen_codes.add(code)
            out = [(code >> (u * 6)) & all6 for u in range(6)]
            # No self-loops, no digons
            for u in range(6):
                assert not ((out[u] >> u) & 1)
                for v in range(u + 1, 6):
                    assert not (((out[u] >> v) & 1) and ((out[v] >> u) & 1))
            assert is_strongly_connected(6, out)
            assert q1 != 0 and q2 != 0 and (q1 & q2) == 0
            assert is_independent(6, out, q1) and is_independent(6, out, q2)
            assert two_reach(6, out, q1) == all6 and two_reach(6, out, q2) == all6
            assert (closed_out_nbr(6, out, q1) | closed_out_nbr(6, out, q2)) == all6
    assert len(seen_codes) == 4232, f"Expected 4232, got {len(seen_codes)}"
    print("  [PASS] Exhaustive n=6 oriented SC: ALL 4,232/4,232 Strong P(D) certificates verified in exact integer arithmetic")


# ---------- Suite 2: Universal Induction & New Structural Theorems ----------

def suite2_universal_induction():
    print("=== Suite 2: Universal Induction & New Structural Theorems ===")
    rng = random.Random(18202)

    # 2.1 Adjacent CL-Lift Coupling: arc r->u (one-way OR digon) with r, u in U_peel(D)
    adj_oneway = 0
    adj_digon = 0
    while adj_oneway < 40 or adj_digon < 40:
        n = rng.randint(4, 6)
        out = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    out[u] |= (1 << v)
        if not is_strongly_connected(n, out):
            continue
        ins = in_masks(n, out)
        # Find all u in U_peel with |R(u)| <= 1 and H_u source-free
        peel = {}
        for u in range(n):
            R_u = ins[u] & ~out[u]
            if bin(R_u).count("1") > 1:
                continue
            nplus_u = (1 << u) | out[u]
            keep = [x for x in range(n) if not ((nplus_u >> x) & 1)]
            k, sub_out = induced_subdigraph(n, out, keep)
            if not is_source_free(k, sub_out):
                continue
            nu = find_strong_p_dist(k, sub_out)
            lifted = {}
            q_u = Fraction(0)
            for q_sub, prob in nu.items():
                q_orig = 0
                for i, x in enumerate(keep):
                    if (q_sub >> i) & 1:
                        q_orig |= (1 << x)
                if (q_orig & R_u) == 0:
                    qt = q_orig | (1 << u)
                    q_u += prob
                else:
                    qt = q_orig
                lifted[qt] = lifted.get(qt, Fraction(0)) + prob
            assert q_u >= Fraction(1, 2)
            peel[u] = (lifted, q_u)
        for r in peel:
            for u in peel:
                if r == u or not ((out[r] >> u) & 1):
                    continue
                is_dig = bool((out[u] >> r) & 1)
                if is_dig and adj_digon >= 40:
                    continue
                if (not is_dig) and adj_oneway >= 40:
                    continue
                mu_u, q_u = peel[u]
                mu_r, q_r = peel[r]
                alpha = Fraction(1, 2) / q_u
                assert Fraction(1, 2) <= alpha <= Fraction(1)
                mix = {}
                for q, p in mu_u.items():
                    mix[q] = mix.get(q, Fraction(0)) + alpha * p
                for q, p in mu_r.items():
                    mix[q] = mix.get(q, Fraction(0)) + (Fraction(1) - alpha) * p
                verify_jss_dist(n, out, mix)
                if is_dig:
                    adj_digon += 1
                else:
                    adj_oneway += 1
                break
            else:
                continue
            break
    print(f"  [PASS] Adjacent CL-Lift Coupling: {adj_oneway} one-way arcs + {adj_digon} digons verified in exact Fraction")

    # 2.2 Source-Allowing All-In-Digon Peeling (with H_u, H_v HAVING sources!)
    dig_with_sources = 0
    while dig_with_sources < 50:
        n = 6
        out = [0] * n
        # Force u=0, v=1 digon with N^-(0) <= N^+(0) and N^-(1) <= N^+(1)
        out[0] |= (1 << 1)
        out[1] |= (1 << 0)
        for x in range(2, n):
            if rng.random() < 0.45:
                out[0] |= (1 << x)
                if rng.random() < 0.5:
                    out[x] |= (1 << 0)
            if rng.random() < 0.45:
                out[1] |= (1 << x)
                if rng.random() < 0.5:
                    out[x] |= (1 << 1)
        for x in range(2, n):
            for y in range(2, n):
                if x != y and rng.random() < 0.25:
                    out[x] |= (1 << y)
        if not is_source_free(n, out):
            continue
        ins = in_masks(n, out)
        assert (ins[0] & ~out[0]) == 0 and (ins[1] & ~out[1]) == 0
        # Check at least one of H_0, H_1 has a source!
        keep0 = [x for x in range(n) if not (((1 << 0) | out[0]) >> x & 1)]
        k0, sub0 = induced_subdigraph(n, out, keep0)
        keep1 = [x for x in range(n) if not (((1 << 1) | out[1]) >> x & 1)]
        k1, sub1 = induced_subdigraph(n, out, keep1)
        if is_source_free(k0, sub0) and is_source_free(k1, sub1):
            continue
        ins0 = in_masks(k0, sub0)
        B0 = sum((1 << i) for i in range(k0) if ins0[i] == 0)
        nu0 = build_b_relaxed_dist(k0, sub0, B0)
        ins1 = in_masks(k1, sub1)
        B1 = sum((1 << i) for i in range(k1) if ins1[i] == 0)
        nu1 = build_b_relaxed_dist(k1, sub1, B1)
        mix = {}
        for q_sub, p in nu0.items():
            q_orig = (1 << 0) | sum((1 << keep0[i]) for i in range(k0) if (q_sub >> i) & 1)
            mix[q_orig] = mix.get(q_orig, Fraction(0)) + p * Fraction(1, 2)
        for q_sub, p in nu1.items():
            q_orig = (1 << 1) | sum((1 << keep1[i]) for i in range(k1) if (q_sub >> i) & 1)
            mix[q_orig] = mix.get(q_orig, Fraction(0)) + p * Fraction(1, 2)
        verify_jss_dist(n, out, mix)
        dig_with_sources += 1
    print(f"  [PASS] Source-Allowing All-In-Digon Peeling (50/50 B-lift with S(H)!=empty): {dig_with_sources} instances verified")

    # 2.3 Concrete B-Relaxed Obstruction witness (n=5 SC cycle C5: 0->1->2->3->4->0)
    # u = 0: N^+[0] = {0, 1}, H = D - {0,1} = {2->3->4}, S(H) = {2}, R = {4}.
    # In H, Q2 = {4} is NOT valid because 3 isn't 2-reached, wait: Q2 = {3}? No, 2 in S(H) is in B!
    # Check B-relaxed QKs of H = {2->3->4} with B = {2}:
    #   Q2 = {2, 4} (indep, 2-reaches 3,4; 4 in R!) -> 2 is in Q2 so covered.
    #   Q2 = {3} (indep, 2-reaches 3,4; Q2 cap R = empty).
    # Now take C4 with chord? Better: n=5 with 0->1->2->4->0 and 1->3->4, 2->3:
    # u = 0, N^+[0] = {0, 1}, H = {2, 3, 4} with 2->4, 3->4, 4->3 (digon 3<->4), 4->0.
    # Then S(H) = {2}, R = {4}.
    # In H, Q2 = {4} IS a B-relaxed QK (indep, 2-reaches {3, 4} = V(H)\{2}!).
    # Here Q2 cap R = {4} != empty, and s=2 is NOT in Q2, NOT 2-reached by {4} (since N^+(4)={0,3}, no arc to 2!),
    # AND s=2 -> 4 in Q2, so {2, 4} is NOT independent!
    out_obs = [
        (1 << 1),             # 0 -> 1
        (1 << 2) | (1 << 3),  # 1 -> 2, 3
        (1 << 4),             # 2 -> 4 (arc s -> r blocking {s} U Q2!)
        (1 << 4),             # 3 -> 4
        (1 << 0) | (1 << 3),  # 4 -> 0, 3
    ]
    assert is_strongly_connected(5, out_obs)
    # Q2 = {4} is a valid B-relaxed QK of H = {2,3,4} with B = {2}
    q2_mask = (1 << 4)
    assert is_independent(5, out_obs, q2_mask)
    # Check 2-reach of Q2 in D: 4 -> {0, 3} -> {1, 4}, misses 2!
    assert two_reach(5, out_obs, q2_mask) == ((1 << 5) - 1) & ~(1 << 2)
    # And Q2 U {2} = {2, 4} is NOT independent (2 -> 4)!
    assert not is_independent(5, out_obs, q2_mask | (1 << 2))

    # Extended CL-Lift witness: add arc 4 -> 1 so r=4 2-reaches s=2 via 4->1->2!
    out_ext = list(out_obs)
    out_ext[4] |= (1 << 1)
    assert two_reach(5, out_ext, q2_mask) == (1 << 5) - 1
    # Verify full B-relaxed nu on H={2,3,4} lifts cleanly to a QK distribution on D!
    keep_h = [2, 3, 4]
    kh, sub_h = induced_subdigraph(5, out_ext, keep_h)
    nu_h = build_b_relaxed_dist(kh, sub_h, 1 << 0)  # vertex 2 is index 0
    for q_sub, prob in nu_h.items():
        q_orig = sum((1 << keep_h[i]) for i in range(kh) if (q_sub >> i) & 1)
        qt = q_orig | (1 << 0) if not ((q_orig >> 4) & 1) else q_orig
        assert is_independent(5, out_ext, qt) and two_reach(5, out_ext, qt) == (1 << 5) - 1
    print("  [PASS] Exact B-Relaxed Obstruction (5v SC) & Extended CL-Lift witness verified")


# ---------- Suite 3: New Sealed Universal Classes ----------

def suite3_sealed_classes():
    print("=== Suite 3: New Sealed Universal Classes ===")
    rng = random.Random(18203)

    # 3.1 Diameter <= 2 / All-King alpha <= 2 Digraphs (exact (P,M,w) dual check incl. w(P)=0)
    diam2_checked = 0
    while diam2_checked < 100:
        n = rng.randint(4, 8)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.35:
                    out[i] |= (1 << j)
                elif r < 0.70:
                    out[j] |= (1 << i)
                else:
                    out[i] |= (1 << j)
                    out[j] |= (1 << i)
        # Delete a few pairs while keeping alpha <= 2 and diam <= 2
        for _ in range(rng.randint(1, n)):
            u, v = rng.sample(range(n), 2)
            ou, ov = out[u], out[v]
            out[u] &= ~(1 << v)
            out[v] &= ~(1 << u)
            all_m = (1 << n) - 1
            if not all(two_reach(n, out, 1 << x) == all_m for x in range(n)):
                out[u], out[v] = ou, ov
                continue
            # check alpha <= 2
            ok = True
            for a in range(n):
                for b in range(a + 1, n):
                    if ((out[a] >> b) & 1) or ((out[b] >> a) & 1):
                        continue
                    for c in range(b + 1, n):
                        if not (((out[a] >> c) & 1) or ((out[c] >> a) & 1) or ((out[b] >> c) & 1) or ((out[c] >> b) & 1)):
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    break
            if not ok:
                out[u], out[v] = ou, ov
        all_m = (1 << n) - 1
        if not all(two_reach(n, out, 1 << x) == all_m for x in range(n)):
            continue
        # Test 5 random (P, M, w) instances including w(P)=0
        for case in range(5):
            if case == 0:
                P = []
                M = list(range(n))
            else:
                P = [v for v in range(n) if rng.random() < 0.5]
                M = [v for v in range(n) if v not in P]
            w = [Fraction(rng.randint(0, 6), rng.randint(1, 3)) for _ in range(n)]
            if sum(w) == 0:
                w[0] = Fraction(1)
            half_v = sum(w) * Fraction(1, 2)
            if sum(w[v] for v in P) == 0:
                # Pick min-weight vertex u as singleton QK
                u = min(range(n), key=lambda x: w[x])
                q = 1 << u
                assert two_reach(n, out, q) == all_m
                val = sum(w[v] for v in M if v != u)
                assert val >= half_v
            else:
                # Find I <= P (|I|<=2) with w(N^+[I] cap P) > w(P)/2; automatically a QK!
                half_p = sum(w[v] for v in P) * Fraction(1, 2)
                ok = False
                for x in P:
                    q = 1 << x
                    np_q = closed_out_nbr(n, out, q)
                    if sum(w[v] for v in P if (np_q >> v) & 1) > half_p:
                        assert two_reach(n, out, q) == all_m
                        assert sum(w[v] for v in P if (np_q >> v) & 1) + sum(w[v] for v in M) >= half_v
                        ok = True
                        break
                    for y in P:
                        if y > x and not ((out[x] >> y) & 1) and not ((out[y] >> x) & 1):
                            q = (1 << x) | (1 << y)
                            np_q = closed_out_nbr(n, out, q)
                            if sum(w[v] for v in P if (np_q >> v) & 1) > half_p:
                                assert is_independent(n, out, q) and two_reach(n, out, q) == all_m
                                assert sum(w[v] for v in P if (np_q >> v) & 1) + sum(w[v] for v in M) >= half_v
                                ok = True
                                break
                    if ok:
                        break
                assert ok
        diam2_checked += 1
    print(f"  [PASS] Diameter<=2 / All-King alpha<=2 JointStrongSim: {diam2_checked} digraphs x 5 (P,M,w) instances verified")

    # 3.2 Run the compiled exhaustive n=6 ALL-SC (arbitrary digons) certifier and verify exit 0 & 0 failures
    cpp_path = os.path.join(HERE, "exh_n6_all_sc.cpp")
    bin_path = "/tmp/verify_exh_n6_all_sc"
    subprocess.run(["g++", "-O3", "-std=c++17", cpp_path, "-o", bin_path], check=True)
    res = subprocess.run([bin_path], capture_output=True, text=True, check=True)
    kv = {}
    for line in res.stdout.strip().splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            kv[k.strip()] = v.strip()
    assert kv.get("tuples") == "45"
    assert kv.get("total_candidates") == "47185920"
    assert kv.get("total_sc_checked") == "10510414"
    assert kv.get("total_non_sp") == "0"
    print(
        f"  [PASS] Exhaustive n=6 ALL-SC (arbitrary digons): {kv['total_sc_checked']} SC digraphs across all "
        f"{kv['tuples']} min-outdeg orbits -> {kv['total_non_sp']} non-Strong-P ({kv['elapsed_sec']}s)"
    )


def main():
    suite1_audit_l180()
    suite2_universal_induction()
    suite3_sealed_classes()
    print("\nALL 3 VERIFICATION SUITES PASSED (EXACT INTEGER / FRACTION ARITHMETIC).")


if __name__ == "__main__":
    main()
