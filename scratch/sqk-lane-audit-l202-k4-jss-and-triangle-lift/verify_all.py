#!/usr/bin/env python3
"""
SQK Lane 204 Exact Verification Suite (pure integer / fractions.Fraction).

Covers:
  Suite 1: Independent Audit of Lane 202 (Repaired Digon-Kernel & Digon+1-Triangle JSS Lifts,
           all edge cases + 160 constructive exact-Fraction lifts).
  Suite 2: Independent Audit of Lane 202 (Overlap Graph Star Dichotomy lemmas, D14, D18_ori_SC,
           D10_disj_ori, D17_disj_ori, exact JSS certificates, & Subcase B2 300/300).
  Suite 3: Target 2 — Source-Peeling Relaxed-JSS Lemma & Quarter-Kernel + 3-Leaf JSS Theorem
           verified constructively in exact Fraction on D14, D18_ori_SC, D17_disj_ori, D14_adv,
           and 120 adversarial |K|=4 digraphs (incl. non-source-free P_1 with sources/sinks/digons).
  Suite 4: Target 3 — Generalized Triangle + Half-Blocker JSS Lift (|B_k| >= 2, 150/150 lifts),
           Source-Absorbed Serial-Star JSS Lift (non-SF D-k, 100/100 lifts), & hit-rate
           benchmark on oriented SC Delta^-<=3 and Delta^+<=3 digraphs.
"""

import random
from fractions import Fraction


# ============================================================================
# Core exact digraph / QK / Strong P / JSS utilities
# ============================================================================

def compute_in_adj(n, out_adj):
    in_adj = [0] * n
    for u in range(n):
        m = out_adj[u]
        while m:
            b = m & -m
            v = b.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= b
    return in_adj


def closed_out_nbr(out_adj, mask):
    c1 = mask
    m = mask
    while m:
        b = m & -m
        u = b.bit_length() - 1
        c1 |= out_adj[u]
        m ^= b
    return c1


def is_qk(n, out_adj, q_mask):
    full = (1 << n) - 1
    m = q_mask
    while m:
        b = m & -m
        u = b.bit_length() - 1
        if out_adj[u] & q_mask:
            return False
        m ^= b
    c1 = closed_out_nbr(out_adj, q_mask)
    c2 = closed_out_nbr(out_adj, c1)
    return c2 == full


def all_qks(n, out_adj):
    in_adj = compute_in_adj(n, out_adj)
    full = (1 << n) - 1
    qks = []

    def bt(idx, cur, forbid):
        if idx == n:
            c1 = closed_out_nbr(out_adj, cur)
            c2 = closed_out_nbr(out_adj, c1)
            if c2 == full:
                qks.append((cur, c1))
            return
        bt(idx + 1, cur, forbid)
        if not ((forbid >> idx) & 1):
            bt(idx + 1, cur | (1 << idx), forbid | out_adj[idx] | in_adj[idx])

    bt(0, 0, 0)
    return qks


def count_sp_and_ks(n, out_adj, Kmask):
    full = (1 << n) - 1
    qks = all_qks(n, out_adj)
    sp = 0
    ks = 0
    for i in range(len(qks)):
        q1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            q2, c2 = qks[j]
            if (q1 & q2) == 0 and (c1 | c2) == full:
                sp += 1
                if ((q1 | q2) & Kmask) == Kmask:
                    ks += 1
    return qks, sp, ks


def is_oriented(n, out_adj):
    for u in range(n):
        for v in range(u + 1, n):
            if ((out_adj[u] >> v) & 1) and ((out_adj[v] >> u) & 1):
                return False
    return True


def is_sc(n, out_adj):
    full = (1 << n) - 1
    for s in range(n):
        seen = 1 << s
        stack = [s]
        while stack:
            u = stack.pop()
            m = out_adj[u] & ~seen
            while m:
                b = m & -m
                v = b.bit_length() - 1
                seen |= b
                stack.append(v)
                m ^= b
        if seen != full:
            return False
    return True


def is_source_free(n, out_adj):
    in_mask = 0
    for u in range(n):
        in_mask |= out_adj[u]
    return in_mask == (1 << n) - 1


def is_irredundant_kernel(n, out_adj, Kmask):
    full = (1 << n) - 1
    for u in range(n):
        if (Kmask >> u) & 1:
            if out_adj[u] & Kmask:
                return False
    if closed_out_nbr(out_adj, Kmask) != full:
        return False
    for u in range(n):
        if (Kmask >> u) & 1:
            if closed_out_nbr(out_adj, Kmask ^ (1 << u)) == full:
                return False
    return True


def verify_jss(n, out_adj, dist, require_qk=True):
    """Exact Fraction verification of JSS (or Relaxed-JSS when require_qk=False)."""
    assert sum((w for _, w in dist), Fraction(0)) == Fraction(1), "Weights do not sum to 1"
    in_prob = [Fraction(0)] * n
    cov_prob = [Fraction(0)] * n
    for q, w in dist:
        assert isinstance(w, Fraction) and w >= 0
        if w == 0:
            continue
        if require_qk:
            assert is_qk(n, out_adj, q), f"Support element {bin(q)} is not a QK"
        else:
            m = q
            while m:
                b = m & -m
                u = b.bit_length() - 1
                assert (out_adj[u] & q) == 0, f"Support element {bin(q)} is not an IS"
                m ^= b
        c1 = closed_out_nbr(out_adj, q)
        for v in range(n):
            if (q >> v) & 1:
                in_prob[v] += w
            if (c1 >> v) & 1:
                cov_prob[v] += w
    max_in = max(in_prob) if n > 0 else Fraction(0)
    min_cov = min(cov_prob) if n > 0 else Fraction(1)
    assert max_in <= Fraction(1, 2), f"JSS inclusion failed: max_in={max_in}"
    assert min_cov >= Fraction(1, 2), f"JSS coverage failed: min_cov={min_cov}"
    return max_in, min_cov


def find_jss_base(n, out_adj):
    """Find an exact Fraction JSS distribution on small source-free digraphs (Strong P or uniform cycle)."""
    if n == 0:
        return [(0, Fraction(1))]
    qks = all_qks(n, out_adj)
    full = (1 << n) - 1
    # Try Strong P first
    for i in range(len(qks)):
        q1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            q2, c2 = qks[j]
            if (q1 & q2) == 0 and (c1 | c2) == full:
                return [(q1, Fraction(1, 2)), (q2, Fraction(1, 2))]
    # Try uniform over all QKs (works for P7, C3, etc.)
    w = Fraction(1, len(qks))
    dist = [(q, w) for q, _ in qks]
    verify_jss(n, out_adj, dist)
    return dist


def lift_jss_generalized(n, out_adj, K_list, base_dist):
    """
    Constructive exact-Fraction lift for Digon-Kernel, Digon+1-Triangle,
    and Generalized Triangle+Half-Blocker Independent-Set JSS Lifts.
    Assumes V(D-K) = {0..n_base-1} and K_list = [n_base..n-1].
    """
    in_adj = compute_in_adj(n, out_adj)
    base_mask = ((1 << n) - 1) ^ sum(1 << k for k in K_list)

    # Compute (p_k, beta_k, r_k, q_k, theta_k) for each k in K_list
    thetas = {}
    stats = {"p_gt_half": 0, "q_eq_0": 0, "sinks": 0}
    for k in K_list:
        Ak = in_adj[k] & base_mask
        Bk = (out_adj[k] & ~Ak) & base_mask
        assert Ak != 0, "k has no in-neighbor in D-K"
        if (out_adj[k] & base_mask) == 0:
            stats["sinks"] += 1
        pk = Fraction(0)
        betak = Fraction(0)
        rk = Fraction(0)
        qk = Fraction(0)
        for q_base, w in base_dist:
            c1 = closed_out_nbr(out_adj, q_base) & base_mask
            if Ak & q_base:
                pk += w
            elif Bk & q_base:
                betak += w
            elif (Ak & c1) == 0:
                rk += w
            else:
                qk += w
        assert pk + betak + rk + qk == Fraction(1)
        assert rk <= Fraction(1, 2), f"r_k={rk} > 1/2"
        assert betak <= Fraction(1, 2), f"beta_k={betak} > 1/2"
        assert pk + rk + qk >= Fraction(1, 2), f"1-beta_k={pk+rk+qk} < 1/2"
        if pk > Fraction(1, 2):
            stats["p_gt_half"] += 1
        if qk == 0:
            stats["q_eq_0"] += 1
            theta = Fraction(0)
        else:
            theta = min(Fraction(1), (Fraction(1, 2) - rk) / qk)
        assert Fraction(0) <= theta <= Fraction(1)
        thetas[k] = theta

    # Coupled-threshold lift: for each q_base, sort optional vertices by theta_k
    # so support grows by at most |K|+1 per base QK!
    lifted = {}
    for q_base, w in base_dist:
        c1 = closed_out_nbr(out_adj, q_base) & base_mask
        forced_mask = 0
        opt_list = []
        for k in K_list:
            Ak = in_adj[k] & base_mask
            Bk = (out_adj[k] & ~Ak) & base_mask
            if Ak & q_base:
                continue
            elif Bk & q_base:
                continue
            elif (Ak & c1) == 0:
                forced_mask |= (1 << k)
            else:
                opt_list.append((thetas[k], k))
        # Couple using a single U in [0, 1): include k iff U < theta_k
        cuts = sorted({Fraction(0), Fraction(1)} | {th for th, _ in opt_list})
        for i in range(len(cuts) - 1):
            lo, hi = cuts[i], cuts[i + 1]
            dw = w * (hi - lo)
            if dw == 0:
                continue
            add_mask = forced_mask
            for th, k in opt_list:
                if th >= hi:
                    add_mask |= (1 << k)
            q_full = q_base | add_mask
            lifted[q_full] = lifted.get(q_full, Fraction(0)) + dw
    return list(lifted.items()), stats


# ============================================================================
# Suite 1: Audit of Lane 202 — Digon-Kernel & Digon + 1-Triangle JSS Lifts
# ============================================================================

def suite_1_audit_lifts():
    print("=== Suite 1: Audit of Lane 202 Repaired Digon-Kernel & Digon+1-Triangle JSS Lifts ===")
    rng = random.Random(20401)

    # 1a. Explicit edge cases: C3 + k with |N^-(k)|=2 (p_k=2/3>1/2) & |N^-(k)|=3 (q_k=0)
    c3_base = [1 << 1, 1 << 2, 1 << 0]
    c3_dist = [(1 << 0, Fraction(1, 3)), (1 << 1, Fraction(1, 3)), (1 << 2, Fraction(1, 3))]
    # k=3 with A_3={0,1}, B_3={} -> p_3=2/3, r_3=0, q_3=1/3 -> theta_3 = min(1, (1/2)/ (1/3)) = 1
    g_p_gt = [c3_base[0] | (1 << 3), c3_base[1] | (1 << 3), c3_base[2], (1 << 0) | (1 << 1)]
    lifted, st = lift_jss_generalized(4, g_p_gt, [3], c3_dist)
    verify_jss(4, g_p_gt, lifted)
    assert st["p_gt_half"] == 1
    # k=3 sink with A_3={0,1,2}, B_3={} -> p_3=1, r_3=0, q_3=0 -> theta_3 = 0
    g_q0 = [c3_base[0] | (1 << 3), c3_base[1] | (1 << 3), c3_base[2] | (1 << 3), 0]
    lifted, st = lift_jss_generalized(4, g_q0, [3], c3_dist)
    verify_jss(4, g_q0, lifted)
    assert st["q_eq_0"] == 1 and st["sinks"] == 1
    # k=3 oriented d^+(3)=1 triangle with b_3=2 -> a_3=0 -> 3 (digon between b_3 and a_3 too)
    g_tri_dig = [c3_base[0] | (1 << 3) | (1 << 2), c3_base[1], c3_base[2], 1 << 2]
    lifted, _ = lift_jss_generalized(4, g_tri_dig, [3], c3_dist)
    verify_jss(4, g_tri_dig, lifted)

    # 1b. 160 random + adversarial constructive exact-Fraction lifts:
    #     - 80 purely oriented d^+(k)=1 triangle lifts (incl. shared b_k/a_k, non-SC bases)
    #     - 80 mixed digon + 1-triangle + sink lifts (incl. p_k>1/2, q_k=0, digon b_k<->a_k)
    total_sinks = total_pgt = total_q0 = total_non_sc = total_shared_b = 0
    for trial in range(160):
        pure_ori_tri = (trial < 80)
        # Build a source-free base D' of size 4..6 (half non-SC: disjoint C3 + K2 or C3 + C3)
        if trial % 2 == 0:
            # Non-SC base: C3 (0->1->2->0) + C3 (3->4->5->3) with optional 1-way bridge
            nb = 6
            base_out = [1 << 1, 1 << 2, 1 << 0, 1 << 4, 1 << 5, 1 << 3]
            if rng.random() < 0.5:
                base_out[0] |= (1 << 3)
            total_non_sc += 1
        else:
            nb = rng.choice([4, 5, 6])
            base_out = [0] * nb
            for i in range(nb):
                base_out[i] |= (1 << ((i + 1) % nb))
            for u in range(nb):
                for v in range(nb):
                    if u != v and rng.random() < 0.3:
                        if pure_ori_tri and ((base_out[v] >> u) & 1):
                            continue
                        base_out[u] |= (1 << v)
        base_dist = find_jss_base(nb, base_out)
        in_b = compute_in_adj(nb, base_out)

        nk = rng.choice([1, 2, 3])
        n = nb + nk
        out = list(base_out) + [0] * nk
        chosen_bs = []
        for idx_k in range(nk):
            k = nb + idx_k
            # Choose A_k nonempty in 0..nb-1
            if pure_ori_tri:
                # Pick b_k with out-degree >= 1 in base, put at least one out-nbr of b_k in A_k
                b_k = rng.randrange(nb)
                out_nbrs = [u for u in range(nb) if (base_out[b_k] >> u) & 1]
                a_k = rng.choice(out_nbrs)
                Ak_set = {a_k}
                for u in range(nb):
                    if u != b_k and rng.random() < 0.3:
                        Ak_set.add(u)
                for a in Ak_set:
                    out[a] |= (1 << k)
                out[k] |= (1 << b_k)  # purely oriented d^+(k)=1 triangle!
                chosen_bs.append(b_k)
            else:
                Ak_size = rng.randint(1, nb)
                Ak_set = set(rng.sample(range(nb), Ak_size))
                for a in Ak_set:
                    out[a] |= (1 << k)
                mode = rng.choice(["sink", "digon", "tri"])
                if mode == "digon":
                    for a in Ak_set:
                        if rng.random() < 0.6:
                            out[k] |= (1 << a)
                elif mode == "tri":
                    # Add optional digons + at most 1 one-way b_k in N^-_{D'}(A_k) \ A_k
                    for a in Ak_set:
                        if rng.random() < 0.4:
                            out[k] |= (1 << a)
                    cands = [b for b in range(nb) if b not in Ak_set and (base_out[b] & sum(1 << a for a in Ak_set))]
                    if cands:
                        b_k = rng.choice(cands)
                        out[k] |= (1 << b_k)
                        chosen_bs.append(b_k)
        if len(chosen_bs) > len(set(chosen_bs)):
            total_shared_b += 1
        lifted, st = lift_jss_generalized(n, out, list(range(nb, n)), base_dist)
        verify_jss(n, out, lifted)
        total_sinks += st["sinks"]
        total_pgt += st["p_gt_half"]
        total_q0 += st["q_eq_0"]
    print(f"  PASS: Edge cases (p_k>1/2, q_k=0, digon b_k<->a_k) & 160/160 exact Fraction lifts verified")
    print(f"        (80 purely ori d^+=1 tri, 80 mixed; sinks={total_sinks}, p_k>1/2={total_pgt}, q_k=0={total_q0}, non-SC={total_non_sc}, shared_b={total_shared_b}).")


# ============================================================================
# Suite 2: Audit of Lane 202 — Star Dichotomy, |K|=4 Strong P Refutations, & Subcase B2
# ============================================================================

def build_D14():
    n = 14
    out = [0] * n
    out[0] |= (1 << 4)
    out[1] |= (1 << 5)
    out[2] |= (1 << 6)
    for v in range(7, 14):
        out[3] |= (1 << v)
        out[v] |= (1 << 3)
    out[4] |= (1 << 0) | (1 << 3) | (1 << 5)
    out[5] |= (1 << 1) | (1 << 3) | (1 << 6)
    out[6] |= (1 << 2) | (1 << 3) | (1 << 4)
    for i in range(7):
        for d in (1, 2, 4):
            out[7 + i] |= (1 << (7 + (i + d) % 7))
    return out


def build_D18_ori_SC():
    w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
    keep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11]
    idx = {v: i for i, v in enumerate(keep)}
    n = 18
    out = [0] * n
    for u in keep:
        for v in keep:
            if (w12[u] >> v) & 1:
                out[idx[u]] |= (1 << idx[v])
    for v in range(11, 18):
        out[0] |= (1 << v)
        out[v] |= (1 << idx[11])
    for i in range(7):
        for d in (1, 2, 4):
            out[11 + i] |= (1 << (11 + (i + d) % 7))
    return out


def build_D10_disj_ori():
    return [160, 704, 384, 16, 1, 130, 36, 72, 1, 1]


def build_D17_disj_ori():
    out = build_D10_disj_ori() + [0] * 7
    for v in range(10, 17):
        out[0] |= (1 << v)
    for i in range(7):
        for d in (1, 2, 4):
            out[10 + i] |= (1 << (10 + (i + d) % 7))
    return out


def suite_2_audit_k4_strongp():
    print("\n=== Suite 2: Audit of Overlap Star Dichotomy, |K|=4 Strong P Refutations, & Subcase B2 ===")
    rng = random.Random(20402)

    # 2a. Verify Universal 2-Vertex 1-Cover & Out-Claw 1-Cover QK Lemmas on 1000 random digraphs each
    for _ in range(1000):
        n = rng.choice([5, 6, 7, 8])
        out = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    out[u] |= (1 << v)
        qks = all_qks(n, out)
        assert any((c1 & 0b11) == 0b11 for _, c1 in qks), "2-Vertex 1-Cover Lemma failed!"
        out[0] |= (1 << 1) | (1 << 2)
        qks2 = all_qks(n, out)
        assert any((c1 & 0b111) == 0b111 for _, c1 in qks2), "Out-Claw 1-Cover Lemma failed!"
    print("  PASS: Universal 2-Vertex & Out-Claw 1-Cover QK Lemmas verified on 1000/1000 digraphs each.")

    # 2b. Verify D14
    d14 = build_D14()
    assert is_source_free(14, d14) and is_irredundant_kernel(14, d14, 0b1111)
    qks14, sp14, _ = count_sp_and_ks(14, d14, 0b1111)
    assert len(qks14) == 56 and sp14 == 0
    dist14 = [(b | (1 << v), Fraction(1, 21))
              for b in ((1 << 2) | (1 << 4), (1 << 0) | (1 << 5), (1 << 1) | (1 << 6))
              for v in range(7, 14)]
    mi14, mc14 = verify_jss(14, d14, dist14)
    assert mi14 == Fraction(1, 3) and mc14 == Fraction(4, 7)
    print(f"  PASS: D14 (n=14, gen, irred |K|=4): |QKs|={len(qks14)}, SP={sp14}, JSS=({mi14}, {mc14}).")

    # 2c. Verify D18_ori_SC
    d18 = build_D18_ori_SC()
    assert is_oriented(18, d18) and is_source_free(18, d18) and is_sc(18, d18) and is_irredundant_kernel(18, d18, 0b1111)
    qks18, sp18, _ = count_sp_and_ks(18, d18, 0b1111)
    assert len(qks18) == 79 and sp18 == 0
    dist18 = [(b | (1 << v), Fraction(1, 14))
              for b in ((1 << 3) | (1 << 6), (1 << 2) | (1 << 4) | (1 << 5))
              for v in range(11, 18)]
    mi18, mc18 = verify_jss(18, d18, dist18)
    assert mi18 == Fraction(1, 2) and mc18 == Fraction(1, 2)
    print(f"  PASS: D18_ori_SC (n=18, ori, SC, irred |K|=4): |QKs|={len(qks18)}, SP={sp18}, JSS=({mi18}, {mc18}).")

    # 2d. Verify D10_disj_ori & D17_disj_ori
    d10 = build_D10_disj_ori()
    assert is_oriented(10, d10) and is_source_free(10, d10) and is_sc(10, d10) and is_irredundant_kernel(10, d10, 0b1111)
    in10 = compute_in_adj(10, d10)
    assert (in10[0] & in10[1]) == 0 and ((in10[0] | in10[1]) & in10[2]) == 0 and ((in10[0] | in10[1] | in10[2]) & in10[3]) == 0
    qks10, sp10, ks10 = count_sp_and_ks(10, d10, 0b1111)
    assert ks10 == 0
    print(f"  PASS: D10_disj_ori (n=10, ori, SC, pairwise-disjoint A_i): |QKs|={len(qks10)}, KS={ks10}, SP={sp10}.")

    d17 = build_D17_disj_ori()
    assert is_oriented(17, d17) and is_source_free(17, d17) and is_irredundant_kernel(17, d17, 0b1111)
    in17 = compute_in_adj(17, d17)
    assert (in17[0] & in17[1]) == 0 and ((in17[0] | in17[1]) & in17[2]) == 0 and ((in17[0] | in17[1] | in17[2]) & in17[3]) == 0
    qks17, sp17, ks17 = count_sp_and_ks(17, d17, 0b1111)
    assert sp17 == 0 and ks17 == 0
    dist17 = [(b | (1 << v), Fraction(1, 14))
              for b in ((1 << 3) | (1 << 6) | (1 << 9), (1 << 2) | (1 << 4) | (1 << 5))
              for v in range(10, 17)]
    mi17, mc17 = verify_jss(17, d17, dist17)
    assert mi17 == Fraction(1, 2) and mc17 == Fraction(1, 2)
    print(f"  PASS: D17_disj_ori (n=17, ori, pairwise-disjoint A_i): |QKs|={len(qks17)}, SP={sp17}, JSS=({mi17}, {mc17}).")

    # 2e. Verify Subcase B2 (S4* pairwise-disjoint) 3+1 Pure Kernel-Splitting on 300/300 no-disj-QK digraphs
    tested = 0
    ks_31_ok = 0
    for _ in range(2000):
        if tested >= 300:
            break
        n = rng.choice([8, 9, 10])
        out = [0] * n
        out[4] |= (1 << 0) | (1 << 5) | (1 << 6)
        out[5] |= (1 << 1) | (1 << 6) | (1 << 7)
        out[6] |= (1 << 2) | (1 << 7) | (1 << 4)
        out[7] |= (1 << 3) | (1 << 4) | (1 << 5)
        for v in range(4, n):
            out[rng.randrange(4)] |= (1 << v)
            for k in range(4):
                if rng.random() < 0.25:
                    out[k] |= (1 << v)
        for u in range(4, n):
            for v in range(4, n):
                if u == v or (u < 8 and v < 8):
                    continue
                if rng.random() < 0.35:
                    out[u] |= (1 << v)
        if not is_source_free(n, out) or not is_irredundant_kernel(n, out, 0b1111):
            continue
        qks = all_qks(n, out)
        if any((q & 0b1111) == 0 for q, _ in qks):
            continue
        tested += 1
        full = (1 << n) - 1
        ok_31 = False
        for i in range(len(qks)):
            q1, c1 = qks[i]
            if (q1 & 0b1111).bit_count() not in (1, 3):
                continue
            for j in range(i + 1, len(qks)):
                q2, c2 = qks[j]
                if (q1 & q2) == 0 and ((q1 | q2) & 0b1111) == 0b1111 and (c1 | c2) == full:
                    ok_31 = True
                    break
            if ok_31:
                break
        assert ok_31
        ks_31_ok += 1
    assert tested == 300
    print(f"  PASS: Subcase B2 (S4* pairwise-disjoint) 3+1 Pure KS verified on {ks_31_ok}/{tested} digraphs.")


# ============================================================================
# Suite 3: Target 2 — Source-Peeling Relaxed-JSS & Quarter-Kernel + 3-Leaf JSS
# ============================================================================

def build_source_peeling_relaxed_jss(n, out_adj, verts):
    """
    Constructive exact-Fraction implementation of Lemma 2.0 (Source-Peeling Relaxed-JSS)
    on the induced subdigraph D[verts] (handles sources, sinks, digons, disconnected, empty).
    Returns list of (mask_in_original_V, Fraction weight).
    """
    if not verts:
        return [(0, Fraction(1))]
    rem = set(verts)
    S = 0
    while True:
        sources = []
        for v in sorted(rem):
            has_in = any((out_adj[u] >> v) & 1 for u in rem if u != v)
            if not has_in:
                sources.append(v)
        if not sources:
            break
        for s in sources:
            S |= (1 << s)
            rem.discard(s)
        for s in sources:
            for u in list(rem):
                if (out_adj[s] >> u) & 1:
                    rem.discard(u)
    sf_list = sorted(rem)
    if not sf_list:
        return [(S, Fraction(1, 2)), (0, Fraction(1, 2))]
    # Build induced subdigraph on sf_list (source-free!) and get JSS
    m = len(sf_list)
    idx = {v: i for i, v in enumerate(sf_list)}
    sub_out = [0] * m
    for u in sf_list:
        for v in sf_list:
            if (out_adj[u] >> v) & 1:
                sub_out[idx[u]] |= (1 << idx[v])
    sub_dist = find_jss_base(m, sub_out)
    res = {}
    for q_sub, w in sub_dist:
        q_orig = 0
        for i, v in enumerate(sf_list):
            if (q_sub >> i) & 1:
                q_orig |= (1 << v)
        if S == 0:
            res[q_orig] = res.get(q_orig, Fraction(0)) + w
        else:
            res[q_orig | S] = res.get(q_orig | S, Fraction(0)) + w * Fraction(1, 2)
            res[q_orig] = res.get(q_orig, Fraction(0)) + w * Fraction(1, 2)
    return list(res.items())


def build_quarter_kernel_3leaf_jss(n, out_adj, Kmask, hub, bases):
    """
    Constructive exact-Fraction implementation of Theorem 2.1:
      mu = 1/4 * delta_K + 1/4 * mu_2 + 1/4 * mu_3 + 1/4 * mu_4.
    """
    in_adj = compute_in_adj(n, out_adj)
    other_K = Kmask ^ (1 << hub)
    other_cov = closed_out_nbr(out_adj, other_K)
    P1 = [v for v in range(n) if ((out_adj[hub] >> v) & 1) and not ((other_cov >> v) & 1)]

    dist = {Kmask: Fraction(1, 4)}
    for b in bases:
        c_b = closed_out_nbr(out_adj, b)
        # Free vertices in P1: non-adjacent to b
        F = []
        for v in P1:
            if ((c_b >> v) & 1) or (out_adj[v] & b):
                continue
            F.append(v)
        nu = build_source_peeling_relaxed_jss(n, out_adj, F)
        for i_mask, w in nu:
            q = b | i_mask
            dist[q] = dist.get(q, Fraction(0)) + w * Fraction(1, 4)
    return list(dist.items())


def suite_3_target2_k4_jss():
    print("\n=== Suite 3: Target 2 — Quarter-Kernel + 3-Leaf JSS Closure for |K|=4 ===")
    rng = random.Random(20403)

    # 3a. Verify Theorem 2.1 directly on D14, D18_ori_SC, D17_disj_ori, and D14_adv!
    d14 = build_D14()
    dist14_q = build_quarter_kernel_3leaf_jss(14, d14, 0b1111, 3, [(1 << 2) | (1 << 4), (1 << 0) | (1 << 5), (1 << 1) | (1 << 6)])
    mi, mc = verify_jss(14, d14, dist14_q)
    print(f"  PASS: Theorem 2.1 on D14: max_in={mi}, min_cov={mc}.")

    d18 = build_D18_ori_SC()
    dist18_q = build_quarter_kernel_3leaf_jss(18, d18, 0b1111, 0, [(1 << 1) | (1 << 4) | (1 << 8), (1 << 2) | (1 << 4) | (1 << 5), (1 << 3) | (1 << 6)])
    mi, mc = verify_jss(18, d18, dist18_q)
    print(f"  PASS: Theorem 2.1 on D18_ori_SC: max_in={mi}, min_cov={mc}.")

    d17 = build_D17_disj_ori()
    dist17_q = build_quarter_kernel_3leaf_jss(17, d17, 0b1111, 0, [(1 << 1) | (1 << 4) | (1 << 8), (1 << 2) | (1 << 4) | (1 << 5), (1 << 3) | (1 << 6) | (1 << 9)])
    mi, mc = verify_jss(17, d17, dist17_q)
    print(f"  PASS: Theorem 2.1 on D17_disj_ori: max_in={mi}, min_cov={mc}.")

    # D14_adv: SC, SP=0, adversarial P7 <-> C3 arcs killing every 2-base x P7 distribution!
    d14_adv = build_D14()
    for v in (7, 8):
        d14_adv[v] |= (1 << 4) | (1 << 5)
        d14_adv[6] |= (1 << v)
    for v in (9, 10):
        d14_adv[v] |= (1 << 5) | (1 << 6)
        d14_adv[4] |= (1 << v)
    for v in (11, 12, 13):
        d14_adv[v] |= (1 << 6) | (1 << 4)
        d14_adv[5] |= (1 << v)
    _, sp_adv, _ = count_sp_and_ks(14, d14_adv, 0b1111)
    assert is_sc(14, d14_adv) and sp_adv == 0
    dist_adv_q = build_quarter_kernel_3leaf_jss(14, d14_adv, 0b1111, 3, [(1 << 2) | (1 << 4), (1 << 0) | (1 << 5), (1 << 1) | (1 << 6)])
    mi, mc = verify_jss(14, d14_adv, dist_adv_q)
    print(f"  PASS: Theorem 2.1 on D14_adv (SC, SP={sp_adv}, adversarial P7<->C3): max_in={mi}, min_cov={mc}.")

    # 3b. Constructive verification on 120 adversarial |K|=4 digraphs (60 Case A, 60 Case B)
    #     with arbitrary P_1 (sources, sinks, digons, disconnected, P7) & adversarial P_1 <-> bases arcs!
    non_sf_p1_cnt = 0
    for trial in range(120):
        if trial < 60:
            # Case A base: K={0,1,2,3}, hub=3, C3={4,5,6}
            nb = 7
            base_out = [1 << 4, 1 << 5, 1 << 6, 0, (1 << 0) | (1 << 3) | (1 << 5), (1 << 1) | (1 << 3) | (1 << 6), (1 << 2) | (1 << 3) | (1 << 4)]
            hub = 3
            bases = [(1 << 2) | (1 << 4), (1 << 0) | (1 << 5), (1 << 1) | (1 << 6)]
        else:
            # Case B pairwise-disjoint base: D10_disj_ori, hub=0
            nb = 10
            base_out = build_D10_disj_ori()
            hub = 0
            bases = [(1 << 1) | (1 << 4) | (1 << 8), (1 << 2) | (1 << 4) | (1 << 5), (1 << 3) | (1 << 6) | (1 << 9)]

        p1_size = rng.choice([3, 4, 5, 6])
        n = nb + p1_size
        out = list(base_out) + [0] * p1_size
        # Connect hub -> P_1 (and optionally P_1 -> hub for digons)
        for v in range(nb, n):
            out[hub] |= (1 << v)
            if trial < 60 and rng.random() < 0.5:
                out[v] |= (1 << hub)
        # Build arbitrary digraph on P_1 (deliberately include sources, sinks, digons, disconnected!)
        for u in range(nb, n):
            for v in range(nb, n):
                if u != v and rng.random() < 0.3:
                    out[u] |= (1 << v)
        # Check if D[P_1] has a source
        p1_has_source = any(not any((out[u] >> v) & 1 for u in range(nb, n) if u != v) for v in range(nb, n))
        if p1_has_source:
            non_sf_p1_cnt += 1
        # Add adversarial arcs between P_1 and bases (respecting Condition (4): not 2-blocked-0-covered!)
        for v in range(nb, n):
            pattern = rng.choice(["free_all", "1cov_2blk", "1blk_2free", "1cov_1blk_1free"])
            perm = [0, 1, 2]
            rng.shuffle(perm)
            if pattern == "1cov_2blk":
                # Covered by bases[perm[0]], blocked by bases[perm[1]] and bases[perm[2]]
                b0_v = [u for u in range(nb) if ((bases[perm[0]] >> u) & 1) and u >= 4]
                b1_v = [u for u in range(nb) if ((bases[perm[1]] >> u) & 1) and u >= 4]
                b2_v = [u for u in range(nb) if ((bases[perm[2]] >> u) & 1) and u >= 4]
                if b0_v:
                    out[b0_v[0]] |= (1 << v)
                if b1_v and not ((out[b1_v[0]] >> v) & 1):
                    out[v] |= (1 << b1_v[0])
                if b2_v and not ((out[b2_v[0]] >> v) & 1):
                    out[v] |= (1 << b2_v[0])
            elif pattern == "1blk_2free":
                b0_v = [u for u in range(nb) if ((bases[perm[0]] >> u) & 1) and u >= 4]
                # Only block bases[perm[0]] using a vertex NOT in the other two bases!
                excl = [u for u in b0_v if not ((bases[perm[1]] >> u) & 1) and not ((bases[perm[2]] >> u) & 1)]
                if excl:
                    out[v] |= (1 << excl[0])
            elif pattern == "1cov_1blk_1free":
                b0_v = [u for u in range(nb) if ((bases[perm[0]] >> u) & 1) and u >= 4]
                b1_v = [u for u in range(nb) if ((bases[perm[1]] >> u) & 1) and u >= 4]
                if b0_v:
                    out[b0_v[0]] |= (1 << v)
                if b1_v and not ((out[b1_v[0]] >> v) & 1):
                    out[v] |= (1 << b1_v[0])
        dist_q = build_quarter_kernel_3leaf_jss(n, out, 0b1111, hub, bases)
        verify_jss(n, out, dist_q)
    print(f"  PASS: 120/120 adversarial |K|=4 Quarter-Kernel + 3-Leaf JSS lifts verified (non-SF P_1={non_sf_p1_cnt}).")


# ============================================================================
# Suite 4: Target 3 — Generalized Triangle+Half-Blocker & Serial-Star JSS Lifts
# ============================================================================

def lift_serial_stars(n, out_adj, stars, base_dist):
    """
    Constructive exact-Fraction implementation of Theorem 3.2 (Source-Absorbed Serial-Star JSS Lift).
    Each entry in `stars` is (k, a_k, S_k_list) with A_k = {a_k}, N^-(s)={k}, N^+(s) <= {a_k}.
    """
    base_mask = (1 << n) - 1
    for k, _, S_k in stars:
        base_mask &= ~(1 << k)
        for s in S_k:
            base_mask &= ~(1 << s)

    thetas = {}
    for k, a_k, S_k in stars:
        pk = rk = qk = Fraction(0)
        for q_base, w in base_dist:
            c1 = closed_out_nbr(out_adj, q_base) & base_mask
            if (q_base >> a_k) & 1:
                pk += w
            elif not ((c1 >> a_k) & 1):
                rk += w
            else:
                qk += w
        assert pk <= Fraction(1, 2) and rk <= Fraction(1, 2) and pk + rk + qk == Fraction(1)
        theta = Fraction(0) if qk == 0 else (Fraction(1, 2) - rk) / qk
        assert Fraction(0) <= theta <= Fraction(1)
        thetas[k] = theta

    lifted = {}
    for q_base, w in base_dist:
        c1 = closed_out_nbr(out_adj, q_base) & base_mask
        forced = 0
        opt = []
        for k, a_k, S_k in stars:
            S_mask = sum(1 << s for s in S_k)
            if (q_base >> a_k) & 1:
                continue
            elif not ((c1 >> a_k) & 1):
                forced |= (1 << k)
            else:
                opt.append((thetas[k], k, S_mask))
        cuts = sorted({Fraction(0), Fraction(1)} | {th for th, _, _ in opt})
        for i in range(len(cuts) - 1):
            lo, hi = cuts[i], cuts[i + 1]
            dw = w * (hi - lo)
            if dw == 0:
                continue
            add_mask = forced
            for th, k, S_mask in opt:
                if th >= hi:
                    add_mask |= (1 << k)
                else:
                    add_mask |= S_mask
            q_full = q_base | add_mask
            lifted[q_full] = lifted.get(q_full, Fraction(0)) + dw
    return list(lifted.items())


def gen_random_sc_bounded(n, bound, mode, rng):
    out = [0] * n
    for i in range(n):
        out[i] |= (1 << ((i + 1) % n))
    in_deg = [1] * n
    out_deg = [1] * n
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)
             if not ((out[u] >> v) & 1) and not ((out[v] >> u) & 1)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() < 0.45:
            if rng.random() < 0.5:
                u, v = v, u
            if (mode == 'in' and in_deg[v] < bound) or (mode == 'out' and out_deg[u] < bound):
                out[u] |= (1 << v)
                out_deg[u] += 1
                in_deg[v] += 1
    return out


def check_target3_lifts(n, out):
    in_adj = compute_in_adj(n, out)
    has_digon = has_1tri = has_blocker = False
    for k in range(n):
        Ak = in_adj[k]
        Bk = out[k] & ~Ak
        dk_sf = all((in_adj[v] & ~(1 << k)) != 0 for v in range(n) if v != k)
        if not dk_sf:
            continue
        if Bk == 0:
            has_digon = True
        # Check B_k <= N^-_{D-k}(A_k)
        tri_ok = True
        m = Bk
        while m:
            bb = m & -m
            b = bb.bit_length() - 1
            if (out[b] & Ak) == 0:
                tri_ok = False
                break
            m ^= bb
        if not tri_ok:
            continue
        if Bk.bit_count() <= 1:
            has_1tri = True
            has_blocker = True
        else:
            for c in range(n):
                if c == k:
                    continue
                U = ((in_adj[c] & ~(1 << k)) | (1 << c)) & ~Ak
                if U & Bk:
                    continue
                ok_c = True
                um = U
                while um:
                    ub = um & -um
                    u = ub.bit_length() - 1
                    if (Bk & (out[u] | in_adj[u])) != Bk:
                        ok_c = False
                        break
                    um ^= ub
                if ok_c:
                    has_blocker = True
                    break
    return has_digon, has_1tri, has_blocker


def suite_4_target3_generalizations():
    print("\n=== Suite 4: Target 3 — Generalized Triangle+Half-Blocker & Serial-Star JSS Lifts ===")
    rng = random.Random(20404)

    # 4a. 150 constructive exact-Fraction lifts for Theorem 3.1 with |B_k| >= 2 (incl. purely oriented d^+(k)>=2!)
    tested_hb = 0
    ori_d2_cnt = 0
    for _ in range(5000):
        if tested_hb >= 150:
            break
        nb = rng.choice([5, 6])
        base_out = [0] * nb
        for i in range(nb):
            base_out[i] |= (1 << ((i + 1) % nb))
        pure_ori = (tested_hb < 75)
        for u in range(nb):
            for v in range(nb):
                if u != v and rng.random() < 0.45:
                    if pure_ori and ((base_out[v] >> u) & 1):
                        continue
                    base_out[u] |= (1 << v)
        in_b = compute_in_adj(nb, base_out)
        # Pick a blocker c in 0..nb-1, choose B_k of size >= 2 disjoint from N^-[c] (or with U = N^-[c]\A_k complete to B_k)
        c = rng.randrange(nb)
        c_in_closed = in_b[c] | (1 << c)
        # Choose A_k nonempty; either N^-[c] <= A_k (subcase i) or pick B_k complete to U = N^-[c]\A_k (subcase ii)
        if tested_hb % 2 == 0:
            # Subcase ii: U nonempty, every u in U adjacent to every b in B_k
            cand_B = [b for b in range(nb) if not ((c_in_closed >> b) & 1) and all(((base_out[u] | in_b[u]) >> b) & 1 for u in range(nb) if (c_in_closed >> u) & 1)]
            if len(cand_B) < 2:
                continue
            Bk_list = rng.sample(cand_B, rng.randint(2, min(3, len(cand_B))))
            # Ensure every b in Bk_list has an out-neighbor in A_k (disjoint from Bk_list)
            Ak_set = set()
            ok = True
            for b in Bk_list:
                nbrs = [a for a in range(nb) if ((base_out[b] >> a) & 1) and a not in Bk_list]
                if not nbrs:
                    ok = False
                    break
                Ak_set.add(rng.choice(nbrs))
            if not ok:
                continue
        else:
            # Subcase i: N^-[c] <= A_k, arbitrary B_k of size >= 2 in N^-(A_k) \ A_k
            Ak_set = {u for u in range(nb) if (c_in_closed >> u) & 1}
            Ak_mask = sum(1 << a for a in Ak_set)
            cand_B = [b for b in range(nb) if b not in Ak_set and (base_out[b] & Ak_mask)]
            if len(cand_B) < 2:
                continue
            Bk_list = rng.sample(cand_B, rng.randint(2, min(3, len(cand_B))))
        base_dist = find_jss_base(nb, base_out)
        n = nb + 1
        k = nb
        out = list(base_out) + [0]
        for a in Ak_set:
            out[a] |= (1 << k)
        for b in Bk_list:
            out[k] |= (1 << b)
        if not pure_ori:
            for a in Ak_set:
                if rng.random() < 0.3:
                    out[k] |= (1 << a)
        if is_oriented(n, out) and out[k].bit_count() >= 2:
            ori_d2_cnt += 1
        lifted, _ = lift_jss_generalized(n, out, [k], base_dist)
        verify_jss(n, out, lifted)
        tested_hb += 1
    assert tested_hb == 150
    print(f"  PASS: Theorem 3.1 (Triangle + Half-Blocker, |B_k|>=2): {tested_hb}/150 exact Fraction lifts verified (purely ori d^+(k)>=2: {ori_d2_cnt}).")

    # 4b. 100 constructive exact-Fraction lifts for Theorem 3.2 (Source-Absorbed Serial-Star JSS Lift, non-SF D-k!)
    for trial in range(100):
        nb = rng.choice([4, 5, 6])
        base_out = [0] * nb
        for i in range(nb):
            base_out[i] |= (1 << ((i + 1) % nb))
        for u in range(nb):
            for v in range(nb):
                if u != v and rng.random() < 0.3:
                    base_out[u] |= (1 << v)
        base_dist = find_jss_base(nb, base_out)
        num_stars = rng.choice([1, 2])
        out = list(base_out)
        stars = []
        for _ in range(num_stars):
            k = len(out)
            out.append(0)
            a_k = rng.randrange(nb)
            out[a_k] |= (1 << k)
            if rng.random() < 0.3:
                out[k] |= (1 << a_k)  # optional digon k <-> a_k!
            num_leaves = rng.choice([1, 2, 3])
            S_k = []
            for _ in range(num_leaves):
                s = len(out)
                out.append(0)
                out[k] |= (1 << s)
                if rng.random() < 0.5:
                    out[s] |= (1 << a_k)  # 3-cycle ear (else sink!)
                S_k.append(s)
            stars.append((k, a_k, S_k))
        n = len(out)
        assert is_source_free(n, out)
        lifted = lift_serial_stars(n, out, stars, base_dist)
        verify_jss(n, out, lifted)
    print("  PASS: Theorem 3.2 (Source-Absorbed Serial-Star JSS Lift, non-SF D-k): 100/100 exact Fraction lifts verified.")

    # 4c. Hit-rate benchmark on oriented SC Delta^-<=3 and Delta^+<=3 digraphs
    for mode in ("in", "out"):
        for n in (7, 9, 11):
            c_dig = c_1tri = c_hb = 0
            trials = 500
            for _ in range(trials):
                g = gen_random_sc_bounded(n, 3, mode, rng)
                d, t1, hb = check_target3_lifts(n, g)
                c_dig += d
                c_1tri += t1
                c_hb += hb
            print(f"  BENCH Oriented SC Delta^{'-' if mode=='in' else '+'}<=3 (n={n:2d}): digon={c_dig}/{trials}, 1-tri={c_1tri}/{trials} ({100*c_1tri/trials:.1f}%), half-blocker={c_hb}/{trials} ({100*c_hb/trials:.1f}%).")


if __name__ == "__main__":
    suite_1_audit_lifts()
    suite_2_audit_k4_strongp()
    suite_3_target2_k4_jss()
    suite_4_target3_generalizations()
    print("\nALL 4 SUITES PASSED (EXIT 0).")
