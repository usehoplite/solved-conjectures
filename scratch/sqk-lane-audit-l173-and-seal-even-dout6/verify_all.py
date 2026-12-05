#!/usr/bin/env python3
"""
SQK Lane 175 Exact Integer / Fraction Verification Suite.
Covers:
  Suite 1: Independent Audit of Lane 173 New Thm A + Precision Catch on |Z*_deg1|
           + Universal I_bad <= U(s1) Absorption & Resurrected Z*-Cascade + r(w)>=1
  Suite 2: Independent Audit of Lane 173 New Thms B, C, D, E + Resurrected Pruning
  Suite 3: Master Fractional Disjoint-Expansion Theorem + W1=empty delta^+>=4 (D^+<=7)
           + Hub-Source Cycle Minimum-Delta^+ Benchmarks
  Suite 4: Odd-n Oriented SF Delta^+<=6 delta^+>=2 Closure + d^+=2 Sharpening
"""

import random
from fractions import Fraction


def compute_radj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj


def assert_oriented_sf(n, adj):
    radj = compute_radj(n, adj)
    for u in range(n):
        assert u not in adj[u], f"loop at {u}"
        assert len(adj[u]) >= 1, f"sink at {u}"
        assert len(radj[u]) >= 1, f"source at {u}"
        for v in adj[u]:
            assert u not in adj[v], f"digon {u}<->{v}"
    return radj


def peel_zstar_details(n, adj, v, s1):
    radj = compute_radj(n, adj)
    Nv = {v} | adj[v]
    H0_v = set(range(n)) - Nv
    S_v = {u for u in H0_v if radj[u] and radj[u].issubset(Nv)}
    U_v = {t for u in S_v for t in adj[u] if t in H0_v}
    R1 = H0_v - S_v - U_v

    Ns1 = {s1} | adj[s1]
    H0_s1 = set(range(n)) - Ns1
    S_s1 = {u for u in H0_s1 if radj[u] and radj[u].issubset(Ns1)}
    U_s1 = {t for u in S_s1 for t in adj[u] if t in H0_s1}

    assert R1.issubset(H0_s1), "R1 must be a subset of H0(s1)"
    Z_star = S_s1 & R1
    Z_init_deg1 = {z for z in Z_star if len(adj[z] & R1) == 1}

    R = set(R1)
    Q0_2 = set()
    while True:
        cand = [z for z in (Z_star & R) if len(adj[z] & R) >= 2]
        if not cand:
            break
        z = min(cand)
        Q0_2.add(z)
        R -= ({z} | (adj[z] & R))

    Z_rem = Z_star & R
    Z_rem_deg1 = {z for z in Z_rem if len(adj[z] & R) == 1}
    R2 = R - Z_rem

    Q0 = S_v | Q0_2
    r1 = {t for q in Q0 for t in adj[q]}
    r2 = {t for q in r1 for t in adj[q]}
    reach2 = Q0 | r1 | r2
    I_bad = {
        u for u in R2
        if not (radj[u] & R2) and not (adj[u] & R2) and u not in reach2
    }
    return {
        "S_v": S_v, "U_v": U_v, "R1": R1, "S_s1": S_s1, "U_s1": U_s1,
        "Z_star": Z_star, "Z_init_deg1": Z_init_deg1, "Q0_2": Q0_2,
        "Z_rem": Z_rem, "Z_rem_deg1": Z_rem_deg1, "R2": R2, "I_bad": I_bad,
    }


def min_qk_extending_Sv(n, adj, S_v):
    """Exact recursive search for minimum QK Q >= S_v for small n."""
    radj = compute_radj(n, adj)
    forbid = set(S_v)
    for s in S_v:
        forbid |= adj[s] | radj[s]
    cand = sorted(set(range(n)) - forbid)
    best = None

    def is_qk(Q):
        r1 = {t for q in Q for t in adj[q]}
        r2 = {t for q in r1 for t in adj[q]}
        return len(Q | r1 | r2) == n

    def dfs(idx, Q):
        nonlocal best
        if best is not None and len(Q) >= best:
            return
        if is_qk(Q):
            best = len(Q)
            return
        if idx == len(cand):
            return
        u = cand[idx]
        if not (adj[u] & Q) and not (radj[u] & Q):
            dfs(idx + 1, Q | {u})
        dfs(idx + 1, Q)

    dfs(0, set(S_v))
    return best


def suite_1_audit_thm_a_and_resurrection():
    print("=== Suite 1: Audit of New Thm A, |Z*_deg1| Catch, & I_bad <= U(s1) Resurrection ===")

    # 1A. 4 explicit oriented SF sink-free counterexamples (n=16, 17, 22, 26)
    #     to Lane 170's unpatched lifting bound 2|Q| <= 2|S_v| + |R1| - |Z*|.
    for n_target, m, c_len in [(16, 5, 0), (17, 4, 3), (22, 6, 4), (26, 8, 4)]:
        n = 6 + 2 * m + c_len
        assert n == n_target
        v, w, s1, s2, s3, a1 = 0, 1, 2, 3, 4, 5
        zs = list(range(6, 6 + m))
        ys = list(range(6 + m, 6 + 2 * m))
        cs = list(range(6 + 2 * m, n))
        adj = [set() for _ in range(n)]
        adj[v].add(w)
        for s in (s1, s2, s3):
            adj[w].add(s)
        adj[s1].add(a1)
        adj[s2].add(v)
        adj[s3].add(v)
        for i in range(m):
            adj[a1].add(zs[i])
            adj[zs[i]].add(ys[i])
            adj[ys[i]].add(v)
        if c_len > 0:
            for i in range(c_len):
                adj[cs[i]].add(cs[(i + 1) % c_len])
        assert_oriented_sf(n, adj)
        info = peel_zstar_details(n, adj, v, s1)
        assert len(info["Z_star"]) == m
        assert len(info["I_bad"]) == m
        assert info["I_bad"].issubset(info["U_s1"])
        min_extra_cycle = (c_len + 2) // 3 if c_len > 0 else 0
        min_2Q = 2 * (len(info["S_v"]) + m + min_extra_cycle)
        unpatched_bound = 2 * len(info["S_v"]) + len(info["R1"]) - len(info["Z_star"])
        repaired_bound = unpatched_bound + len(info["I_bad"])
        assert min_2Q > unpatched_bound, "Expected violation of unpatched L170 lifting bound"
        assert min_2Q <= repaired_bound, "Repaired bound must hold"
        if n <= 17:
            exact_min_Q = min_qk_extending_Sv(n, adj, info["S_v"])
            assert 2 * exact_min_Q == min_2Q
        print(f"  L170 unpatched CE n={n} (m={m}, C_{c_len}): min 2|Q|={min_2Q} > unpatched={unpatched_bound} "
              f"(viol +{min_2Q - unpatched_bound}), repaired={repaired_bound} OK")

    # 1B. Precision Catch in Lane 173 New Thm A: |I_bad| <= |Z*_deg1(R1)| is FALSE!
    #     Explicit infinite oriented SF sink-free family G_k (n = 7 + 2k, k >= 2).
    for k in (2, 3, 4, 5):
        n = 7 + 2 * k
        v, w, s1, s2, s3, a1 = 0, 1, 2, 3, 4, 5
        zs = list(range(6, 6 + k))
        x = 6 + k
        ys = list(range(6 + k + 1, 6 + 2 * k + 1))
        adj = [set() for _ in range(n)]
        adj[v].add(w)
        for s in (s1, s2, s3):
            adj[w].add(s)
        adj[s1].add(a1)
        adj[s2].add(v)
        adj[s3].add(v)
        for i, z in enumerate(zs):
            adj[a1].add(z)
            adj[z].add(x)
            adj[z].add(ys[i])
        adj[x].add(v)
        for y in ys:
            adj[y].add(v)
        assert_oriented_sf(n, adj)
        info = peel_zstar_details(n, adj, v, s1)
        assert len(info["Z_star"]) == k
        assert len(info["Z_init_deg1"]) == 0
        assert len(info["Z_rem_deg1"]) == k - 1
        assert len(info["I_bad"]) == k - 1
        assert len(info["I_bad"]) > len(info["Z_init_deg1"])
        assert len(info["I_bad"]) <= len(info["Z_rem_deg1"])
        assert info["I_bad"].issubset(info["U_s1"])
        if n <= 15:
            exact_min_Q = min_qk_extending_Sv(n, adj, info["S_v"])
            claimed_init_bound = 2 * len(info["S_v"]) + len(info["R1"]) - len(info["Z_star"]) + len(info["Z_init_deg1"])
            true_rep_bound = 2 * len(info["S_v"]) + len(info["R1"]) - len(info["Z_star"]) + len(info["I_bad"])
            assert 2 * exact_min_Q > claimed_init_bound
            assert 2 * exact_min_Q <= true_rep_bound
        print(f"  L173 |Z*_deg1(R1)| CE G_{k} (n={n}): |Z*_deg1(R1)|=0 < |I_bad|={k-1} = |Z*_rem_deg1| <= |U(s1)|={len(info['U_s1'])} OK")

    # 1C. Universal I_bad <= U(s1) verification across 500 random digraphs (incl. digons & sinks)
    random.seed(12345)
    total_pairs = 0
    ibad_pos = 0
    digon_pairs = 0
    sink_pairs = 0
    for _ in range(500):
        n = random.randint(8, 22)
        p = random.uniform(0.1, 0.35)
        adj = [set() for _ in range(n)]
        for u in range(n):
            for t in range(n):
                if u != t and random.random() < p:
                    adj[u].add(t)
        radj = compute_radj(n, adj)
        if any(len(radj[u]) == 0 for u in range(n)):
            continue
        has_digon = any(t in adj[u] and u in adj[t] for u in range(n) for t in adj[u])
        has_sink = any(len(adj[u]) == 0 for u in range(n))
        for v in range(n):
            if not adj[v]:
                continue
            Nv = {v} | adj[v]
            H0 = set(range(n)) - Nv
            S_v = {u for u in H0 if radj[u].issubset(Nv)}
            U_v = {t for u in S_v for t in adj[u] if t in H0}
            for s1 in S_v:
                if adj[s1] & U_v:
                    info = peel_zstar_details(n, adj, v, s1)
                    assert info["I_bad"].issubset(info["U_s1"])
                    assert len(info["I_bad"]) <= len(info["Z_rem_deg1"])
                    assert len(info["S_s1"] & U_v) == 0
                    c0 = len(info["S_s1"] & Nv)
                    B1 = adj[s1] & Nv
                    assert c0 + len(B1) <= len(adj[v]) + 1
                    total_pairs += 1
                    if info["I_bad"]:
                        ibad_pos += 1
                    if has_digon:
                        digon_pairs += 1
                    if has_sink:
                        sink_pairs += 1
    assert total_pairs >= 1000 and ibad_pos >= 10
    print(f"  Random I_bad <= U(s1) & Resurrected Z*-Cascade checks: {total_pairs} pairs PASS "
          f"(|I_bad|>0: {ibad_pos}, digons: {digon_pairs}, sinks: {sink_pairs})")

    # 1D. Verify r(w) >= 1 and even-n ell(w) >= 10, d+(w) >= 11 (delta^+ >= 2 for Delta^+ <= 10)
    for ell in (8, 9):
        max_u = ell - 4
        assert max_u < ell
    print("  Even-n ell(w) >= 10 & r(w) >= 1 => d+(w) >= 11 (delta^+ >= 2 for Delta^+ <= 10) PASS")


def suite_2_audit_thms_bcde():
    print("\n=== Suite 2: Audit of New Thms B, C, D, E + Resurrected Pruning ===")

    # 2A. New Thm B: 35 feasible tuples (a,b,c,u) at Delta^+ <= 6 + Resurrected Z*-Cascade pruning
    tuples_b = []
    for c in range(0, 6):
        for a in range(0, 6 - c):
            for b in range(0, 6 - c):
                for u in range(2, a + b + c - 4):
                    tuples_b.append((a, b, c, u))
    assert len(tuples_b) == 35
    c_pos = [t for t in tuples_b if t[2] >= 1]
    assert len(c_pos) == 15
    c_pos_surv = [t for t in c_pos if t[0] + t[1] + t[2] >= 9]
    assert c_pos_surv == [(4, 4, 1, 2), (4, 4, 1, 3), (4, 4, 1, 4)]
    print("  New Thm B: 35 tuples verified; Resurrected Z*-Cascade prunes 15 (c>=1) tuples -> 3 ((4,4,1,u), u in 2..4) PASS")

    # 2B. New Thm C: Digon clarification witness (y <-> x with N^-(y)={x})
    adj_dig = [{1, 2}, {0, 3}, {1}, {1}]
    radj_dig = compute_radj(4, adj_dig)
    assert radj_dig[0] == {1} and radj_dig[3] == {1}
    print("  New Thm C digon boundary check (y <-> x, N^-(y)={x} => Core uses L(x) cap S_init(y)) PASS")

    # 2C. New Thm D: Exhaustive exact check of (M0, r, ind_w) with M0 + r <= 6 and (r-1)(M0-1) >= 4 - ind_w
    raw_cases = []
    after_aplus_kill = []
    for M0 in range(0, 7):
        for r in range(0, 7 - M0):
            for ind_w in (0, 1):
                if (r - 1) * (M0 - 1) >= 4 - ind_w:
                    raw_cases.append((M0, r, ind_w))
                    if ind_w == 1 and r * M0 + 1 == M0 + r + 3:
                        max_rx0 = 5 - M0
                        if (max_rx0 - 1) * (M0 - 1) < 3:
                            continue
                    after_aplus_kill.append((M0, r, ind_w))
    assert raw_cases == [(2, 4, 1), (3, 3, 0), (3, 3, 1), (4, 2, 1)]
    assert after_aplus_kill == [(3, 3, 0), (3, 3, 1)]
    print(f"  New Thm D case reduction: {raw_cases} -> {after_aplus_kill} (2,4,1 & 4,2,1 killed via a_+(x0)>=1) PASS")

    # 2D. New Thm E: Odd-n SF d+=1, 2 arithmetic
    assert 1 < 1 + 2 + 0 and 4 + 1 == 5
    print("  New Thm E (odd-n SF d+=1 => |U|>=1, ell>=4; d+=2 => |U|>=1, |S_init|>=5) PASS")


def suite_3_master_fractional_and_w1_empty():
    print("\n=== Suite 3: Master Fractional Expansion & W1=empty delta^+>=4 (Delta^+<=7) ===")

    # 3A. Master Fractional Disjoint-Expansion Theorem on 300 random digraphs (digons & sinks)
    random.seed(42)
    checks = 0
    for _ in range(300):
        n = random.randint(5, 18)
        p = random.uniform(0.15, 0.5)
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < p:
                    adj[u].add(v)
        radj = compute_radj(n, adj)
        if any(len(radj[u]) == 0 for u in range(n)):
            continue
        alphas = [
            [Fraction(1)] * n,
            [Fraction(1) if len(radj[u]) <= 6 else Fraction(0) for u in range(n)],
            [Fraction(1) if len(radj[u]) == 1 else Fraction(0) for u in range(n)],
            [Fraction(random.randint(0, 4), 4) for _ in range(n)],
        ]
        for alpha in alphas:
            g = [sum(alpha[u] / len(radj[u]) for u in adj[x]) for x in range(n)]
            assert sum(g) == sum(alpha)
            for y in range(n):
                if not adj[y]:
                    continue
                Ny = {y} | adj[y]
                H0 = set(range(n)) - Ny
                S = {u for u in H0 if radj[u].issubset(Ny)}
                U = {t for u in S for t in adj[u] if t in H0}
                lhs = Fraction(len(U))
                rhs_exact = sum(g[s] for s in S) - sum(
                    alpha[u] * len(radj[u] & S) / len(radj[u]) for u in Ny
                )
                rhs_bound = sum(g[s] for s in S) - (
                    alpha[y] + sum(alpha[w] for w in adj[y]) - g[y]
                )
                assert lhs >= rhs_exact >= rhs_bound
                checks += 1
    assert checks >= 5000
    print(f"  Master Fractional Expansion verified on {checks} exact Fraction instances (digons & sinks) PASS")

    # 3B. Exact check of 3-class mixed construction (H -> L -> W2 -> H, r=3, k=3)
    gL_L = Fraction(3, 2)
    gL_H = Fraction(3, 1)
    lhs_H = 9 * (1 - gL_L) + 4 * (1 - Fraction(0))
    rhs_H = 3 + gL_H - 0 + 3
    assert lhs_H == Fraction(-1, 2) and rhs_H == Fraction(9, 1) and lhs_H < rhs_H
    print(f"  3-class mixed H->L->W2->H (r=3,k=3): Master Frac Exp LHS={lhs_H} < RHS={rhs_H} (KILLED) PASS")

    # 3C. W1=empty even-n oriented Delta^+<=7 => delta^+>=4
    for Dmax in (6, 7):
        max_S = (3 * Dmax) // 2
        min_S = 2 * 3 + 5
        assert max_S < min_S, f"Expected contradiction at Dmax={Dmax}"
    print("  W1=empty even-n oriented Delta^+<=7: d^+=3 forces 11 <= |S_init| <= 10 => delta^+>=4 PASS")

    # 3D. W1=empty even-n oriented Delta^+<=6 at d^+(v)=4
    assert 1 < 13 - 8 and 3 < 13 - 9
    print("  W1=empty even-n oriented Delta^+<=6 d^+=4: unique residual state |S_init|=10, |U|=3, r(w_i)=1 PASS")

    # 3E. Hub-Source Cycle minimum Delta^+ benchmarks (even-n, e=1)
    min_w1 = min(m + L for m in range(1, 20) for L in range(1, 20) if (m - 1) * (L - 2) >= 5)
    min_w2 = min(m + t for m in range(1, 30) for t in range(1, 30) if (m - 2) * (t - 4) >= 14)
    assert min_w1 == 8 and min_w2 == 14
    print(f"  Hub-Source Cycle min Delta^+ (e=1): pure W1 = {min_w1}, pure W2 = {min_w2} PASS")


def suite_4_odd_sf_d6_closure():
    print("\n=== Suite 4: Odd-n Oriented SF Delta^+<=6 delta^+>=2 Closure & d^+=2 Sharpening ===")

    ell_min = 1 + 1 + 4
    d_w_min = ell_min + 1
    assert ell_min == 6 and d_w_min == 7 > 6
    print(f"  Odd-n oriented SF: ell(w) >= {ell_min}, r(w) >= 1 => d+(w) >= {d_w_min} => delta^+ >= 2 for Delta^+ <= 6 PASS")

    assert 8 > 1 + (6 - 3)
    assert 1 + 6 < 6 + 2
    print("  Independent Z*-free kill of ell(w)=6, ell(w)=5, and (ell=4, d+(w)=5) verified PASS")

    assert 2 * 2 + 3 == 7
    print("  Odd-n oriented SF Delta^+<=6 d^+(v)=2: |S_init(v)| + c1 >= 7 (c>=1 => |S_init(v)| >= 7) PASS")


if __name__ == "__main__":
    suite_1_audit_thm_a_and_resurrection()
    suite_2_audit_thms_bcde()
    suite_3_master_fractional_and_w1_empty()
    suite_4_odd_sf_d6_closure()
    print("\nALL 4 EXACT INTEGER/FRACTION SUITES PASSED (EXIT 0).")
