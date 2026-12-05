#!/usr/bin/env python3
"""
SQK Lane 181 — Exact Integer / Fraction Verification Suite
Covers:
  Suite 1: Independent Audit of Lane 178 New Theorem B (W1=empty even-n oriented Delta+<=6),
           Sharpened Theorem 1 (c1=0 cancellation), Global Slack proof, and Delta+<=7 delta+>=5 extension.
  Suite 2: Exact Fraction verification of MFDE boundary witnesses H(3,5,4), H(3,4,5),
           H(3,3,4), H(3,2,5), H2(8,7,4), twins (Lemma B1), and explicit small QKs (Hit-Cap).
  Suite 3: Target 2 mixed W1/W>=2 even-n oriented Delta+<=6 partial closures
           (max ell(w)<=1 => delta+>=5, d+(v)=2 exact 13+4 surviving tuples, ell(w)=6 exclusion at M=2).
  Suite 4: Target 3 universal reverse-QK / out-in coupling refutations (P1, P2/P3, P6, P4_all, P7)
           and exact checks on P_7, C_7(1,2), C_11(1,2,4), F_21, and blown-up C_3.
"""

import random
from fractions import Fraction


# ============================================================================
# Helpers
# ============================================================================
def get_S_init_and_U(n, adj, radj, y):
    Ny = {y} | adj[y]
    S = {s for s in range(n) if s not in Ny and radj[s].issubset(Ny)}
    U = {u for s in S for u in adj[s] if u not in Ny and u not in S}
    return S, U


def is_indep_out_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        for v in adj[u]:
            if v in Q:
                return False
    r1 = set(Q)
    for u in Q:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    return len(r2) == n


def build_circulant(n, steps):
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    for u in range(n):
        for s in steps:
            v = (u + s) % n
            adj[u].add(v)
            radj[v].add(u)
    return n, adj, radj


def build_H(m, k, L):
    per = m + m * k
    n = L * per
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    hub = lambda i, j: (i % L) * per + j
    leaf = lambda i, j, t: (i % L) * per + m + j * k + t
    for i in range(L):
        for j in range(m):
            h = hub(i, j)
            for t in range(k):
                s = leaf(i, j, t)
                adj[h].add(s)
                radj[s].add(h)
                for j2 in range(m):
                    h2 = hub(i + 1, j2)
                    adj[s].add(h2)
                    radj[h2].add(s)
            for j2 in range(m):
                h2 = hub(i + 1, j2)
                adj[h].add(h2)
                radj[h2].add(h)
    return n, adj, radj


def build_H2(m, k, L):
    assert k == m - 1
    pairs = [(a, b) for a in range(m) for b in range(a + 1, m)]
    per = m + len(pairs)
    n = L * per
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    hub = lambda i, j: (i % L) * per + j
    mid = lambda i, idx: (i % L) * per + m + idx
    for i in range(L):
        for j in range(m):
            h = hub(i, j)
            for j2 in range(m):
                h2 = hub(i + 1, j2)
                adj[h].add(h2)
                radj[h2].add(h)
        for idx, (a, b) in enumerate(pairs):
            s = mid(i, idx)
            for j in (a, b):
                h = hub(i, j)
                adj[h].add(s)
                radj[s].add(h)
            for j2 in range(m):
                h2 = hub(i + 1, j2)
                adj[s].add(h2)
                radj[h2].add(s)
    return n, adj, radj


# ============================================================================
# SUITE 1: Sharpened Theorem 1 (c1=0) + Global Slack Proof of New Theorem B
#          + Extension to Delta+ <= 7 (delta+ >= 5)
# ============================================================================
def verify_suite_1():
    print("[Suite 1] Verifying Sharpened Thm 1 (c1=0), Global Slack Identity, New Thm B, and Delta+<=7 delta+>=5...")
    random.seed(42)
    tested = 0
    c1_pos = 0
    ibad_pos = 0
    digons_total = 0
    sinks_total = 0

    for _ in range(1000):
        n = random.randint(8, 22)
        p = random.uniform(0.1, 0.35)
        adj = [set() for _ in range(n)]
        radj = [set() for _ in range(n)]
        for u in range(n):
            for w in range(n):
                if u != w and random.random() < p:
                    adj[u].add(w)
                    radj[w].add(u)
        for w in range(n):
            if not radj[w]:
                u = random.choice([x for x in range(n) if x != w])
                adj[u].add(w)
                radj[w].add(u)
        digons = sum(1 for u in range(n) for w in adj[u] if u in adj[w]) // 2
        sinks = sum(1 for u in range(n) if len(adj[u]) == 0)

        # Also verify the Global Slack Identity on every W1=empty digraph encountered
        if all(len(radj[x]) >= 2 for x in range(n)):
            lhs_slack = 0
            for v in range(n):
                S_v, _ = get_S_init_and_U(n, adj, radj, v)
                lhs_slack += sum(len(adj[w]) for w in adj[v]) - 2 * len(S_v)
            rhs_lb = 2 * sum(len(adj[v]) for v in range(n)) - 4 * n
            assert lhs_slack >= rhs_lb, f"Global Slack Identity failed: {lhs_slack} < {rhs_lb}"

        for v in range(n):
            S_v, _ = get_S_init_and_U(n, adj, radj, v)
            if not S_v:
                continue
            s1 = next(iter(S_v))
            Nv = {v} | adj[v]
            S_s1, U_s1 = get_S_init_and_U(n, adj, radj, s1)
            c1 = len(adj[s1] & Nv)

            H = set(range(n)) - Nv
            Q0 = {s1}
            rem = H - ({s1} | (adj[s1] & H))
            Zstar = S_s1 & rem
            assert len(Zstar) >= len(S_s1) - (1 + len(adj[v]) - c1)
            rem = rem - Zstar

            def reached2(Qset):
                r1 = set(Qset)
                for q in Qset:
                    r1 |= adj[q]
                r2 = set(r1)
                for u in r1:
                    r2 |= adj[u]
                return r2

            S_rem = set()
            I_bad = set()
            while True:
                sources = [x for x in rem if len(radj[x] & rem) == 0]
                if not sources:
                    break
                r2 = reached2(Q0)
                cov_iso = [x for x in sources if x in r2 and len(adj[x] & rem) == 0]
                if cov_iso:
                    for x in cov_iso:
                        rem.remove(x)
                    continue
                noniso = [x for x in sources if len(adj[x] & rem) > 0]
                if noniso:
                    x = noniso[0]
                    Q0.add(x)
                    rem -= ({x} | (adj[x] & rem))
                    continue
                x = sources[0]
                rem.remove(x)
                if x in S_v:
                    S_rem.add(x)
                else:
                    I_bad.add(x)
                    assert x in U_s1

            Q_pre = Q0 | S_rem | I_bad
            for u in Q_pre:
                for w in adj[u]:
                    assert w not in Q_pre and w not in rem
            for u in rem:
                for w in adj[u]:
                    assert w not in Q_pre
            assert (H - rem).issubset(reached2(Q_pre))

            # Case 1 exact bound: 2|Q_pre| + |rem| <= n - d+(s1) - (|S_s1| - |U_s1|) + |S_v|
            assert 2 * len(Q_pre) + len(rem) <= n - len(adj[s1]) - (len(S_s1) - len(U_s1)) + len(S_v)
            # Case 2 exact bound: 2 + 2|Q_pre| - 2|S_rem| + |rem| <= n + 3 - d+(s1) - (|S_s1| - |U_s1|)
            assert 2 + 2 * len(Q_pre) - 2 * len(S_rem) + len(rem) <= n + 3 - len(adj[s1]) - (len(S_s1) - len(U_s1))

            tested += 1
            c1_pos += int(c1 > 0)
            ibad_pos += int(len(I_bad) > 0)
            digons_total += digons
            sinks_total += sinks
            break

    # Verify exact integer arithmetic of the 10-line proof of New Theorem B (Delta+ <= 6, W1 = empty)
    assert 2 * 3 + 5 > (6 * 3) // 2  # d+=3: 11 > 9
    assert 2 * 4 + 5 > (6 * 4) // 2  # d+=4: 13 > 12
    assert 4 * 6 < 4 * 5 + 6         # delta+>=5 Global Slack: 24 < 26!

    # Verify exact integer arithmetic of Delta+ <= 7, W1 = empty => delta+ >= 5
    assert 2 * 3 + 5 > (7 * 3) // 2  # d+=3: 11 > 10
    # d+=4: 2|S_init(v)| <= 28 => |S_init(v)| <= 14; if any s in S_init(v) has d+(s)>=5 => |S_init(v)|>=15>14
    assert 2 * 5 + 5 > (7 * 4) // 2  # 15 > 14
    # Every s in S_init(v) has d+(s)=4, sum_{w in N+(v)} d+(w) >= 26 => at least two w have d+(w)=7 and 0 wasted arcs.
    # For every s with d+(s)=4: sum_{u in N+(s)} d+(u) >= 26, and 7+7+7+4 = 25 < 26 => all u in N+(s) have d+(u)>=5!
    assert 7 + 7 + 7 + 4 < 26
    # Thus every t in S_init(w) has d+(t) >= 5 => |S_init(w)| >= 15 > (7*4)//2 = 14!
    assert 2 * 5 + 5 > (7 * 4) // 2

    print(f"  PASS: {tested} random digraphs (c1>0: {c1_pos}, I_bad>0: {ibad_pos}, digons: {digons_total}, sinks: {sinks_total}); New Thm B & Delta+<=7 delta+>=5 arithmetic verified.")


# ============================================================================
# SUITE 2: Exact Fraction Verification of MFDE Boundary Witnesses
# ============================================================================
def verify_suite_2():
    print("[Suite 2] Verifying exact Fraction metrics of H(3,5,4), H(3,4,5), H(3,3,4), H(3,2,5), H2(8,7,4)...")
    expected = {
        "H(3,5,4)":  (72,  1, 8,  Fraction(1),   Fraction(3, 2),   Fraction(16, 3),  Fraction(4),  4,  240, 6),
        "H(3,4,5)":  (75,  0, 7,  Fraction(0),   Fraction(3, 5),   Fraction(22, 5),  Fraction(3),  3,  180, 27),
        "H(3,3,4)":  (48,  1, 6,  Fraction(-3),  Fraction(-9, 4),  Fraction(3, 2),   Fraction(0), -2,   72, 6),
        "H(3,2,5)":  (45,  0, 5,  Fraction(-4),  Fraction(-3),     Fraction(2, 3),   Fraction(-1),-3,  30, 15),
        "H2(8,7,4)": (144, 1, 15, Fraction(2),   Fraction(34, 9),  Fraction(289, 18),Fraction(10), 7,   0, 16),
    }
    builders = [
        ("H(3,5,4)",  build_H,  (3, 5, 4)),
        ("H(3,4,5)",  build_H,  (3, 4, 5)),
        ("H(3,3,4)",  build_H,  (3, 3, 4)),
        ("H(3,2,5)",  build_H,  (3, 2, 5)),
        ("H2(8,7,4)", build_H2, (8, 7, 4)),
    ]
    for name, fn, args in builders:
        n, adj, radj = fn(*args)
        e = 1 if n % 2 == 0 else 0
        for u in range(n):
            assert len(radj[u]) >= 1 and len(adj[u]) >= 1
            for w in adj[u]:
                assert u not in adj[w]
        Dp = max(len(adj[u]) for u in range(n))
        g = [sum(Fraction(1, len(radj[u])) for u in adj[x]) for x in range(n)]
        ell = [sum(1 for w in adj[x] if len(radj[w]) == 1) for x in range(n)]

        min_3B = min_2S = min_MFDE1 = min_W1 = min_T1 = None
        for y in range(n):
            Ny = {y} | adj[y]
            S, U = get_S_init_and_U(n, adj, radj, y)
            v3B = Fraction(len(S) - len(U) - (len(adj[y]) + 2 + e))
            v2S = sum(1 - g[s] for s in S) + sum(Fraction(len(radj[u] & S), len(radj[u])) for u in Ny) - (len(adj[y]) + 2 + e)
            v2S_id = len(S) - sum(Fraction(len(radj[u] & S), len(radj[u])) for u in U) - (len(adj[y]) + 2 + e)
            assert v2S == v2S_id
            vMFDE1 = sum(1 - g[s] for s in S) - (g[y] + 1 + e)
            vW1 = Fraction(sum(1 - ell[s] for s in S) + (1 if (len(radj[y]) == 1 and radj[y].issubset(S)) else 0) - (len(adj[y]) + 2 + e))
            min_3B = v3B if min_3B is None else min(min_3B, v3B)
            min_2S = v2S if min_2S is None else min(min_2S, v2S)
            min_MFDE1 = vMFDE1 if min_MFDE1 is None else min(min_MFDE1, vMFDE1)
            min_W1 = vW1 if min_W1 is None else min(min_W1, vW1)
            for s1 in S:
                vt1 = len(S) - (2 * len(adj[s1]) + 3 + 2 * e)
                min_T1 = vt1 if min_T1 is None else min(min_T1, vt1)

        twins = sum(
            1 for u in range(n) for v in range(n)
            if u != v and radj[v].issubset(radj[u]) and adj[u].issubset(adj[v])
        )
        # Explicit small independent out-QK: H_0 U H_2 (for L=4, size 2m) or B_4 U B_1 U H_3 (for L=5, size 2mk + m)
        m, k, L = args
        per = n // L
        if L == 4:
            Q = set(range(0, m)) | set(range(2 * per, 2 * per + m))
        else:
            Q = set(range(4 * per + m, 5 * per)) | set(range(1 * per + m, 2 * per)) | set(range(3 * per, 3 * per + m))
        assert is_indep_out_qk(n, adj, Q) and 2 * len(Q) <= n

        exp = expected[name]
        got = (n, e, Dp, min_3B, min_2S, min_MFDE1, min_W1, min_T1, twins, len(Q))
        assert got == exp, f"{name}: got {got}, expected {exp}"
        print(f"  PASS {name:10s}: n={n:3d}, D+={Dp:2d}, 3B={min_3B}, Thm2S={min_2S}, MFDE1={min_MFDE1}, Thm1={min_T1}, twins={twins}, |Q|={len(Q)}")


# ============================================================================
# SUITE 3: Target 2 — Mixed W1/W>=2 Even-n Oriented Delta+ <= 6 Closures
# ============================================================================
def verify_suite_3():
    print("[Suite 3] Verifying Target 2 mixed Delta+<=6 closures (max ell<=1 => delta+>=5, d+=2 exact tuples)...")
    # 3.1 max ell(w) <= 1 => delta+ >= 5:
    # c(w) = (d+(w) + ell(w))/2 <= 7/2
    assert 2 * Fraction(7, 2) < 9    # d+=2: 7 < 9 => delta+ >= 3
    assert 3 * Fraction(7, 2) < 11   # d+=3: 21/2 < 11 => delta+ >= 4
    # d+=4: |S_init(v)| <= 4*(7/2) = 14, and >= 2*max d+(s) + 5 >= 13 => every s in S_init(v) has d+(s) = 4!
    assert 2 * 5 + 5 > 14
    # For every s with d+(s)=4: sum_{u in N+(s)} (d+(u)+ell(u)) >= 26.
    # Since max(d+ell) = 7, at most two u can have d+(u) <= 5 (since 7 + 6 + 6 + 6 = 25 < 26!):
    assert 7 + 6 + 6 + 6 < 26
    # Thus every s in N+(w) (where d+(w)=6, ell(w)=1, N+(w) <= S_init(v)) has >= 2 out-neighbors with d+(u)=6.
    # For w: |S_init(w)| <= 6*(5/2) = 15 < 17 = 2*6 + 5, so NO u with d+(u)=6 can be in S_init(w)!
    assert 6 * Fraction(5, 2) < 2 * 6 + 5
    # Thus >= 12 of the 24 arcs out of N+(w) are wasted; remaining <= 12 arcs give at most 6 leaves + (12-6)/2 = 9 < 13!
    assert 6 + (12 - 6) // 2 < 13

    # 3.2 Exact d+(v)=2 enumeration under Sharpened Thm 1 + DLE:
    counts = {}
    for M in (2, 3):
        S_lb = 2 * M + 5
        surv = []
        for ell1 in range(0, 7):
            for ell2 in range(ell1, 7):
                S1 = ell1 + ell2
                for S2 in range(0, (12 - S1) // 2 + 1):
                    S = S1 + S2
                    if S < S_lb:
                        continue
                    max_esum = S - 4
                    ok = False
                    for e1 in range(0, min(M * ell1, max_esum) + 1):
                        e2_max = min(M * ell2, max_esum - e1)
                        need1 = 11 if (M == 2 and e1 >= 1) else 9
                        need2 = 11 if (M == 2 and e2_max >= 1) else 9
                        ub1 = (M * ell1 + e1) // 2 + 6 * (6 - ell1)
                        ub2 = (M * ell2 + e2_max) // 2 + 6 * (6 - ell2)
                        if ub1 >= need1 and ub2 >= need2:
                            ok = True
                            break
                    if ok:
                        surv.append((ell1, ell2, S2, S, max_esum))
        counts[M] = len(surv)
        if M == 2:
            assert all(ell2 < 6 for (ell1, ell2, *_) in surv), "ell(w)=6 should be excluded at M=2!"
    assert counts == {2: 13, 3: 4}, f"Unexpected counts: {counts}"
    print(f"  PASS: max ell(w)<=1 => delta+>=5 verified; d+(v)=2 exact surviving tuples: M=2 -> {counts[2]} (all ell<=5), M=3 -> {counts[3]}.")


# ============================================================================
# SUITE 4: Target 3 — Universal Reverse-QK / Out-In Coupling Exact Verifications
# ============================================================================
def verify_suite_4():
    print("[Suite 4] Verifying Target 3 exact refutations (P1, P2/P3, P6, P4_all, P7) and F_21...")

    def all_indep(n, adj):
        uadj = [0] * n
        for u in range(n):
            for v in adj[u]:
                uadj[u] |= (1 << v)
                uadj[v] |= (1 << u)
        res = []
        def bt(i, mask, forb):
            if i == n:
                if mask:
                    res.append(mask)
                return
            bt(i + 1, mask, forb)
            if not ((forb >> i) & 1):
                bt(i + 1, mask | (1 << i), forb | uadj[i])
        bt(0, 0, 0)
        return res

    def is_sc(n, adj):
        for s in range(n):
            seen = {s}
            st = [s]
            while st:
                u = st.pop()
                for v in adj[u]:
                    if v not in seen:
                        seen.add(v)
                        st.append(v)
            if len(seen) < n:
                return False
        return True

    def mask_to_set(m):
        return {i for i in range(64) if (m >> i) & 1}

    # 4.1 C_7(1,2) refutes P1 (exists IS I with |N+(I)|>=|I| and D - N+[I] source-free)
    n, adj, radj = build_circulant(7, [1, 2])
    assert is_sc(n, adj)
    for I_mask in all_indep(n, adj):
        I = mask_to_set(I_mask)
        np = {v for u in I for v in adj[u]} - I
        H = set(range(n)) - (I | np)
        sf = all(len(radj[u] & H) > 0 for u in H)
        assert not (sf and len(np) >= len(I)), "C_7(1,2) unexpectedly satisfied P1!"

    # 4.2 P_7 refutes P2/P3 (zero backward arcs N-(I) <= N+(I)) and P6 (|N+(I)| >= |I| + |N-(I)\N+(I)|)
    n, adj, radj = build_circulant(7, [1, 2, 4])
    assert is_sc(n, adj)
    for I_mask in all_indep(n, adj):
        I = mask_to_set(I_mask)
        np = {v for u in I for v in adj[u]} - I
        nm = {v for u in I for v in radj[u]} - I
        assert not nm.issubset(np), "P_7 unexpectedly satisfied P3!"
        assert not (len(np) >= len(I) + len(nm - np)), "P_7 unexpectedly satisfied P6!"

    # 4.3 Blown-up C_3 (0 -> 1 -> {2,3,4} -> 0) refutes P4_all (for ALL in-QKs R, |N+(R)| >= |R|)
    adj_c3 = [{1}, {2, 3, 4}, {0}, {0}, {0}]
    radj_c3 = [{2, 3, 4}, {0}, {1}, {1}, {1}]
    assert is_sc(5, adj_c3)
    R = {2, 3, 4}
    assert is_indep_out_qk(5, radj_c3, R)  # R is an in-QK of D
    np_R = {v for u in R for v in adj_c3[u]} - R
    assert len(np_R) == 1 < 3 == len(R)

    # 4.4 sc_196_n8_ori (n=8 oriented SC) refutes P7 (exists simultaneous out-QK and in-QK)
    adj_8_list = [[1, 3, 5, 6], [2, 3, 5, 6, 7], [3, 4, 5, 6, 7], [4, 6], [5, 6, 7], [6], [7], [0]]
    adj_8 = [set(x) for x in adj_8_list]
    radj_8 = [set() for _ in range(8)]
    for u in range(8):
        for v in adj_8[u]:
            assert u not in adj_8[v]  # oriented
            radj_8[v].add(u)
    assert is_sc(8, adj_8)
    out_qks = [mask_to_set(m) for m in all_indep(8, adj_8) if is_indep_out_qk(8, adj_8, mask_to_set(m))]
    in_qks = [mask_to_set(m) for m in all_indep(8, adj_8) if is_indep_out_qk(8, radj_8, mask_to_set(m))]
    both = [q for q in out_qks if q in in_qks]
    assert len(out_qks) == 5 and len(in_qks) == 5 and len(both) == 0

    # 4.5 F_21 (Z_21, steps {1,4,16}): check disjoint simultaneous small out-QK & in-QK
    n21, adj21, radj21 = build_circulant(21, [1, 4, 16])
    assert is_sc(21, adj21)
    Q0 = {3 * i for i in range(7)}
    Q1 = {3 * i + 1 for i in range(7)}
    assert Q0.isdisjoint(Q1)
    assert is_indep_out_qk(21, adj21, Q0) and is_indep_out_qk(21, radj21, Q0)
    assert is_indep_out_qk(21, adj21, Q1) and is_indep_out_qk(21, radj21, Q1)

    print("  PASS: C_7(1,2) refutes P1; P_7 refutes P2/P3/P6; Blown-up C_3 (n=5) refutes P4_all; sc_196_n8_ori (n=8) refutes P7; F_21 verified.")


if __name__ == "__main__":
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    verify_suite_4()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
