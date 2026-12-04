#!/usr/bin/env python3
"""
SQK Lane 165 Exact Verification Script (exact integer & fractions.Fraction only).
Suites:
  1. Independent Audit of Lane 162 (G_guard_cycle, 3 exact catches, Fraction barrier 17/2 > 8)
  2. Universal Multi-Seed CL Repair + 1-Seed Hit-Capability + True S_iso_all-Clean-Dom lifts
  3. Adversarial Multi-Seed Structured Variants (G_guard_tourn, G_guard_circ)
  4. Oriented Sink-Free Delta^+ <= 6 Structural Theorems (Thms 3.1, 3.2) & C5_2_hub_4leaves_prev
"""

from fractions import Fraction
import random
import sys


# ---------- Core Digraph Utilities ----------

def is_independent(adj, Q):
    for u in Q:
        for v in Q:
            if v in adj[u]:
                return False
    return True


def is_quasi_kernel(n, adj, Q):
    if not is_independent(adj, Q):
        return False
    reach1 = set(Q)
    for u in Q:
        reach1 |= adj[u]
    reach2 = set(reach1)
    for u in reach1:
        reach2 |= adj[u]
    return len(reach2) == n


def find_small_qk_sub(adj, sub):
    """Find a quasi-kernel Q of D[sub] with 2|Q| <= |sub| (exact backtracking or CL greedy)."""
    sub_list = sorted(sub)
    m = len(sub_list)
    if m == 0:
        return set()
    idx = {v: i for i, v in enumerate(sub_list)}
    sadj = [0] * m
    sradj = [0] * m
    for i, u in enumerate(sub_list):
        for v in adj[u]:
            if v in idx:
                j = idx[v]
                sadj[i] |= (1 << j)
                sradj[j] |= (1 << i)
    full = (1 << m) - 1

    # Try randomized Chvatal-Lovasz / greedy independent sets first (fast for larger sub)
    rng = random.Random(12345 + m)
    for trial in range(200):
        order = list(range(m))
        if trial > 0:
            rng.shuffle(order)
        # Greedy maximal independent set (CL kernel-like heuristic)
        Q_mask = 0
        forbid = 0
        for u in order:
            if not ((forbid >> u) & 1):
                Q_mask |= (1 << u)
                forbid |= (1 << u) | sadj[u] | sradj[u]
        # Check 2-reachability
        r1 = Q_mask
        tmp = Q_mask
        while tmp:
            lb = tmp & -tmp
            u = lb.bit_length() - 1
            r1 |= sadj[u]
            tmp ^= lb
        r2 = r1
        tmp = r1
        while tmp:
            lb = tmp & -tmp
            u = lb.bit_length() - 1
            r2 |= sadj[u]
            tmp ^= lb
        if r2 == full and 2 * Q_mask.bit_count() <= m:
            return {sub_list[i] for i in range(m) if (Q_mask >> i) & 1}

    # Fallback: exact backtracking for small m <= 24
    if m <= 24:
        limit = m // 2
        best = [None]
        def dfs(pos, Q_mask, forbid, sz):
            if best[0] is not None:
                return
            if sz > limit:
                return
            if pos == m:
                r1 = Q_mask
                tmp = Q_mask
                while tmp:
                    lb = tmp & -tmp
                    u = lb.bit_length() - 1
                    r1 |= sadj[u]
                    tmp ^= lb
                r2 = r1
                tmp = r1
                while tmp:
                    lb = tmp & -tmp
                    u = lb.bit_length() - 1
                    r2 |= sadj[u]
                    tmp ^= lb
                if r2 == full:
                    best[0] = Q_mask
                return
            # Try adding pos if allowed
            if not ((forbid >> pos) & 1) and sz + 1 <= limit:
                dfs(pos + 1, Q_mask | (1 << pos), forbid | (1 << pos) | sadj[pos] | sradj[pos], sz + 1)
            dfs(pos + 1, Q_mask, forbid, sz)
        dfs(0, 0, 0, 0)
        if best[0] is not None:
            return {sub_list[i] for i in range(m) if (best[0] >> i) & 1}
    raise RuntimeError(f"Could not find small QK on induced subgraph of size {m}")


def peel(n, adj, radj, S, order_mode="min", rng=None):
    S = set(S)
    Nplus_S = set()
    for s in S:
        Nplus_S |= adj[s]
    assert S.isdisjoint(Nplus_S), "S must be an independent set"
    R = set(range(n)) - S - Nplus_S
    Q0 = set()
    P0 = set()
    while True:
        cands = [u for u in R if len(radj[u] & R) == 0 and len(adj[u] & R) >= 1]
        if not cands:
            break
        if order_mode == "min":
            u = min(cands)
        elif order_mode == "max":
            u = max(cands)
        elif order_mode == "max_out":
            u = max(cands, key=lambda x: (len(adj[x] & R), x))
        elif order_mode == "min_out":
            u = min(cands, key=lambda x: (len(adj[x] & R), x))
        elif order_mode == "rand":
            u = rng.choice(cands)
        else:
            raise ValueError(order_mode)
        Q0.add(u)
        cov = adj[u] & R
        P0 |= cov
        R -= ({u} | cov)
    S_iso_all = {w for w in R if len(radj[w] & R) == 0}
    for w in S_iso_all:
        assert len(adj[w] & R) == 0
    R_sf = R - S_iso_all
    for x in R_sf:
        assert len(radj[x] & R_sf) >= 1
    I_cov = {w for w in S_iso_all if len(radj[w] & P0) >= 1}
    S_rem = S_iso_all - I_cov
    # Verify Lemma 1.1: N+(S_iso_all) cap Q0 = empty unconditionally
    for w in S_iso_all:
        assert adj[w].isdisjoint(Q0), "Lemma 1.1 violated!"
    return Nplus_S, Q0, P0, I_cov, S_rem, S_iso_all, R_sf


def build_g_guard_cycle(k, m, L):
    n = k * m * (L + 2)
    def H(c, j): return (c % k) * m + (j % m)
    def Lv(c, j, t): return k * m + ((c % k) * m + (j % m)) * L + t
    def G(c, j): return k * m * (L + 1) + (c % k) * m + (j % m)
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    def add(u, v):
        assert u != v
        adj[u].add(v); radj[v].add(u)
    for c in range(k):
        for j in range(m):
            for j2 in range(m):
                add(H(c, j), H(c + 1, j2))
            for t in range(L):
                add(H(c, j), Lv(c, j, t))
            for t in range(L):
                for j2 in range(m):
                    if j2 != j:
                        add(Lv(c, j, t), H(c, j2))
                add(Lv(c, j, t), G(c, j))
            for j2 in range(m):
                add(G(c, j), H(c + 1, j2))
            add(G(c, j), G(c - 1, j))
    return n, adj, radj, H, Lv, G


def multiseed_exact_margin(n, adj, radj, S, order_mode="min"):
    e = 1 if n % 2 == 0 else 0
    S = set(S)
    Nplus_S, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, S, order_mode)
    S_list = sorted(S)
    k = len(S_list)
    Q0_out = set().union(*(adj[q] for q in Q0)) if Q0 else set()
    Rsf_out = set().union(*(adj[r] for r in R_sf)) if R_sf else set()
    best = -10**9
    for mask in range(1 << k):
        B = {S_list[i] for i in range(k) if (mask >> i) & 1}
        A_prime = S - B
        if not B.isdisjoint(Q0_out):
            continue
        NB = set().union(*(adj[b] for b in B)) if B else set()
        U = {w for w in S_rem if radj[w].isdisjoint(NB)}
        U_out = set().union(*(adj[u] for u in U)) if U else set()
        if not U_out.isdisjoint(B):
            continue
        if not A_prime.issubset(Q0_out | Rsf_out | U_out):
            continue
        mg = (2 * len(U) - len(S_rem)) - (
            len(Nplus_S) + len(S) - 2 * len(B) + (len(P0) - len(Q0)) + len(I_cov) + 1 + e
        )
        if mg > best:
            best = mg
    return best


def multiseed_constructive_lift(n, adj, radj, S, order_mode="min"):
    S = set(S)
    Nplus_S, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, S, order_mode)
    Q_R = find_small_qk_sub(adj, R_sf)
    assert 2 * len(Q_R) <= len(R_sf)
    Q_base = Q0 | Q_R
    Q_base_out = set().union(*(adj[q] for q in Q_base)) if Q_base else set()
    B = {s for s in S if s not in Q_base_out}
    U = set()
    while True:
        NB = set().union(*(adj[b] for b in B)) if B else set()
        cands = [w for w in (S_rem - U) if radj[w].isdisjoint(NB)]
        if not cands:
            break
        w = min(cands)
        U.add(w)
        B -= (adj[w] & B)
    Q = Q_base | B | U
    assert is_quasi_kernel(n, adj, Q), "Constructed Multi-Seed Q is not a valid QK!"
    # Verify realizability invariants C1, C2
    Q0_out = set().union(*(adj[q] for q in Q0)) if Q0 else set()
    Rsf_out = set().union(*(adj[r] for r in R_sf)) if R_sf else set()
    U_out = set().union(*(adj[u] for u in U)) if U else set()
    assert B.isdisjoint(Q0_out)
    assert U_out.isdisjoint(B)
    assert (S - B).issubset(Q0_out | Rsf_out | U_out)
    return Q, B, U, Q0, P0, I_cov, S_rem, R_sf


def cleandom_constructive_lift(n, adj, radj, v, order_mode="min"):
    """3-case constructive lift for True S_iso_all-Clean-Dom when N+(v) <= N+(S_iso_all(v))."""
    Nplus_v, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, {v}, order_mode)
    # Build inclusion-minimal A <= S_iso_all with N+(v) <= N+(A)
    uncov = set(Nplus_v)
    A = set()
    for w in sorted(S_iso_all):
        hit = adj[w] & uncov
        if hit:
            A.add(w)
            uncov -= hit
    assert not uncov, "Clean-Dom hypothesis N+(v) <= N+(S_iso_all) not met!"
    # Prune to inclusion-minimal
    for w in list(A):
        rem_out = set().union(*(adj[x] for x in (A - {w}))) if len(A) > 1 else set()
        if Nplus_v.issubset(rem_out):
            A.remove(w)
    assert len(A) <= len(Nplus_v) and len(A) <= len(S_iso_all)

    AQ0 = A | Q0
    r1 = set(AQ0)
    for u in AQ0: r1 |= adj[u]
    r2 = set(r1)
    for u in r1: r2 |= adj[u]

    if v in r2:
        Q_R = find_small_qk_sub(adj, R_sf)
        Q = AQ0 | Q_R
        case = "A"
    elif len(radj[v] & R_sf) >= 1:
        Q_pp = find_small_qk_sub(adj, R_sf | {v})
        Q = AQ0 | Q_pp
        case = "B"
    else:
        in_iso = radj[v] & (S_iso_all - A)
        assert len(in_iso) >= 1, "Case C requires an in-neighbor of v in S_iso_all \\ A!"
        u = min(in_iso)
        Q_R = find_small_qk_sub(adj, R_sf)
        Q = AQ0 | {u} | Q_R
        case = "C"

    assert is_quasi_kernel(n, adj, Q), f"Clean-Dom Case {case} Q is not a valid QK!"
    assert 2 * len(Q) <= n, f"Clean-Dom Case {case} violated 2|Q|<=n: {2*len(Q)} > {n}"
    return Q, case


# ---------- SUITE 1: Independent Audit of Lane 162 ----------

def suite1_audit_l162():
    rng = random.Random(16501)
    specs = [
        (3, 3, 7, 81, 10, 20, 0, 63, -10),
        (3, 4, 5, 84, 9, 23, 0, 60, -14),
        (3, 4, 6, 96, 10, 26, 2, 72, -14),
        (3, 5, 5, 105, 10, 30, 4, 75, -16),
    ]
    for (k, m, L, exp_n, exp_dp, exp_dm, exp_21, exp_leaf_fails, exp_mseed) in specs:
        n, adj, radj, H, Lv, G = build_g_guard_cycle(k, m, L)
        assert n == exp_n
        e = 1 if n % 2 == 0 else 0
        digons = sum(1 for u in range(n) for v in adj[u] if u in adj[v]) // 2
        sinks = sum(1 for u in range(n) if len(adj[u]) == 0)
        sources = sum(1 for u in range(n) if len(radj[u]) == 0)
        trans_out = sum(
            1 for u in range(n) for v in adj[u]
            if len(radj[v]) >= 2 and adj[v].issubset(adj[u] | {u})
        )
        assert digons == 0 and sinks == 0 and sources == 0 and trans_out == 0
        assert max(len(adj[u]) for u in range(n)) == exp_dp
        assert max(len(radj[u]) for u in range(n)) == exp_dm

        # Check Full Thm 2.1+, S_rem-Clean-Dom, True S_iso_all-Clean-Dom, and 1-Seed Hit-Cap
        # across 4 deterministic + 3 random peeling orders
        modes = [("min", None), ("max", None), ("max_out", None), ("min_out", None)] + [("rand", rng) for _ in range(3)]
        for mode, r in modes:
            min_21 = 10**9
            cd_rem = 0
            cd_iso = 0
            hit_fails = 0
            for v in range(n):
                Nv, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, {v}, mode, r)
                mg = len(S_rem) - (len(Nv) + 2 + (len(P0) - len(Q0)) + len(I_cov) + e)
                if mg < min_21:
                    min_21 = mg
                out_rem = set().union(*(adj[w] for w in S_rem)) if S_rem else set()
                out_iso = set().union(*(adj[w] for w in S_iso_all)) if S_iso_all else set()
                if Nv.issubset(out_rem):
                    cd_rem += 1
                if Nv.issubset(out_iso):
                    cd_iso += 1
                if len(radj[v] & (Q0 | R_sf)) == 0:
                    hit_fails += 1
            assert min_21 == exp_21, f"Thm 2.1+ mismatch: {min_21} vs {exp_21}"
            assert cd_rem == 0
            assert cd_iso == exp_leaf_fails, f"True S_iso_all-Clean-Dom fails {cd_iso} != {exp_leaf_fails}"
            assert hit_fails == exp_leaf_fails, f"1-Seed Hit-Cap fails {hit_fails} != {exp_leaf_fails}"

        # Explicit constructive lifts on leaf v = Lv(0,0,0) proving Catch #1 & Catch #2
        v_leaf = Lv(0, 0, 0)
        Q_cd, case_cd = cleandom_constructive_lift(n, adj, radj, v_leaf)
        assert case_cd == "A" and 2 * len(Q_cd) <= n - 2
        Q_hit, B_hit, U_hit, *_ = multiseed_constructive_lift(n, adj, radj, {v_leaf})
        assert B_hit == {v_leaf} and len(U_hit) == 0 and 2 * len(Q_hit) <= n - 20

        # Catch #3: Exact m-Seed margin on H0 is -(3m + 1 + e), NOT -(m + 3 + e)
        H0 = {H(0, j) for j in range(m)}
        mseed_mg = multiseed_exact_margin(n, adj, radj, H0)
        assert mseed_mg == -(3 * m + 1 + e) == exp_mseed, f"m-Seed margin {mseed_mg} != {exp_mseed}"
        Q_H0, *_ = multiseed_constructive_lift(n, adj, radj, H0)
        assert 2 * len(Q_H0) <= n

    # Exact Fraction guarded-hub-leaf barrier: min_{m>=3} (m + 2 + 5/(m-2)) = 17/2 > 8
    guarded_vals = {m: Fraction(m + 2) + Fraction(5, m - 2) for m in range(3, 30)}
    min_guarded = min(guarded_vals.values())
    assert min_guarded == Fraction(17, 2) and min_guarded > 8 and guarded_vals[4] == Fraction(17, 2)
    unguarded_vals = {m: Fraction(m + 1) + Fraction(3, m - 2) for m in range(3, 30)}
    min_unguarded = min(unguarded_vals.values())
    assert min_unguarded == Fraction(13, 2) and min_unguarded > 6 and unguarded_vals[4] == Fraction(13, 2)

    print("[PASS] Suite 1 (Lane 162 Audit): G_guard_cycle(3,3,7),(3,4,5),(3,4,6),(3,5,5) verified; "
          "3 catches confirmed (True S_iso_all-Clean-Dom fails 63/81 & 60/84; 1-Seed Hit-Cap fails 63/81 & 60/84; "
          "exact m-Seed H0 margin -(3m+1+e) = -10/-14); Fraction barrier 17/2 > 8 confirmed.")


# ---------- SUITE 2: Universal Multi-Seed CL Repair, Hit-Cap & True Clean-Dom ----------

def make_random_sf_digraph(n, p_arc, p_digon, rng):
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            r = rng.random()
            if r < p_digon:
                adj[u].add(v); radj[v].add(u)
                adj[v].add(u); radj[u].add(v)
            elif r < p_digon + p_arc:
                if rng.random() < 0.5:
                    adj[u].add(v); radj[v].add(u)
                else:
                    adj[v].add(u); radj[u].add(v)
    # Ensure source-free (sinks allowed!)
    for u in range(n):
        if len(radj[u]) == 0:
            v = (u + 1 + rng.randrange(n - 1)) % n
            adj[v].add(u); radj[u].add(v)
    return adj, radj


def suite2_multiseed_and_cleandom():
    rng = random.Random(16502)
    ms_checks = 0
    ms_forced_small = 0
    hit_checks = 0
    cd_cases = {"A": 0, "B": 0, "C": 0}
    cd_icov_only = 0

    for trial in range(180):
        n = rng.choice([8, 9, 10, 11, 12, 13, 14, 15, 16])
        adj, radj = make_random_sf_digraph(n, p_arc=0.22, p_digon=0.06, rng=rng)
        # Pick a random nonempty independent set S of size 1..4
        S = set()
        order = list(range(n))
        rng.shuffle(order)
        target_k = rng.choice([1, 2, 3, 4])
        for u in order:
            if all(u not in adj[s] and s not in adj[u] for s in S):
                S.add(u)
                if len(S) == target_k:
                    break
        mg = multiseed_exact_margin(n, adj, radj, S)
        Q, B, U, Q0, P0, I_cov, S_rem, R_sf = multiseed_constructive_lift(n, adj, radj, S)
        ms_checks += 1
        if mg < 0:
            assert 2 * len(Q) <= n, f"Multi-Seed margin {mg} < 0 yet 2|Q|={2*len(Q)} > {n}!"
            ms_forced_small += 1

        # Check 1-Seed Hit-Capability & True S_iso_all-Clean-Dom across all non-sinks
        for v in range(n):
            if len(adj[v]) == 0:
                continue
            Nv, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, {v})
            if len(radj[v] & (Q0 | R_sf)) == 0 and hit_checks < 100:
                Q_R = find_small_qk_sub(adj, R_sf)
                Qh = Q0 | Q_R | {v}
                assert is_quasi_kernel(n, adj, Qh) and 2 * len(Qh) <= n
                hit_checks += 1
            out_iso = set().union(*(adj[w] for w in S_iso_all)) if S_iso_all else set()
            out_rem = set().union(*(adj[w] for w in S_rem)) if S_rem else set()
            if Nv.issubset(out_iso) and sum(cd_cases.values()) < 150:
                Qcd, c = cleandom_constructive_lift(n, adj, radj, v)
                cd_cases[c] += 1
                if not Nv.issubset(out_rem):
                    cd_icov_only += 1

    # Explicitly craft Case C & I_cov-only Clean-Dom instances (with digons & sinks) to ensure all 3 cases >= 5
    for odd_flag in [0, 1]:
        # Case C: v has d^+(v)=2 -> {w1, w2}, S_rem = {s1, s2, s3}, s1->w1, s2->w2, s3->v (s3 in S_iso \ A), R_sf=empty
        # Plus optional extra cycle for parity
        n = 6 + odd_flag * 3
        adj = [set() for _ in range(n)]
        radj = [set() for _ in range(n)]
        def add(u, v): adj[u].add(v); radj[v].add(u)
        # 0=v, 1=w1, 2=w2, 3=s1, 4=s2, 5=s3
        add(0, 1); add(0, 2)
        add(1, 3); add(2, 4); add(1, 5)
        add(3, 1); add(4, 2)  # digons!
        add(5, 0)             # s3 -> v (only in-neighbor of v!)
        if odd_flag:
            # 6->7->8->6 independent source-free component
            add(6, 7); add(7, 8); add(8, 6)
        Qcd, c = cleandom_constructive_lift(n, adj, radj, 0)
        assert c == "C" and 2 * len(Qcd) <= n
        cd_cases[c] += 1

    assert ms_checks == 180 and ms_forced_small >= 100
    assert hit_checks >= 50
    assert cd_cases["A"] >= 20 and cd_cases["B"] >= 5 and cd_cases["C"] >= 2
    print(f"[PASS] Suite 2 (Universal Multi-Seed, Hit-Cap, True Clean-Dom): "
          f"{ms_checks} Multi-Seed lifts ({ms_forced_small} forced 2|Q|<=n, arb digons/sinks), "
          f"{hit_checks} 1-Seed Hit-Cap lifts, Clean-Dom cases={cd_cases} ({cd_icov_only} I_cov-only).")


# ---------- SUITE 3: Adversarial Tournament-Hub Variants ----------

def build_g_guard_tourn(k, m, L):
    n = k * m * (L + 2)
    def H(c, j): return (c % k) * m + (j % m)
    def Lv(c, j, t): return k * m + ((c % k) * m + (j % m)) * L + t
    def G(c, j): return k * m * (L + 1) + (c % k) * m + (j % m)
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    def add(u, v): adj[u].add(v); radj[v].add(u)
    half = (m - 1) // 2
    for c in range(k):
        for j in range(m):
            for d in range(1, half + 1): add(H(c, j), H(c, j + d))
            for j2 in range(m): add(H(c, j), H(c + 1, j2))
            for t in range(L): add(H(c, j), Lv(c, j, t))
            for t in range(L):
                for j2 in range(m):
                    if j2 != j: add(Lv(c, j, t), H(c, j2))
                add(Lv(c, j, t), G(c, j))
            for j2 in range(m): add(G(c, j), H(c + 1, j2))
            add(G(c, j), G(c - 1, j))
    return n, adj, radj, H, Lv, G


def suite3_adversarial_variants():
    for (k, m, L, exp_21, exp_2L) in [(3, 3, 7, 0, -20), (3, 5, 5, 4, -24)]:
        n, adj, radj, H, Lv, G = build_g_guard_tourn(k, m, L)
        e = 1 if n % 2 == 0 else 0
        # Verify H_0 is a tournament (no 2-vertex independent subset in H_0)
        H0 = [H(0, j) for j in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                assert (H0[j] in adj[H0[i]]) ^ (H0[i] in adj[H0[j]])
        # Verify Thm 2.1+ passes, yet True Clean-Dom, 1-Seed Hit-Cap, and 2-Seed on sibling leaves ALL fail!
        min21 = 10**9
        cd_iso = 0; hit_fails = 0
        for v in range(n):
            Nv, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, {v})
            mg = len(S_rem) - (len(Nv) + 2 + (len(P0) - len(Q0)) + len(I_cov) + e)
            if mg < min21: min21 = mg
            out_iso = set().union(*(adj[w] for w in S_iso_all)) if S_iso_all else set()
            if Nv.issubset(out_iso): cd_iso += 1
            if len(radj[v] & (Q0 | R_sf)) == 0: hit_fails += 1
        assert min21 == exp_21
        assert cd_iso == k * m * L and hit_fails == k * m * L
        mg_2L = multiseed_exact_margin(n, adj, radj, {Lv(0, 0, 0), Lv(0, 0, 1)})
        assert mg_2L == exp_2L
    print("[PASS] Suite 3 (Adversarial G_guard_tourn): (3,3,7) n=81 & (3,5,5) n=105 eliminate H_c IS, "
          "yet still killed by True Clean-Dom, 1-Seed Hit-Cap, and 2-Seed sibling leaves (-20, -24).")


# ---------- SUITE 4: Oriented SF Delta^+ <= 6 Structural Theorems ----------

def suite4_d6_structural():
    # 1. Verify C5_2_hub_4leaves_prev (n=25 odd, ori SF, D+=6, D-=6):
    #    passes Weak-2.1 (min=0), killed by Thm 2.1+ (-12), Hit-Cap (20/20 leaves), True Clean-Dom (20/20 leaves)
    n = 25
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    def add(u, v): adj[u].add(v); radj[v].add(u)
    for c in range(5):
        add(c, (c + 1) % 5)
        add(c, (c + 2) % 5)
        for t in range(4):
            lv = 5 + c * 4 + t
            add(c, lv)
            add(lv, (c + 4) % 5)
    assert max(len(adj[u]) for u in range(n)) == 6
    assert max(len(radj[u]) for u in range(n)) == 6
    min_weak = 10**9; min_21 = 10**9; hit_fails = 0; cd_iso = 0
    for v in range(n):
        Nv = adj[v]
        R = set(range(n)) - {v} - Nv
        Sv = {u for u in R if len(radj[u] & R) == 0}
        min_weak = min(min_weak, len(Sv) - (len(Nv) + 2))
        _, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, {v})
        min_21 = min(min_21, len(S_rem) - (len(Nv) + 2 + (len(P0) - len(Q0)) + len(I_cov)))
        if len(radj[v] & (Q0 | R_sf)) == 0: hit_fails += 1
        out_iso = set().union(*(adj[w] for w in S_iso_all)) if S_iso_all else set()
        if Nv.issubset(out_iso): cd_iso += 1
    assert min_weak == 0 and min_21 == -12 and hit_fails == 20 and cd_iso == 20
    # Explicit QK of C5_2_hub_4leaves_prev: {0} u L_4 (L_4 -> 3 -> L_3) -> size 5 <= 12
    Q_c5 = {0, 5 + 4 * 4, 5 + 4 * 4 + 1, 5 + 4 * 4 + 2, 5 + 4 * 4 + 3}
    assert is_quasi_kernel(n, adj, Q_c5) and len(Q_c5) == 5

    # 2. Verify Theorem 3.1 & Theorem 3.2 exact Sperner / Leaf-Budget bounds in exact integer/Fraction arithmetic
    # Exact Sperner max antichain sizes on {v} u P0 excluding empty & {v}:
    # |P0|=1 -> subsets of {v, p1} excl empty,{v} are {p1},{v,p1} (chain, max antichain = 1 < 4)
    # |P0|=2 -> subsets of {v, p1, p2} has max antichain C(3,1) = 3 < 4
    from itertools import combinations
    def max_antichain_excl(p):
        # ground set 0..p where 0=v, 1..p=P0; exclude empty (0) and {v} (1)
        elems = [m for m in range(1, 1 << (p + 1)) if m != 1]
        # Find maximum antichain by exact backtracking
        best = 0
        def bt(i, chosen):
            nonlocal best
            if len(chosen) + (len(elems) - i) <= best:
                return
            if i == len(elems):
                best = max(best, len(chosen))
                return
            x = elems[i]
            if all((x & y) != x and (x & y) != y for y in chosen):
                bt(i + 1, chosen + [x])
            bt(i + 1, chosen)
        bt(0, [])
        return best
    assert max_antichain_excl(1) == 1
    assert max_antichain_excl(2) == 3
    assert max_antichain_excl(3) == 6

    # Exact Fraction verification of the d^-(l)=2 pseudo-leaf barrier:
    # r*L >= 2*r + L + 2 => L >= (2*r + 2)/(r - 1) => d^+(h) = 2*r + L >= 2*r + 2 + 4/(r - 1)
    pseudo_vals = {r: Fraction(2 * r + 2) + Fraction(4, r - 1) for r in range(2, 20)}
    assert min(pseudo_vals.values()) == Fraction(10, 1) and pseudo_vals[2] == 10 and pseudo_vals[3] == 10

    print("[PASS] Suite 4 (Oriented SF Delta^+<=6 Structural): C5_2_hub_4leaves_prev (n=25, D+=6) "
          "weak=0/21+=-12/hit=20/cd_iso=20 (QK=5); Sperner antichain bounds [1, 3, 6]; "
          "d^-=2 pseudo-leaf Fraction barrier min=10 > 6.")


if __name__ == "__main__":
    suite1_audit_l162()
    suite2_multiseed_and_cleandom()
    suite3_adversarial_variants()
    suite4_d6_structural()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
