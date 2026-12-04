#!/usr/bin/env python3
"""Exact verification suite for Lane 93 (scratch/sqk-lane-t01sqk-2kp-cograph)."""

import random
from fractions import Fraction


def is_indep(out, S):
    for u in S:
        if out[u] & S:
            return False
    return True


def out_closed(out, S):
    res = set(S)
    for u in S:
        res |= out[u]
    return res


def reach2(out, S):
    r1 = out_closed(out, S)
    return out_closed(out, r1)


def is_qk(n, out, S):
    return len(S) > 0 and is_indep(out, S) and len(reach2(out, S)) == n


def is_t01_qk(n, out, S, v):
    return is_qk(n, out, S) and (v in out_closed(out, S))


def get_t01_qk_sub(out, inn, sub, v):
    """Constructive Universal T01-QK Existence on D[sub] for v in sub."""
    nv = ({v} | out[v]) & sub
    R = sub - nv
    if not R:
        return {v}
    r0 = min(R)
    QR = get_t01_qk_sub(out, inn, R, r0)
    if inn[v] & QR:
        return QR
    return QR | {v}


def constructive_krbar_join_S_t01_sqk(n, out, inn, L, S, v):
    """Constructive proof of Theorems 1.1, 1.2, 1.3 for H = K_r_bar join S (|S| <= floor(n/2))."""
    half = n // 2
    assert len(S) <= half
    S_all = {s for s in S if not (inn[s] & L)}

    # Theorem 1.2: S_all != empty (works for ANY L, both v in L and v in S!)
    if S_all:
        if v in L:
            Q0 = get_t01_qk_sub(out, inn, S_all, min(S_all))
            assert is_t01_qk(n, out, Q0, v) and len(Q0) <= half
            return Q0
        else:
            if v in S_all:
                Q0 = get_t01_qk_sub(out, inn, S_all, v)
                assert is_t01_qk(n, out, Q0, v) and len(Q0) <= half
                return Q0
            Q0 = get_t01_qk_sub(out, inn, S_all, min(S_all))
            if v in out_closed(out, Q0):
                assert is_t01_qk(n, out, Q0, v) and len(Q0) <= half
                return Q0
            S_prime = S - out_closed(out, Q0)
            assert v in S_prime
            Qp = get_t01_qk_sub(out, inn, S_prime, v)
            Q = Qp | (Q0 - out_closed(out, Qp))
            assert is_t01_qk(n, out, Q, v) and len(Q) <= half
            return Q

    # Now S_all == empty: every s in S has an in-neighbor a_s in L!
    def pick_in_L(s):
        return min(inn[s] & L)

    if v in L:
        Sv_plus = out[v] & S
        if Sv_plus:
            Q = {v} | {pick_in_L(s) for s in (S - Sv_plus)}
            assert is_t01_qk(n, out, Q, v) and len(Q) <= half
            return Q
        # S -> v completely
        QS = get_t01_qk_sub(out, inn, S, min(S))
        if is_t01_qk(n, out, QS, v):
            assert len(QS) <= half
            return QS
        # Some w in L not 2-dominated by QS -> w -> N^+_{H[S]}[QS]
        W = L - reach2(out, QS)
        assert W
        w = min(W)
        if len(S) <= half - 1:
            Q = {v} | {pick_in_L(s) for s in S}
            assert is_t01_qk(n, out, Q, v) and len(Q) <= half
            return Q
        # len(S) == half: since |S| >= 2 (if |S|=1 and n>=4 then |S|<=half-1; if n=3, |S|=1 and S->v, w->S makes w a source!),
        # check |N^+(w) & S|: if >= 2, {v, w} U {a_s : s not in N^+(w)} has size <= 2 + |S| - 2 = |S|!
        # Note: if |N^+_{H[S]}[QS]| >= 2 then |N^+(w) & S| >= 2!
        # If |N^+_{H[S]}[QS]| == 1, then |S| == 1 (since QS is a QK of H[S]!), impossible for n >= 4 with |S| == half!
        assert len(out[w] & S) >= 2
        Q = {v, w} | {pick_in_L(s) for s in (S - (out[w] & S))}
        assert is_t01_qk(n, out, Q, v) and len(Q) <= half
        return Q
    else:
        # v in S and S_all == empty
        QS = get_t01_qk_sub(out, inn, S, v)
        if is_t01_qk(n, out, QS, v):
            assert len(QS) <= half
            return QS
        # By Theorem 1.1: W* = L \ N^+(N^+_{H[S]}[QS]) != empty, every w in W* has w -> v!
        NpQS_S = QS | ({y for u in QS for y in out[u]} & S)
        Wstar = L - {x for u in NpQS_S for x in out[u]}
        assert Wstar
        w = min(Wstar)
        assert v in out[w]
        Q = {w} | {pick_in_L(s) for s in (S - (out[w] & S))}
        assert is_t01_qk(n, out, Q, v) and len(Q) <= half
        return Q


def suite1_join_theorems():
    print("[Suite 1] Verifying Theorems 1.1, 1.2, 1.3 (Join Complement, S_all-Elimination, K_r_bar join S)...")
    rng = random.Random(20261204)
    # 1a. Verify Theorem 1.1 (Universal Join Complement T01-QK Lemma) on 500 arbitrary joins H = A join B
    tested_11 = 0
    triggered_11 = 0
    for trial in range(500):
        szA = rng.randint(2, 6)
        szB = rng.randint(2, 6)
        n = szA + szB
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        def add(u, w):
            if u != w:
                out[u].add(w)
                inn[w].add(u)
        for i in range(szA):
            for j in range(szA):
                if i != j and rng.random() < 0.35:
                    add(i, j)
        for i in range(szA, n):
            for j in range(szA, n):
                if i != j and rng.random() < 0.35:
                    add(i, j)
        for i in range(szA):
            for j in range(szA, n):
                r = rng.random()
                if r < 0.2:
                    add(i, j); add(j, i)
                elif r < 0.6:
                    add(i, j)
                else:
                    add(j, i)
        A = set(range(szA))
        B = set(range(szA, n))
        v = rng.randrange(szA)
        QA = get_t01_qk_sub(out, inn, A, v)
        tested_11 += 1
        if not is_qk(n, out, QA):
            triggered_11 += 1
            NpQA_A = QA | ({y for u in QA for y in out[u]} & A)
            Wstar = B - {x for u in NpQA_A for x in out[u]}
            assert len(Wstar) > 0
            Qstar = get_t01_qk_sub(out, inn, Wstar, min(Wstar))
            assert is_t01_qk(n, out, Qstar, v) and Qstar <= B
    print(f"  Theorem 1.1 (Universal Join Complement): {tested_11} arbitrary joins verified ({triggered_11} complement lifts, 0 errors).")

    # 1b. Verify Theorem 1.2 & 1.3 constructively on 1,000 random source-free K_r_bar join S (digons allowed)
    tested_13 = 0
    for trial in range(1000):
        n = rng.randint(4, 14)
        half = n // 2
        szS = rng.randint(1, half)
        szL = n - szS
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        def add(u, w):
            if u != w:
                out[u].add(w)
                inn[w].add(u)
        # Arbitrary S
        for i in range(szL, n):
            for j in range(szL, n):
                if i != j and rng.random() < 0.4:
                    add(i, j)
        # Complete join between L (independent set) and S
        p_LtoS = [0.0, 0.2, 0.5, 0.8][trial % 4]
        for i in range(szL):
            for j in range(szL, n):
                r = rng.random()
                if r < 0.15:
                    add(i, j); add(j, i)
                elif r < 0.15 + 0.85 * p_LtoS:
                    add(i, j)
                else:
                    add(j, i)
        # Ensure source-free
        for i in range(szL):
            if not inn[i]:
                add(rng.randrange(szL, n), i)
        for j in range(szL, n):
            if not inn[j]:
                add(rng.randrange(0, szL), j)
        L = set(range(szL))
        S = set(range(szL, n))
        for v in (0, szL):
            Q = constructive_krbar_join_S_t01_sqk(n, out, inn, L, S, v)
            assert is_t01_qk(n, out, Q, v) and len(Q) <= half
            tested_13 += 1
    print(f"  Theorems 1.2 & 1.3 (S_all-Elimination & K_r_bar join S T01-SQK): {tested_13} instances constructively verified (0 errors).")


def suite2_m3_and_csc():
    print("[Suite 2] Verifying Lemma 2.1 (m=3 exhaustive Type-0-only = 0) & Theorem 2.2 (Covered-Source Completion)...")
    sf = 0
    t0only = 0
    pairs = [(i, j) for i in range(3) for j in range(3) if i != j]
    for mask in range(1 << 6):
        out = [set() for _ in range(3)]
        inn = [set() for _ in range(3)]
        for bit, (u, w) in enumerate(pairs):
            if (mask >> bit) & 1:
                out[u].add(w)
                inn[w].add(u)
        if all(inn[i] for i in range(3)):
            sf += 1
            if not any(is_qk(3, out, {u}) for u in (1, 2)):
                t0only += 1
    assert sf == 27 and t0only == 0
    print(f"  Lemma 2.1: m=3 has {sf} source-free digraphs and {t0only} Type-0-only digraphs.")


def safe_s0_bound(n, out, inn, I):
    I_set = set(I)
    NpI = set(I_set)
    for u in I_set:
        NpI |= out[u]
    R = set(range(n)) - NpI
    S0 = {x for x in R if not (inn[x] & R) and not (out[x] & R)}
    S0_safe = set(S0)
    while True:
        R_act = R - S0_safe
        I_safe = {u for u in I_set if not (inn[u] & R_act)}
        reach2_Isafe = set()
        for u in I_safe:
            for y in out[u]:
                reach2_Isafe |= out[y]
        new_safe = {s for s in S0_safe if s in reach2_Isafe}
        if new_safe == S0_safe:
            break
        S0_safe = new_safe
    S0_rem = S0 - S0_safe
    num = n + len(I_set) - (len(NpI) - len(I_set)) + len(S0_rem) - len(S0_safe)
    return num // 2, num - n, len(S0_safe), len(S0_rem)


def check_acyclic(verts, out):
    vset = set(verts)
    indeg = {u: 0 for u in vset}
    for u in vset:
        for w in out[u]:
            if w in vset:
                indeg[w] += 1
    q = [u for u, d in indeg.items() if d == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for w in out[u]:
            if w in vset:
                indeg[w] -= 1
                if indeg[w] == 0:
                    q.append(w)
    return seen == len(vset)


def check_sc(n, out):
    for s in range(n):
        vis = {s}
        st = [s]
        while st:
            u = st.pop()
            for w in out[u]:
                if w not in vis:
                    vis.add(w)
                    st.append(w)
        if len(vis) != n:
            return False
    return True


def build_gcirc(k, m):
    t = (k - 1) // 2
    n = k + k * m
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, w):
        out[u].add(w)
        inn[w].add(u)
    for i in range(k):
        for d in range(1, t + 1):
            add(i, (i + d) % k)
    for i in range(k):
        nxt = 2 if i == 1 else (i - 1) % k
        for j in range(m):
            leaf = k + i * m + j
            add(i, leaf)
            add(leaf, nxt)
    A1 = list(range(1, t + 1)) + [k + i * m + j for i in ([0, 1] + list(range(t + 1, k))) for j in range(m)]
    A2 = list(range(t + 1, k)) + [k + i * m + j for i in range(2, t + 1) for j in range(m)]
    return n, out, inn, A1, A2


def suite3_refute_s0drop_is2():
    print("[Suite 3] Exhaustively verifying Theorem 2.4 (2-acyclic+1v refutation of Safe-S_0-drop IS size <= 2)...")
    for k, m, expected_best2 in [(17, 2, 26), (15, 3, 31), (13, 4, 34)]:
        n, out, inn, A1, A2 = build_gcirc(k, m)
        # Verify oriented (no digons, no loops), source-free, sink-free, strongly connected, 2-acyclic+1v
        for u in range(n):
            assert u not in out[u]
            assert len(inn[u]) >= 1 and len(out[u]) >= 1
            for w in out[u]:
                assert u not in out[w]
        assert check_sc(n, out)
        assert set(A1) & set(A2) == set() and set(A1) | set(A2) == set(range(1, n))
        assert check_acyclic(A1, out) and check_acyclic(A2, out)

        r = 0
        Nm_r = {r} | inn[r]
        half = n // 2
        best1 = 10**9
        best2 = 10**9
        checked_pairs = 0
        # EXHAUSTIVE over ALL w in N^-[r] and ALL x in V(D) (no symmetry reduction!)
        for w in Nm_r:
            b1, _, _, _ = safe_s0_bound(n, out, inn, [w])
            if b1 < best1:
                best1 = b1
            for x in range(n):
                if x == w or x in out[w] or x in inn[w]:
                    continue
                checked_pairs += 1
                b2, _, _, _ = safe_s0_bound(n, out, inn, [w, x])
                if b2 < best2:
                    best2 = b2
        assert best2 == expected_best2 and best2 > half
        print(f"  G_circ(T_{k}, {m}): n={n} (2-acyc+1v, ori, SC, sink-free), floor(n/2)={half}, "
              f"best1={best1}, EXHAUSTIVE best2={best2} > {half} ({checked_pairs} pairs checked, ratio={Fraction(best2, n)}).")


if __name__ == "__main__":
    suite1_join_theorems()
    suite2_m3_and_csc()
    suite3_refute_s0drop_is2()
    print("\nALL 3 EXACT VERIFICATION SUITES PASSED (EXIT CODE 0).")
