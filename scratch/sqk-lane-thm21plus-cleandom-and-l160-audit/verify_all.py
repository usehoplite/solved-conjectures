#!/usr/bin/env python3
"""
SQK Lane 162 Exact Verification Suite (verify_all.py)
Exact integer and fractions.Fraction checks only; must exit 0.

Suites:
  1. Lane 160 Audit — Theorem 2.A (Even-n N^+(s) <= N^-(N^-(s)) Min-CE Closure + digon sharpening)
  2. Lane 160 Audit — Theorem 3.2 (3-OKP Case-H3 Arbitrary-I_H Closure)
  3. Lane 160 Audit — Refutation Families G3_ori_sf(m) (3-Acyclic 6-perm Min-Prune) & SF_ORI_H1b(k,k)
  4. Target 2 Breakthrough — G_guard_cycle(k,m,L) Passing BOTH Thm 2.1+ AND Clean-Dom (+ 2-Seed, U+, Thm 2.A)
  5. Target 2 Theory — Exact Fraction Barrier (17/2 > 8 => Delta+ >= 9) & Thm 2.1+ / Clean-Dom Constructive Lifts
"""

import itertools
import random
from fractions import Fraction


def is_independent(Q, out):
    return all(v not in out[u] for u in Q for v in Q)


def reach2(Q, out):
    r1 = set(Q)
    for u in Q:
        r1 |= out[u]
    r2 = set(r1)
    for u in r1:
        r2 |= out[u]
    return r2


def is_qk(Q, n, out):
    return is_independent(Q, out) and len(reach2(Q, out)) == n


def find_small_qk_exact(verts, out):
    """Exact small QK finder on an induced subgraph D[verts] via greedy + DFS fallback."""
    vlist = sorted(verts)
    m = len(vlist)
    if m == 0:
        return set()
    limit = m // 2
    sub_out = {u: (out[u] & verts) for u in vlist}
    for start in vlist:
        Q = {start}
        rem = set(vlist) - reach2(Q, sub_out)
        while rem:
            cand = None
            for u in sorted(rem):
                if all(u not in sub_out[q] and q not in sub_out[u] for q in Q):
                    cand = u
                    break
            if cand is None:
                break
            Q.add(cand)
            rem = set(vlist) - reach2(Q, sub_out)
        if not rem and len(Q) <= limit:
            return Q
    best = [None]
    def dfs(idx, Q, blocked):
        if best[0] is not None or len(Q) > limit:
            return
        if len(reach2(Q, sub_out)) == m:
            best[0] = set(Q)
            return
        if len(Q) == limit:
            return
        for i in range(idx, m):
            u = vlist[i]
            if u in blocked:
                continue
            nb = blocked | {u} | sub_out[u] | {w for w in vlist if u in sub_out[w]}
            Q.add(u)
            dfs(i + 1, Q, nb)
            Q.remove(u)
            if best[0] is not None:
                return
    dfs(0, set(), set())
    assert best[0] is not None, f"Failed to find small QK on m={m}"
    return best[0]


# ============================================================================
# SUITE 1: LANE 160 AUDIT — THEOREM 2.A
# ============================================================================
def suite1_thm2A():
    rng = random.Random(16201)
    lifts_ok = 0
    digon_sharp_ok = 0
    for trial in range(60):
        n = rng.choice([6, 8, 10, 12])
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        def add(u, v):
            if u != v:
                out[u].add(v); inn[v].add(u)
        for u in range(1, n):
            p = rng.choice([w for w in range(1, n) if w != u])
            add(p, u)
        for u in range(1, n):
            for v in range(1, n):
                if u != v and rng.random() < 0.25:
                    add(u, v)
        W = set(rng.sample(range(1, n), rng.randint(1, 3)))
        for w in W:
            add(w, 0)
        n2m = set()
        for w in W:
            n2m |= (inn[w] - {0})
        if trial < 45:
            cands = list(n2m)
            for u in cands:
                if rng.random() < 0.6:
                    add(0, u)
        else:
            cands = list(W | n2m)
            for u in cands:
                if rng.random() < 0.6:
                    add(0, u)
            digon_sharp_ok += 1
        assert all(len(inn[u]) >= 1 for u in range(n))
        assert all(len(inn[u] - {0}) >= 1 for u in range(1, n))
        Qp = find_small_qk_exact(set(range(1, n)), out)
        assert len(Qp) <= (n - 1) // 2
        Q = Qp if (0 in reach2(Qp, out)) else (Qp | {0})
        assert is_qk(Q, n, out), "Thm 2.A lift failed validity!"
        assert len(Q) <= n // 2, f"Thm 2.A lift exceeded n/2: {len(Q)} > {n//2}"
        lifts_ok += 1

    for k in range(2, 10):
        assert (2 * k - 1) // 2 + 1 == k
        assert (2 * k) // 2 + 1 == k + 1 > (2 * k + 1) // 2

    print(f"[PASS] Suite 1 (Lane 160 Audit — Thm 2.A): {lifts_ok}/60 constructive lifts (incl. {digon_sharp_ok} digon-sharpened N^+(s)<=N^-(s)uN^-(N^-(s))) all valid with |Q|<=n/2.")


# ============================================================================
# SUITE 2: LANE 160 AUDIT — THEOREM 3.2 (3-OKP CASE-H3 ARBITRARY-I_H)
# ============================================================================
def suite2_thm32():
    rng = random.Random(16202)
    verified = 0
    for trial in range(100):
        k_IH = rng.randint(1, 3)
        k_BH = k_IH + rng.randint(0, 3)
        k_Siso = rng.randint(1, 4)
        k_Rsf = rng.choice([4, 6])
        k_A3 = rng.randint(2, 4)
        n = k_IH + k_BH + k_Siso + k_Rsf + k_A3

        IH = list(range(0, k_IH))
        BH = list(range(k_IH, k_IH + k_BH))
        Siso = list(range(k_IH + k_BH, k_IH + k_BH + k_Siso))
        Rsf = list(range(k_IH + k_BH + k_Siso, k_IH + k_BH + k_Siso + k_Rsf))
        A3 = list(range(k_IH + k_BH + k_Siso + k_Rsf, n))

        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        def add(u, v):
            if u != v:
                out[u].add(v); inn[v].add(u)

        for idx_a, a in enumerate(IH):
            add(a, BH[idx_a])
        for b in BH:
            if not (inn[b] & set(IH)):
                add(rng.choice(IH), b)
        for a in IH:
            for b in BH:
                if rng.random() < 0.35:
                    add(a, b)
        for b1 in BH:
            for b2 in BH:
                if b1 != b2 and rng.random() < 0.25:
                    add(b1, b2)
            for r in Rsf:
                if rng.random() < 0.2:
                    add(b1, r)
        for i in range(k_Rsf):
            add(Rsf[i], Rsf[(i + 1) % k_Rsf])
        for i in range(k_A3):
            for j in range(i + 1, k_A3):
                if rng.random() < 0.4:
                    add(A3[i], A3[j])
        Q1 = set(Rsf[0::2])
        Q2 = set(Rsf[1::2])
        for u in A3:
            if rng.random() < 0.5:
                add(rng.choice(list(Q1)), u)
            else:
                add(rng.choice(list(Q2)), u)
        def build_C(Qi):
            r2 = reach2(Qi, {u: out[u] & (set(Rsf) | set(A3)) for u in range(n)})
            uncov = set(A3) - r2
            Ti = set()
            rem = set(uncov)
            while rem:
                srcs = [u for u in rem if not (inn[u] & rem)]
                q = min(srcs)
                Ti.add(q)
                rem -= ({q} | (out[q] & rem))
            return Qi | Ti, Ti
        C1, T1 = build_C(Q1)
        C2, T2 = build_C(Q2)
        for u in list(T1 & T2):
            add(rng.choice(list(Q1)), u)
        C1, T1 = build_C(Q1)
        C2, T2 = build_C(Q2)
        assert not (C1 & C2)

        T_union = list(T1 | T2)
        for a in IH:
            if T_union and rng.random() < 0.6:
                add(rng.choice(T_union), a)
            non_T = list(set(A3) - (T1 | T2))
            if not inn[a]:
                add(rng.choice(non_T if non_T else A3), a)
        for a in IH:
            hits = inn[a] & (T1 | T2)
            while len(hits) > 1:
                u = hits.pop()
                out[u].remove(a); inn[a].remove(u)
        for s in Siso:
            if rng.random() < 0.5:
                add(rng.choice(BH), s)
            else:
                add(rng.choice(A3), s)
            if rng.random() < 0.3:
                add(s, rng.choice(BH))
        for a in IH:
            if not inn[a]:
                cands = list(set(A3) - (T1 | T2)) or list(T1 | T2)
                add(rng.choice(cands), a)
        assert all(len(inn[u]) >= 1 for u in range(n))
        assert all(len(inn[a] & (T1 | T2)) <= 1 for a in IH)

        R1 = {a for a in IH if inn[a] & T1}
        R2 = {a for a in IH if inn[a] & T2}
        assert not (R1 & R2)

        base1 = (set(IH) - R1) | C1
        base2 = (set(IH) - R2) | C2
        U1 = set(Siso) - reach2(base1, out)
        U2 = set(Siso) - reach2(base2, out)
        K1 = base1 | U1
        K2 = base2 | U2

        assert is_qk(K1, n, out) and is_qk(K2, n, out)
        surplus_H = len(BH) - len(IH)
        assert len(K1) + len(K2) <= n - surplus_H - len(R1) - len(R2) <= n
        assert min(len(K1), len(K2)) <= n // 2
        verified += 1

    print(f"[PASS] Suite 2 (Lane 160 Audit — Thm 3.2 3-OKP Case-H3 Arbitrary-I_H): {verified}/100 verified with |K1|+|K2| <= n - surplus_H - |R1| - |R2| <= n.")


# ============================================================================
# SUITE 3: LANE 160 AUDIT — G3_ori_sf(m) & SF_ORI_H1b(k, k)
# ============================================================================
def build_G3_ori_sf(m):
    """C_3-symmetric oriented sink-free 3-acyclic family of order n = 3m + 12."""
    n = 3 * (m + 4)
    A = [set() for _ in range(3)]
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, v):
        if v not in out[u]:
            assert u != v and u not in out[v]
            out[u].add(v); inn[v].add(u)
    def B(i): return 4 * (i % 3)
    def C(i): return 4 * (i % 3) + 1
    def D(i): return 4 * (i % 3) + 2
    def R(i): return 4 * (i % 3) + 3
    def U(i): return list(range(12 + (i % 3) * m, 12 + ((i % 3) + 1) * m))
    for i in range(3):
        A[i] = {B(i), C(i), D(i), R(i)} | set(U(i))
        add(B(i), C(i)); add(B(i), D(i))
        add(C(i), R(i)); add(D(i), R(i))
        for u in U(i): add(R(i), u)
        add(B(i), C(i+1)); add(B(i), D(i+1))
        add(C(i), B(i+1)); add(C(i), C(i+1)); add(C(i), D(i+1)); add(C(i), R(i+1))
        add(D(i), C(i+1)); add(D(i), D(i+1)); add(D(i), R(i+1))
        add(R(i), B(i+1))
        for u in U(i): add(u, D(i+1))
    return n, A, out, inn


def k3_qk_peel_and_minprune(n, A, out, inn, perm):
    """Iterative K3-peeling (greedy QK per acyclic class) + full inclusion-minimal pruning."""
    rem = set(range(n))
    Q = set()
    for ci in perm:
        sub = A[ci] & rem
        K = set()
        srem = set(sub)
        while srem:
            srcs = [u for u in srem if not (inn[u] & srem)]
            q = min(srcs)
            K.add(q)
            sub_out_q = out[q] & srem
            r2_q = {q} | sub_out_q
            for w in sub_out_q:
                r2_q |= (out[w] & srem)
            srem -= r2_q
        Q |= K
        rem -= reach2(K, out)
    assert is_qk(Q, n, out)
    Qp = set(Q)
    changed = True
    while changed:
        changed = False
        for u in sorted(Qp):
            if is_qk(Qp - {u}, n, out):
                Qp.remove(u); changed = True; break
    return len(Q), len(Qp)


def build_SF_ORI_H1b(k):
    """Sink-free strictly oriented Almost-2-OKP Case H1b family of order n = 14 + 3k."""
    n = 14 + 3 * k
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, v):
        assert u != v and u not in out[v], f"digon/loop {u}->{v}"
        out[u].add(v); inn[v].add(u)
    x = 0
    A = list(range(14, 14 + k))
    B = list(range(14 + k, 14 + 2 * k))
    C = list(range(14 + 2 * k, 14 + 3 * k))

    add(x, 1); add(1, 2); add(2, x)       # 3-cycle x -> a1 -> b1 -> x (Case H1b)
    add(1, 3); add(x, 3)                  # a1 -> b2, x -> b2
    for u in A:
        add(x, u); add(u, 2)              # A <= S_0(H), N^+(u)={2} <= N^-(N^-(u))={2}
    for u in B:
        add(3, u); add(u, 9)              # B <= S_iso(H)\S_0, sink-free (9 not in Q1, Q2)
    for base in (4, 7):
        add(base, base + 1); add(base + 1, base + 2); add(base + 2, base)
    add(10, 11); add(11, 12); add(12, 13); add(13, 10)
    add(10, 12); add(11, 13)
    add(4, 13)                            # 4 -> 13 -> C 2-reaches C in Q_H1
    add(x, 13)
    for u in C:
        add(13, u); add(u, 12)            # 12 not in Q_Rx1, Q_Rx2
    return n, x, out, inn


def suite3_refutations():
    for m, expected_size, should_fail in [(3, 10, False), (4, 13, True), (10, 31, True)]:
        n, A, out, inn = build_G3_ori_sf(m)
        assert n == 3 * m + 12
        assert sum(1 for u in range(n) for v in out[u] if u in out[v]) == 0
        assert all(len(out[u]) >= 1 and len(inn[u]) >= 1 for u in range(n))
        for ci in range(3):
            rem = set(A[ci])
            while rem:
                srcs = [u for u in rem if not (inn[u] & rem)]
                assert srcs
                rem -= set(srcs)
        res = [k3_qk_peel_and_minprune(n, A, out, inn, p) for p in itertools.permutations([0, 1, 2])]
        for raw, mp in res:
            assert raw == expected_size and mp == expected_size, f"m={m}: got {(raw,mp)} != {expected_size}"
        assert (expected_size > n // 2) == should_fail
        assert is_qk({3, 7, 11}, n, out)

    for k in [6, 7, 8, 9, 10]:
        n, x, out, inn = build_SF_ORI_H1b(k)
        assert n == 14 + 3 * k
        assert sum(1 for u in range(n) for v in out[u] if u in out[v]) == 0
        assert all(len(out[u]) >= 1 and len(inn[u]) >= 1 for u in range(n))
        A = set(range(14, 14 + k))
        B = set(range(14 + k, 14 + 2 * k))
        C = set(range(14 + 2 * k, 14 + 3 * k))
        Q_H1 = {1} | A | B | {4, 7, 10}
        Q_H2 = {1} | A | B | {5, 8, 11}
        assert is_qk(Q_H1, n, out) and len(Q_H1) == 4 + 2 * k
        assert is_qk(Q_H2, n, out) and len(Q_H2) == 4 + 2 * k
        Q_Rx1 = {2} | B | C | {4, 7, 10}
        Q_Rx2 = {2} | B | C | {5, 8, 10}
        assert is_qk(Q_Rx1, n, out) and len(Q_Rx1) == 4 + 2 * k
        assert is_qk(Q_Rx2, n, out) and len(Q_Rx2) == 4 + 2 * k
        if k == 6:
            assert 4 + 2 * k == 16 <= n // 2
        else:
            assert 4 + 2 * k > n // 2
        Q_true = {0, 4, 7, 10}
        assert is_qk(Q_true, n, out) and len(Q_true) == 4
        assert inn[x] <= reach2({x}, out)
        if k % 2 == 0:
            u0 = 14
            assert all(len(inn[w] - {u0}) >= 1 for w in out[u0])
            n2m = set()
            for w in inn[u0]:
                n2m |= inn[w]
            assert out[u0] <= n2m

    print("[PASS] Suite 3 (Lane 160 Audit — G3_ori_sf(m) & SF_ORI_H1b(k)): G3_ori_sf(3,4,10) [10,13,31]*6 (true QK=3); SF_ORI_H1b(6..10) [16..24] (true QK=4, Thm 2.A kills even k).")


# ============================================================================
# SUITE 4: TARGET 2 — G_guard_cycle(k, m, L) PASSING BOTH THM 2.1+ & CLEAN-DOM
# ============================================================================
def build_g_guard_cycle(k, m, L):
    verts, idx = [], {}
    for c in range(k):
        for j in range(m):
            idx[(0, c, j)] = len(verts); verts.append(("H", c, j))
    for c in range(k):
        for j in range(m):
            idx[(1, c, j)] = len(verts); verts.append(("G", c, j))
    for c in range(k):
        for j in range(m):
            for r in range(L):
                idx[(2, c, j, r)] = len(verts); verts.append(("L", c, j, r))
    n = len(verts)
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, v):
        assert u != v and u not in out[v]
        out[u].add(v); inn[v].add(u)
    for c in range(k):
        cp1, cm1 = (c + 1) % k, (c - 1) % k
        for j in range(m):
            h, g = idx[(0, c, j)], idx[(1, c, j)]
            for j2 in range(m): add(h, idx[(0, cp1, j2)])
            for r in range(L):
                lv = idx[(2, c, j, r)]
                add(h, lv)
                for j2 in range(m):
                    if j2 != j: add(lv, idx[(0, c, j2)])
                add(lv, g)
            for j2 in range(m): add(g, idx[(0, cp1, j2)])
            add(g, idx[(1, cm1, j)])
    return n, verts, idx, out, inn


def verify_thm21_and_cleandom(n, out, inn, num_orders=15):
    e = 1 if n % 2 == 0 else 0
    req = 2 + e
    rng = random.Random(16204)
    min_margin = 10**9
    cdom_fails = 0
    for v in range(n):
        Nv = out[v]
        H0 = set(range(n)) - {v} - Nv
        Sv = {u for u in H0 if not (inn[u] & H0)}
        for t in range(num_orders):
            rem = set(H0)
            Q0, P0 = set(), set()
            while True:
                srcs = [u for u in rem if not (inn[u] & rem) and (out[u] & rem)]
                if not srcs:
                    break
                if t == 0:
                    q = max(srcs, key=lambda u: len(out[u] & rem))
                elif t == 1:
                    q = min(srcs, key=lambda u: len(out[u] & rem))
                elif t == 2:
                    q = min(srcs)
                elif t == 3:
                    q = max(srcs)
                else:
                    q = rng.choice(srcs)
                Q0.add(q)
                nout = out[q] & rem
                P0 |= nout
                rem -= ({q} | nout)
            S_final = {u for u in rem if not (inn[u] & rem)}
            S_iso = S_final & Sv
            I_cov = S_final - Sv
            assert all(not (out[s] & Q0) for s in S_iso)
            margin = len(S_iso) - len(Nv) - (len(P0) - len(Q0)) - len(I_cov) - req
            if margin < min_margin:
                min_margin = margin
            cov = set()
            for s in S_iso:
                cov |= out[s]
            if Nv <= cov:
                cdom_fails += 1
    return min_margin, cdom_fails


def suite4_g_guard_cycle():
    cases = [
        (3, 3, 7, 81, 0, 10, 20, 0, -6),
        (3, 4, 5, 84, 1, 9, 23, 0, -8),
        (3, 4, 6, 96, 1, 10, 26, 2, -8),
        (3, 5, 4, 90, 1, 9, 26, 0, -9),
        (3, 5, 5, 105, 0, 10, 30, 4, -8),
        (4, 4, 5, 112, 1, 9, 23, 0, -8),
    ]
    for (k, m, L, exp_n, exp_e, exp_Dp, exp_Dm, exp_m21, exp_mseed) in cases:
        n, verts, idx, out, inn = build_g_guard_cycle(k, m, L)
        assert n == exp_n and (1 if n % 2 == 0 else 0) == exp_e
        assert max(len(out[u]) for u in range(n)) == exp_Dp
        assert max(len(inn[u]) for u in range(n)) == exp_Dm
        assert all(len(out[u]) >= 1 and len(inn[u]) >= 1 for u in range(n))
        assert sum(1 for u in range(n) for v in out[u] if u in out[v]) == 0
        assert sum(1 for u in range(n) for v in out[u] for w in out[v] if w in out[u]) == 0
        m21, cdf = verify_thm21_and_cleandom(n, out, inn, num_orders=15)
        assert m21 == exp_m21 and cdf == 0, f"({k},{m},{L}): m21={m21}, cdf={cdf}"
        if k == 3:
            Q = {idx[(0, 0, j)] for j in range(m)} | {idx[(1, 1, j)] for j in range(m)}
            assert is_qk(Q, n, out) and len(Q) == 2 * m <= n // 2
        H0_set = {idx[(0, 0, j)] for j in range(m)}
        NA = set()
        for a in H0_set: NA |= out[a]
        J = set(range(n)) - H0_set - NA
        SA = {u for u in J if not (inn[u] & J)}
        rem = set(J)
        Q0, P0 = set(), set()
        while True:
            srcs = [u for u in rem if not (inn[u] & rem) and (out[u] & rem)]
            if not srcs: break
            q = srcs[0]
            Q0.add(q); nout = out[q] & rem; P0 |= nout; rem -= ({q} | nout)
        S_final = {u for u in rem if not (inn[u] & rem)}
        S_iso = S_final & SA
        I_cov = S_final - SA
        mseed_margin = len(S_iso) - (len(NA) - m + 3 + exp_e + (len(P0) - len(Q0)) + len(I_cov))
        assert mseed_margin == exp_mseed == -(m + 3 + exp_e)

    print(f"[PASS] Suite 4 (Target 2 — G_guard_cycle(k,m,L)): {len(cases)}/{len(cases)} oriented SF witnesses (n=81..112, 0 digons, 0 trans-out) pass BOTH Thm 2.1+ & Clean-Dom (0 fails); killed by m-Seed on H_0.")


# ============================================================================
# SUITE 5: EXACT FRACTION BARRIER & CONSTRUCTIVE LIFTS OF THM 2.1+ & CLEAN-DOM
# ============================================================================
def suite5_barrier_and_lifts():
    vals = {m: Fraction(m + 2) + Fraction(5, m - 2) for m in range(3, 25)}
    min_val = min(vals.values())
    assert min_val == Fraction(17, 2) > 8
    assert vals[4] == Fraction(17, 2)
    uvals = {m: Fraction(m + 1) + Fraction(3, m - 2) for m in range(3, 25)}
    assert min(uvals.values()) == Fraction(13, 2) > 6

    rng = random.Random(16205)
    t21_lifts = 0
    cdom_lifts = 0
    cdom_cases = {"A": 0, "B": 0, "C1": 0, "C2": 0}
    for trial in range(60):
        n = rng.choice([7, 8, 9, 10, 11, 12])
        e = 1 if n % 2 == 0 else 0
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for u in range(n):
            p = rng.choice([w for w in range(n) if w != u])
            out[p].add(u); inn[u].add(p)
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.25:
                    out[u].add(v); inn[v].add(u)
        non_sinks = [u for u in range(n) if out[u]]
        if not non_sinks: continue
        v = rng.choice(non_sinks)
        Nv = out[v]
        H0 = set(range(n)) - {v} - Nv
        Sv = {u for u in H0 if not (inn[u] & H0)}
        rem = set(H0)
        Q0, P0 = set(), set()
        while True:
            srcs = [u for u in rem if not (inn[u] & rem) and (out[u] & rem)]
            if not srcs: break
            q = rng.choice(srcs)
            Q0.add(q); nout = out[q] & rem; P0 |= nout; rem -= ({q} | nout)
        S_final = {u for u in rem if not (inn[u] & rem)}
        S_iso = S_final & Sv
        I_cov = S_final - Sv
        Hp = rem - S_final
        margin = len(S_iso) - len(Nv) - (len(P0) - len(Q0)) - len(I_cov) - (2 + e)
        if margin < 0:
            Qp = find_small_qk_exact(Hp, out)
            Q1 = Q0 | Qp
            Q = (Q1 | S_iso) if any(v in out[u] for u in Q1) else (Q1 | {v})
            assert is_qk(Q, n, out) and len(Q) <= n // 2
            t21_lifts += 1

    # Targeted 60 Clean-Dom instances (arb digons & sinks, odd & even n)
    for trial in range(60):
        k_nv = rng.randint(1, 3)
        k_siso = k_nv + rng.randint(1, 3)
        k_hp = rng.choice([0, 3, 4, 5])
        n = 1 + k_nv + k_siso + k_hp
        v = 0
        Nv = set(range(1, 1 + k_nv))
        Siso_tgt = list(range(1 + k_nv, 1 + k_nv + k_siso))
        Hp_tgt = list(range(1 + k_nv + k_siso, n))
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        def add(u, w):
            if u != w:
                out[u].add(w); inn[w].add(u)
        for w in Nv:
            add(v, w)
        # Siso_tgt has in-neighbors ONLY in Nv, and out-neighbors covering Nv (no arcs into Hp or Siso)
        for i, s in enumerate(Siso_tgt):
            add(list(Nv)[i % k_nv], s)
            add(s, list(Nv)[(i + 1) % k_nv])
            if rng.random() < 0.3:
                add(s, list(Nv)[i % k_nv])  # optional digon
        # Make Hp_tgt source-free (directed cycle + random arcs)
        for i in range(k_hp):
            add(Hp_tgt[i], Hp_tgt[(i + 1) % k_hp])
        for u in Hp_tgt:
            for w in Hp_tgt:
                if u != w and rng.random() < 0.25:
                    add(u, w)
        # Give v an in-neighbor (forcing Case A, B, or C1)
        if trial % 3 == 0:
            add(rng.choice(list(Nv)), v)  # Case A (A -> Nv -> v)
        elif trial % 3 == 1 and k_hp > 0:
            add(rng.choice(Hp_tgt), v)    # Case B (Hp -> v)
        else:
            add(Siso_tgt[-1], v)          # Case A or C1
        assert all(len(inn[u]) >= 1 for u in range(n))
        H0 = set(range(n)) - {v} - Nv
        Sv = {u for u in H0 if not (inn[u] & H0)}
        rem = set(H0)
        Q0, P0 = set(), set()
        while True:
            srcs = [u for u in rem if not (inn[u] & rem) and (out[u] & rem)]
            if not srcs: break
            q = rng.choice(srcs)
            Q0.add(q); nout = out[q] & rem; P0 |= nout; rem -= ({q} | nout)
        S_final = {u for u in rem if not (inn[u] & rem)}
        S_iso = S_final & Sv
        I_cov = S_final - Sv
        Hp = rem - S_final
        cov = set()
        for s in S_iso: cov |= out[s]
        assert Nv <= cov
        A = set()
        unc = set(Nv)
        for s in sorted(S_iso):
            if out[s] & unc:
                A.add(s); unc -= out[s]
        assert len(A) <= len(Nv)
        AQ0 = A | Q0
        if v in reach2(AQ0, out):
            Qp = find_small_qk_exact(Hp, out)
            Q = AQ0 | Qp
            cdom_cases["A"] += 1
        elif inn[v] & Hp:
            Qpp = find_small_qk_exact(Hp | {v}, out)
            Q = AQ0 | Qpp
            cdom_cases["B"] += 1
        else:
            Qp = find_small_qk_exact(Hp, out)
            u_s = inn[v] & (S_iso - A)
            if u_s:
                Q = AQ0 | {min(u_s)} | Qp
                cdom_cases["C1"] += 1
            else:
                u_i = inn[v] & I_cov
                assert u_i
                Q = AQ0 | {min(u_i)} | Qp
                cdom_cases["C2"] += 1
        assert is_qk(Q, n, out) and len(Q) <= n // 2
        cdom_lifts += 1

    assert t21_lifts >= 55 and cdom_lifts == 60
    print(f"[PASS] Suite 5 (Exact Fraction Barrier & Constructive Lifts): min_guarded=17/2>8 (Delta+>=9) vs unguarded=13/2>6; {t21_lifts}/60 Thm 2.1+ lifts & {cdom_lifts} Clean-Dom lifts ({cdom_cases}) all valid with |Q|<=floor(n/2).")


if __name__ == "__main__":
    suite1_thm2A()
    suite2_thm32()
    suite3_refutations()
    suite4_g_guard_cycle()
    suite5_barrier_and_lifts()
    print("\nALL 5 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
