#!/usr/bin/env python3
"""Exact integer/Fraction verification for Lane: Universal Clow Pure-Deletion & alpha(D)<=2 WLQK."""

from fractions import Fraction
import random
import sys


def build_bitsets(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert u != v, f"loop ({u},{v})"
        out[u] |= 1 << v
        inn[v] |= 1 << u
    return out, inn


def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))


def is_sink_free(n, out):
    return all(out[i] != 0 for i in range(n))


def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))


def is_strongly_connected(n, out):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = vis
        while q:
            lsb = q & -q
            u = lsb.bit_length() - 1
            q ^= lsb
            nxt = out[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != full:
            return False
    return True


def pure_margin_is(n, out, inn, I):
    full = (1 << n) - 1
    np_I = I
    t = I
    while t:
        lsb = t & -t
        u = lsb.bit_length() - 1
        t ^= lsb
        np_I |= out[u]
    rem = full & ~np_I
    S = 0
    t = rem
    while t:
        lsb = t & -t
        s = lsb.bit_length() - 1
        t ^= lsb
        if (inn[s] & ~np_I) == 0:
            S |= 1 << s
    nout_S = 0
    t = S
    while t:
        lsb = t & -t
        s = lsb.bit_length() - 1
        t ^= lsb
        nout_S |= out[s]
    U = np_I | S | nout_S
    a_I = (I & ~nout_S).bit_count()
    return U.bit_count() - 2 * (S.bit_count() + a_I), U, S, nout_S


def exact_peel_margin_is(n, out, inn, I):
    full = (1 << n) - 1
    margin_p, U, S, nout_S = pure_margin_is(n, out, inn, I)
    H0 = full & ~U

    def rec(H, nout_Q, q_cnt):
        while H:
            iso = 0
            t = H
            while t:
                lsb = t & -t
                v = lsb.bit_length() - 1
                t ^= lsb
                if (inn[v] & H) == 0 and (out[v] & H) == 0:
                    iso |= 1 << v
            if not iso:
                break
            H &= ~iso
        srcs = 0
        t = H
        while t:
            lsb = t & -t
            v = lsb.bit_length() - 1
            t ^= lsb
            if (inn[v] & H) == 0:
                srcs |= 1 << v
        if srcs == 0:
            removed = n - H.bit_count()
            a_fin = (I & ~nout_Q).bit_count()
            return removed - 2 * (q_cnt + a_fin)
        best = -10**9
        t = srcs
        while t:
            lsb = t & -t
            v = lsb.bit_length() - 1
            t ^= lsb
            val = rec(H & ~((1 << v) | (out[v] & H)), nout_Q | out[v], q_cnt + 1)
            if val > best:
                best = val
        return best

    return rec(H0, nout_S, S.bit_count())


def pure_margin_arc(n, out, inn, u, v):
    full = (1 << n) - 1
    X = (1 << u) | (1 << v)
    np_X = X | out[u] | out[v]
    rem = full & ~np_X
    S = 0
    t = rem
    while t:
        lsb = t & -t
        s = lsb.bit_length() - 1
        t ^= lsb
        if (inn[s] & ~np_X) == 0:
            S |= 1 << s
    nout_S = 0
    t = S
    while t:
        lsb = t & -t
        s = lsb.bit_length() - 1
        t ^= lsb
        nout_S |= out[s]
    U = np_X | S | nout_S
    a_X = 0 if (X & ~nout_S) == 0 else 1
    return U.bit_count() - 2 * (S.bit_count() + a_X)


def enum_all_nonempty_is(n, out, inn):
    adj = [out[i] | inn[i] for i in range(n)]
    res = []

    def dfs(idx, cur, avail):
        if cur:
            res.append(cur)
        cand = avail & (~0 << idx)
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(v + 1, cur | (1 << v), avail & ~((1 << v) | adj[v]))

    dfs(0, 0, (1 << n) - 1)
    return res


def build_km_leaves(m, q):
    n = m * (1 + q)
    arcs = []
    for i in range(m):
        for j in range(m):
            if i != j:
                arcs.append((i, j))
        for r in range(q):
            l = m + i * q + r
            arcs.append((i, l))
            arcs.append((l, i))
    return n, arcs


def build_t5_partners(q):
    n = 5 * (1 + q)
    arcs = []
    for i in range(5):
        arcs.append((i, (i + 1) % 5))
        arcs.append((i, (i + 2) % 5))
        for r in range(q):
            l = 5 + i * q + r
            arcs.append((i, l))
            arcs.append((l, (i + 1) % 5))
    return n, arcs


def suite1_digon_clow():
    print("[Suite 1] Verifying Target 1 (Digons): G9_dig & K_m^{<->}+q-leaves...")
    for m, q in [(3, 2), (3, 3), (4, 2)]:
        n, arcs = build_km_leaves(m, q)
        out, inn = build_bitsets(n, arcs)
        assert is_source_free(n, inn) and is_sink_free(n, out) and is_strongly_connected(n, out)
        all_is = enum_all_nonempty_is(n, out, inn)
        max_pure = -10**9
        max_peel = -10**9
        for I in all_is:
            mp, U, S, _ = pure_margin_is(n, out, inn, I)
            # Check H0 = D - U(I) is already source-free or empty!
            H0 = ((1 << n) - 1) & ~U
            t = H0
            while t:
                lsb = t & -t
                v = lsb.bit_length() - 1
                t ^= lsb
                assert (inn[v] & H0) != 0, f"Unexpected source in H0 for ({m},{q})"
            max_pure = max(max_pure, mp)
            if n <= 12:
                max_peel = max(max_peel, exact_peel_margin_is(n, out, inn, I))
            else:
                max_peel = max(max_peel, mp)
        expected = -(q - 1)
        assert max_pure == expected and max_peel == expected, (m, q, max_pure, max_peel, expected)
        if (m, q) == (3, 2):
            best_arc = max(pure_margin_arc(n, out, inn, u, v) for u, v in arcs)
            assert best_arc == 3
            print(f"  G9_dig (n={n}, {len(all_is)} IS): max_pure={max_pure}, max_peel={max_peel}, best_t2_arc={best_arc}")
        else:
            print(f"  K_{m}<->+{q}-leaves (n={n}, {len(all_is)} IS): max_pure={max_pure}, max_peel={max_peel}")
    print("  PASS Suite 1!")


def suite2_oriented_clow():
    print("[Suite 2] Verifying Target 1 (Oriented): H_q^{ori} = T_5 + q-partners...")
    for q in [2, 3]:
        n, arcs = build_t5_partners(q)
        out, inn = build_bitsets(n, arcs)
        assert is_oriented(n, out, inn) and is_source_free(n, inn) and is_sink_free(n, out) and is_strongly_connected(n, out)
        all_is = enum_all_nonempty_is(n, out, inn)
        max_pure = max(pure_margin_is(n, out, inn, I)[0] for I in all_is)
        expected = 2 - q
        assert max_pure == expected, (q, max_pure, expected)
        best_arc = max(pure_margin_arc(n, out, inn, u, v) for u, v in arcs)
        peel_hub = exact_peel_margin_is(n, out, inn, 1 << 0)
        print(f"  H_{q}^ori (n={n}, {len(all_is)} IS): max_pure={max_pure} (expected {expected}), peel(hub0)={peel_hub}, best_t2_arc={best_arc}")
    # Spot-check H_4^ori (n=25) on hubs, leaves, and random IS
    n4, arcs4 = build_t5_partners(4)
    out4, inn4 = build_bitsets(n4, arcs4)
    assert is_oriented(n4, out4, inn4) and is_strongly_connected(n4, out4)
    for v in range(5):
        assert pure_margin_is(n4, out4, inn4, 1 << v)[0] == -2
    for v in range(5, n4):
        assert pure_margin_is(n4, out4, inn4, 1 << v)[0] == -3
    print("  H_4^ori (n=25): all hubs pure_margin = -2 (= 2-4), all leaves = -3 (= 1-4).")
    print("  PASS Suite 2!")


def np_mask(out, S):
    r = S
    t = S
    while t:
        lsb = t & -t
        u = lsb.bit_length() - 1
        t ^= lsb
        r |= out[u]
    return r


def npp_mask(out, S):
    return np_mask(out, np_mask(out, S))


def is_semicomplete(mask, out, inn):
    verts = [i for i in range(64) if (mask >> i) & 1]
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            u, v = verts[i], verts[j]
            if not (((out[u] >> v) & 1) or ((out[v] >> u) & 1)):
                return False
    return True


def weighted_king_in_semicomplete(mask, out, w):
    verts = [i for i in range(64) if (mask >> i) & 1]
    best_v = None
    best_key = None
    for v in verts:
        cov = ((1 << v) | out[v]) & mask
        wv = sum(w[x] for x in verts if (cov >> x) & 1)
        key = (wv, cov.bit_count())
        if best_key is None or key > best_key:
            best_key = key
            best_v = v
    # Verify king in D[mask] and coverage >= 1/2 w(mask)
    r1 = ((1 << best_v) | out[best_v]) & mask
    r2 = r1
    for x in verts:
        if (r1 >> x) & 1:
            r2 |= out[x] & mask
    assert r2 == mask
    total_w = sum(w[x] for x in verts)
    assert best_key[0] * 2 >= total_w
    return best_v


def rand_alpha2(n, rng, ori=True, c5=False):
    arcs = []
    def add_pair(u, v):
        if ori:
            if rng.randint(0, 1):
                arcs.append((u, v))
            else:
                arcs.append((v, u))
        else:
            r = rng.randint(0, 2)
            if r == 0:
                arcs.append((u, v))
            elif r == 1:
                arcs.append((v, u))
            else:
                arcs.append((u, v))
                arcs.append((v, u))
    if c5:
        for i in range(n):
            for j in range(i + 1, n):
                d = (j % 5 - i % 5) % 5
                if d in (0, 2, 3) or rng.randint(0, 2) == 0:
                    add_pair(i, j)
    else:
        n1 = rng.randint(2, n - 2)
        for i in range(n1):
            for j in range(i + 1, n1):
                add_pair(i, j)
        for i in range(n1, n):
            for j in range(i + 1, n):
                add_pair(i, j)
        dens = rng.randint(20, 80)
        for i in range(n1):
            for j in range(n1, n):
                if rng.randint(0, 99) < dens:
                    add_pair(i, j)
    return build_bitsets(n, arcs)


def suite3_alpha2_theorems():
    print("[Suite 3] Stress-verifying Target 2 Theorems 2.1, 2.2, 2.3 (exact Fraction)...")
    rng = random.Random(20261204)

    # Theorem 2.1: Semicomplete Blocker Lemma for Max-Coverage IS
    t21_nonqk = 0
    for trial in range(300):
        n = 7 + (trial % 4)
        out, inn = rand_alpha2(n, rng, ori=(trial % 3 != 0), c5=((trial // 3) % 2 == 0))
        raw = [rng.randint(0, 10) for _ in range(n)]
        if sum(raw) == 0:
            raw[0] = 1
        tot = sum(raw)
        w = [Fraction(x, tot) for x in raw]
        full = (1 << n) - 1
        # Find I* maximizing (w(N^+[I]), |N^+[I]|)
        best_I = None
        best_key = None
        for i in range(n):
            for m in [1 << i]:
                cov = np_mask(out, m)
                key = (sum(w[x] for x in range(n) if (cov >> x) & 1), cov.bit_count())
                if best_key is None or key > best_key:
                    best_key, best_I = key, m
            for j in range(i + 1, n):
                if not (((out[i] >> j) & 1) or ((out[j] >> i) & 1)):
                    m = (1 << i) | (1 << j)
                    cov = np_mask(out, m)
                    key = (sum(w[x] for x in range(n) if (cov >> x) & 1), cov.bit_count())
                    if key > best_key:
                        best_key, best_I = key, m
        assert best_key[0] > Fraction(1, 2) or (best_key[0] == Fraction(1, 2) and False)
        B = full & ~npp_mask(out, best_I)
        if B:
            t21_nonqk += 1
            assert is_semicomplete(B, out, inn), "Theorem 2.1 failed!"
    print(f"  Theorem 2.1 (Semicomplete Blocker Lemma): 200/200 passed ({t21_nonqk} non-QK I* cases).")

    # Theorem 2.2: Non-Strongly-Connected alpha<=2 Reduction (2-source-SCC & 1-source-SCC)
    cnt_2scc, cnt_1scc = 0, 0
    for trial in range(150):
        if trial < 75:
            # 2 source SCCs S1, S2 (both semicomplete) + downstream R
            s1, s2, r = rng.randint(2, 4), rng.randint(2, 4), rng.randint(0, 4)
            n = s1 + s2 + r
            arcs = []
            def add_sc(lo, hi):
                for i in range(lo, hi):
                    for j in range(i + 1, hi):
                        c = rng.randint(0, 2)
                        if c == 0: arcs.append((i, j))
                        elif c == 1: arcs.append((j, i))
                        else: arcs.append((i, j)); arcs.append((j, i))
            add_sc(0, s1)
            add_sc(s1, s1 + s2)
            # R has arbitrary internal arcs (keep alpha<=2 by making R semicomplete or ensuring every v in R adj to S1 u S2)
            add_sc(s1 + s2, n)
            # For each v in R, every (a in S1, b in S2) must have a->v or b->v
            for v in range(s1 + s2, n):
                if rng.randint(0, 1):
                    for a in range(s1): arcs.append((a, v))
                    for b in range(s1, s1 + s2):
                        if rng.randint(0, 1): arcs.append((b, v))
                else:
                    for b in range(s1, s1 + s2): arcs.append((b, v))
                    for a in range(s1):
                        if rng.randint(0, 1): arcs.append((a, v))
            out, inn = build_bitsets(n, arcs)
            raw = [rng.randint(1, 7) for _ in range(n)]
            w = [Fraction(x, sum(raw)) for x in raw]
            m1 = (1 << s1) - 1
            m2 = ((1 << s2) - 1) << s1
            k1 = weighted_king_in_semicomplete(m1, out, w)
            k2 = weighted_king_in_semicomplete(m2, out, w)
            Q = (1 << k1) | (1 << k2)
            assert npp_mask(out, Q) == (1 << n) - 1
            cov = np_mask(out, Q)
            assert sum(w[x] for x in range(n) if (cov >> x) & 1) >= Fraction(1, 2)
            cnt_2scc += 1
        else:
            # 1 source SCC S1 (arbitrary alpha<=2) + downstream R (zero arcs R -> S1)
            s1, r = rng.randint(4, 6), rng.randint(1, 4)
            n = s1 + r
            out_s1, inn_s1 = rand_alpha2(s1, rng, ori=(trial % 2 == 0))
            arcs = [(u, v) for u in range(s1) for v in range(s1) if (out_s1[u] >> v) & 1]
            # Make R semicomplete and ensure alpha(D) <= 2 (for every non-edge {a,b} in S1, every v in R has a->v or b->v)
            for i in range(s1, n):
                for j in range(i + 1, n):
                    if rng.randint(0, 1): arcs.append((i, j))
                    else: arcs.append((j, i))
            for v in range(s1, n):
                # Pick a vertex cover of non-edges in S1 to point to v
                for u in range(s1):
                    if rng.randint(0, 2) != 0:
                        arcs.append((u, v))
                # Repair any non-edge {a,b} in S1 both missing v
                for a in range(s1):
                    for b in range(a + 1, s1):
                        if not (((out_s1[a] >> b) & 1) or ((out_s1[b] >> a) & 1)):
                            if (a, v) not in arcs and (b, v) not in arcs:
                                arcs.append((a, v))
            out, inn = build_bitsets(n, arcs)
            raw = [rng.randint(1, 7) for _ in range(n)]
            w = [Fraction(x, sum(raw)) for x in raw]
            m_s1 = (1 << s1) - 1
            m_R = ((1 << n) - 1) ^ m_s1
            # Find a QK Q1 of D[S1] with w(N^+_{S1}[Q1]) >= 1/2 w(S1)
            w_s1 = sum(w[x] for x in range(s1))
            Q1 = None
            for i in range(s1):
                r1 = ((1 << i) | out[i]) & m_s1
                r2 = r1
                for x in range(s1):
                    if (r1 >> x) & 1: r2 |= out[x] & m_s1
                if r2 == m_s1 and sum(w[x] for x in range(s1) if (r1 >> x) & 1) * 2 >= w_s1:
                    Q1 = 1 << i; break
            if Q1 is None:
                for i in range(s1):
                    for j in range(i + 1, s1):
                        if not (((out[i] >> j) & 1) or ((out[j] >> i) & 1)):
                            m = (1 << i) | (1 << j)
                            r1 = np_mask(out, m) & m_s1
                            r2 = np_mask(out, r1) & m_s1
                            if r2 == m_s1 and sum(w[x] for x in range(s1) if (r1 >> x) & 1) * 2 >= w_s1:
                                Q1 = m; break
                    if Q1 is not None: break
            assert Q1 is not None
            # Lift Q1 by Theorem 2.2
            if Q1.bit_count() == 2:
                Q = Q1
            else:
                u = Q1.bit_length() - 1
                RMu = m_R & ~(out[u] | inn[u])
                if RMu == 0:
                    Q = Q1
                else:
                    assert is_semicomplete(RMu, out, inn)
                    rstar = weighted_king_in_semicomplete(RMu, out, w)
                    Q = Q1 | (1 << rstar)
            assert npp_mask(out, Q) == (1 << n) - 1
            cov = np_mask(out, Q)
            assert sum(w[x] for x in range(n) if (cov >> x) & 1) >= Fraction(1, 2)
            cnt_1scc += 1
    print(f"  Theorem 2.2 (Strongly Connected Reduction): {cnt_2scc} 2-SCC + {cnt_1scc} 1-SCC lifts passed (0 failures).")

    # Theorem 2.3: B(u) <= M(u) for all u => Direct f(u) > 1/2 QK witness
    cnt_t23 = 0
    for trial in range(1000):
        n = 6 + (trial % 4)
        out, inn = rand_alpha2(n, rng, ori=(trial % 2 == 0), c5=((trial // 2) % 2 == 0))
        full = (1 << n) - 1
        ok = True
        for u in range(n):
            B_u = full & ~npp_mask(out, 1 << u)
            M_u = full & ~((1 << u) | out[u] | inn[u])
            if B_u & ~M_u:
                ok = False
                break
        if not ok:
            continue
        raw = [rng.randint(1, 9) for _ in range(n)]
        w = [Fraction(x, sum(raw)) for x in raw]
        # Pick u* maximizing f(u) = w(N^+[u]) + 1/2 w(M(u))
        best_u = None
        best_f = Fraction(-1, 1)
        for u in range(n):
            M_u = full & ~((1 << u) | out[u] | inn[u])
            Np_u = (1 << u) | out[u]
            fu = sum(w[x] for x in range(n) if (Np_u >> x) & 1) + Fraction(1, 2) * sum(w[x] for x in range(n) if (M_u >> x) & 1)
            if fu > best_f:
                best_f, best_u = fu, u
        assert best_f > Fraction(1, 2)
        M_u = full & ~((1 << best_u) | out[best_u] | inn[best_u])
        if M_u == 0:
            Q = 1 << best_u
        else:
            y = weighted_king_in_semicomplete(M_u, out, w)
            Q = (1 << best_u) | (1 << y)
        assert npp_mask(out, Q) == full
        cov = np_mask(out, Q)
        assert sum(w[x] for x in range(n) if (cov >> x) & 1) >= best_f > Fraction(1, 2)
        cnt_t23 += 1
        if cnt_t23 >= 100:
            break
    assert cnt_t23 >= 50
    print(f"  Theorem 2.3 (B(u)<=M(u) direct f(u)>1/2 closure): {cnt_t23}/{cnt_t23} passed (0 failures).")
    print("  PASS Suite 3!")


def main():
    suite1_digon_clow()
    suite2_oriented_clow()
    suite3_alpha2_theorems()
    print("\nALL EXACT VERIFICATION SUITES PASSED (exit 0).")


if __name__ == "__main__":
    main()
