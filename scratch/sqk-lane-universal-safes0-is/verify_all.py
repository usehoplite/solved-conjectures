#!/usr/bin/env python3
"""Exact integer/Fraction verification for Lane 96: Universal Safe-S0-Drop IS-Out-Expansion."""

from fractions import Fraction
import random


def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= 1 << v
        inn[v] |= 1 << u
    return n, out, inn


def is_source_free(n, out, inn):
    return all(inn[i] != 0 for i in range(n))


def is_sink_free(n, out, inn):
    return all(out[i] != 0 for i in range(n))


def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))


def is_strong(n, out, inn):
    for adj in (out, inn):
        vis = 1
        q = [0]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                m ^= lsb
        if vis != (1 << n) - 1:
            return False
    return True


def bits_of(mask):
    res = []
    while mask:
        lsb = mask & -mask
        res.append(lsb.bit_length() - 1)
        mask ^= lsb
    return res


def eval_safes0(n, out, inn, I_mask):
    """Return (delta, delta_plus, details_dict) for nonempty independent set I_mask."""
    assert I_mask != 0
    all_mask = (1 << n) - 1
    # Verify independence of I
    for x in bits_of(I_mask):
        assert (out[x] & I_mask) == 0, "I is not independent"

    Np = 0
    for x in bits_of(I_mask):
        Np |= out[x]
    R = all_mask & ~(I_mask | Np)
    S = 0
    for v in bits_of(R):
        if (inn[v] & R) == 0:
            S |= 1 << v
    S0 = 0
    Sp = 0
    T = 0
    for s in bits_of(S):
        outR = out[s] & R
        if outR == 0:
            S0 |= 1 << s
        else:
            Sp |= 1 << s
            T |= outR
    Yp = R & ~(S | T)
    fixed_ev = Sp | Yp

    # Standard Safe-S0 greatest fixed point
    A = S0
    while True:
        S0rem = S0 & ~A
        ev = fixed_ev | S0rem
        Np_Isafe = 0
        for x in bits_of(I_mask):
            if (inn[x] & ev) == 0:
                Np_Isafe |= out[x]
        newA = 0
        for s in bits_of(A):
            if inn[s] & Np_Isafe:
                newA |= 1 << s
        if newA == A:
            break
        A = newA
    S0safe = A
    S0rem = S0 & ~S0safe
    gQ = Sp | S0rem
    Iev = sum(1 for x in bits_of(I_mask) if (inn[x] & gQ) != 0)
    delta = (
        I_mask.bit_count()
        - 2 * Iev
        - Np.bit_count()
        + Sp.bit_count()
        + S0rem.bit_count()
        - S0safe.bit_count()
        - T.bit_count()
    )

    # Strengthened Safe-S0+ (allowing S_+ -> N^+(I) -> S_0 2-domination)
    Np_Sp = 0
    for w in bits_of(Sp):
        Np_Sp |= out[w] & Np
    A2 = S0
    while True:
        S0rem2 = S0 & ~A2
        ev = fixed_ev | S0rem2
        Np_Isafe = Np_Sp
        for x in bits_of(I_mask):
            if (inn[x] & ev) == 0:
                Np_Isafe |= out[x]
        newA = 0
        for s in bits_of(A2):
            if inn[s] & Np_Isafe:
                newA |= 1 << s
        if newA == A2:
            break
        A2 = newA
    S0rem2 = S0 & ~A2
    gQ2 = Sp | S0rem2
    Iev2 = sum(1 for x in bits_of(I_mask) if (inn[x] & gQ2) != 0)
    delta_plus = (
        I_mask.bit_count()
        - 2 * Iev2
        - Np.bit_count()
        + Sp.bit_count()
        + S0rem2.bit_count()
        - A2.bit_count()
        - T.bit_count()
    )
    return delta, delta_plus, {
        "I": I_mask.bit_count(),
        "Iev": Iev,
        "Np": Np.bit_count(),
        "Sp": Sp.bit_count(),
        "S0rem": S0rem.bit_count(),
        "S0safe": S0safe.bit_count(),
        "T": T.bit_count(),
        "Yp": Yp.bit_count(),
    }


def is_qk(n, out, Q_mask):
    for u in bits_of(Q_mask):
        if out[u] & Q_mask:
            return False
    d1 = Q_mask
    for u in bits_of(Q_mask):
        d1 |= out[u]
    d2 = d1
    for u in bits_of(d1):
        d2 |= out[u]
    return d2 == (1 << n) - 1


def all_nonempty_is(n, out, inn):
    adj = [out[i] | inn[i] | (1 << i) for i in range(n)]
    res = []

    def dfs(start, cur, avail):
        if cur:
            res.append(cur)
        m = avail
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            if v < start:
                continue
            dfs(v + 1, cur | lsb, avail & ~adj[v])

    dfs(0, 0, (1 << n) - 1)
    return res


def suite_1_sink_bearing_all_is_refutation():
    print("[Suite 1] Exact exhaustive ALL-IS refutation on sink-bearing digraphs...")
    # 1a. G_21^ori = P_7 + 2 sinks/v (oriented, n=21, thr=0)
    arcs21 = []
    for i in range(7):
        for d in (1, 2, 4):
            arcs21.append((i, (i + d) % 7))
        arcs21.append((i, 7 + 2 * i))
        arcs21.append((i, 7 + 2 * i + 1))
    n, out, inn = make_digraph(21, arcs21)
    assert is_source_free(n, out, inn) and is_oriented(n, out, inn) and not is_sink_free(n, out, inn)
    assert max(inn[i].bit_count() for i in range(n)) == 3

    all_is = all_nonempty_is(n, out, inn)
    min_d = 10**9
    min_dp = 10**9
    min_hub_d = 10**9
    for I in all_is:
        d, dp, _ = eval_safes0(n, out, inn, I)
        min_d = min(min_d, d)
        min_dp = min(min_dp, dp)
        if I & ((1 << 7) - 1):
            min_hub_d = min(min_hub_d, d)
    assert min_d == 1 and min_dp == 1 and min_hub_d == 2
    # Verify explicit QK of size 7 <= 10: {0} union sinks of N^-(0) = {3, 5, 6}
    Q21 = (1 << 0) | sum(1 << (7 + 2 * h + t) for h in (3, 5, 6) for t in (0, 1))
    assert Q21.bit_count() == 7 and is_qk(n, out, Q21)
    print(
        f"  G_21^ori = P_7 + 2 sinks/v (n=21, ori, sf, Delta^-=3): "
        f"checked all {len(all_is)} nonempty ISs -> min delta={min_d}, min delta+={min_dp} > 0 "
        f"(hub-bearing min={min_hub_d}); explicit QK size=7 <= 10."
    )

    # 1b. G_17^dig = C_3[K_2<->] + (2,2,2,2,2,1) sinks (digons, n=17, thr=0)
    arcs17 = []
    for b in range(3):
        arcs17.append((2 * b, 2 * b + 1))
        arcs17.append((2 * b + 1, 2 * b))
        nb = (b + 1) % 3
        for i in range(2):
            for j in range(2):
                arcs17.append((2 * b + i, 2 * nb + j))
    cnt = [2, 2, 2, 2, 2, 1]
    cur = 6
    for i, c in enumerate(cnt):
        for _ in range(c):
            arcs17.append((i, cur))
            cur += 1
    n, out, inn = make_digraph(17, arcs17)
    assert is_source_free(n, out, inn) and not is_oriented(n, out, inn) and not is_sink_free(n, out, inn)

    all_is = all_nonempty_is(n, out, inn)
    min_d = 10**9
    min_dp = 10**9
    for I in all_is:
        d, dp, _ = eval_safes0(n, out, inn, I)
        min_d = min(min_d, d)
        min_dp = min(min_dp, dp)
    assert min_d == 1 and min_dp == 1
    # Explicit QK of size 5 <= 8: {0} union sinks of block 2 = {4, 5} (3 sinks -> total 4 <= 8!)
    Q17 = (1 << 0) | (1 << 14) | (1 << 15) | (1 << 16)
    assert Q17.bit_count() == 4 and is_qk(n, out, Q17)
    print(
        f"  G_17^dig = C_3[K_2<->] + (2,2,2,2,2,1) sinks (n=17, digon, sf): "
        f"checked all {len(all_is)} nonempty ISs -> min delta={min_d}, min delta+={min_dp} > 0; "
        f"explicit QK size=4 <= 8."
    )


def suite_2_sink_free_bounded_is_refutation():
    print("[Suite 2] Exact sink-free oriented SC refutation of |I|<=2, pair-avg, & greedy aug...")
    for m, exp_d1, exp_d2, exp_d11 in [(5, 4, 2, -44), (6, 5, 4, -55)]:
        p = 11
        n = p * (m + 1)
        thr = 1 if n % 2 == 0 else 0
        arcs = []
        for i in range(p):
            for d in (1, 3, 4, 5, 9):
                arcs.append((i, (i + d) % p))
            for j in range(m):
                v = p + i * m + j
                arcs.append((i, v))
                arcs.append((v, (i + 2) % p))
        n, out, inn = make_digraph(n, arcs)
        assert is_source_free(n, out, inn) and is_sink_free(n, out, inn)
        assert is_oriented(n, out, inn) and is_strong(n, out, inn)

        d1 = min(eval_safes0(n, out, inn, 1 << i)[0] for i in range(n))
        d2 = d1
        d2_plus = min(eval_safes0(n, out, inn, 1 << i)[1] for i in range(n))
        pair_sum = 0
        pair_cnt = 0
        for i in range(n):
            for j in range(i + 1, n):
                if ((out[i] | inn[i]) >> j) & 1:
                    continue
                d, dp, _ = eval_safes0(n, out, inn, (1 << i) | (1 << j))
                pair_sum += d
                pair_cnt += 1
                if d < d2:
                    d2 = d
                if dp < d2_plus:
                    d2_plus = dp
        avg2 = Fraction(pair_sum, pair_cnt)
        # Greedy 1-step augmentation: x in S(r) \ N^-(r)
        best_greedy = 10**9
        all_mask = (1 << n) - 1
        for r in range(n):
            R = all_mask & ~((1 << r) | out[r])
            Sr = 0
            for v in bits_of(R):
                if (inn[v] & R) == 0:
                    Sr |= 1 << v
            for x in bits_of(Sr & ~inn[r]):
                best_greedy = min(best_greedy, eval_safes0(n, out, inn, (1 << r) | (1 << x))[0])
        # 11-leaf IS (one per hub)
        I11 = sum(1 << (p + i * m) for i in range(p))
        d11 = eval_safes0(n, out, inn, I11)[0]
        assert d1 == exp_d1 and d2 == exp_d2 and d2_plus == exp_d2 and d2 > thr
        assert avg2 > thr and best_greedy == exp_d2 and d11 == exp_d11
        print(
            f"  G(P_11, m={m}) n={n} (ori, sink-free, SC, thr={thr}): "
            f"min1={d1}, min2={d2}, min2+={d2_plus} > {thr}, "
            f"avg2={avg2} ({float(avg2):.4f}), greedy={best_greedy}, d(I_11)={d11}."
        )


def suite_3_five_colorable_and_benchmarks():
    print("[Suite 3] 5-colorable color-class closure/refutation & hard benchmarks...")
    # 3a. K_4<-> + 12 leaves (both sink-free and sink-bearing)
    for sf in (True, False):
        arcs = []
        for i in range(4):
            for j in range(4):
                if i != j:
                    arcs.append((i, j))
            for t in range(3):
                v = 4 + i * 3 + t
                arcs.append((i, v))
                if sf:
                    for u in range(4):
                        if u != i:
                            arcs.append((v, u))
        n, out, inn = make_digraph(16, arcs)
        C = [1 << 0, 1 << 1, 1 << 2, 1 << 3, sum(1 << v for v in range(4, 16))]
        deltas = [eval_safes0(n, out, inn, c)[0] for c in C]
        assert deltas[:4] == [-14, -14, -14, -14]
        print(f"  K_4<-> + 12 leaves (sf={sf}, n=16, thr=1): color-class deltas = {deltas} (PASS).")

    # 3b. C_5[K_2<->] + 6 sinks/v (n=70, 5-colorable, sink-bearing)
    hcol = [0, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    m = 6
    n = 10 * (m + 1)
    arcs = []
    for b in range(5):
        arcs.append((2 * b, 2 * b + 1))
        arcs.append((2 * b + 1, 2 * b))
        nb = (b + 1) % 5
        for i in range(2):
            for j in range(2):
                arcs.append((2 * b + i, 2 * nb + j))
    C = [0] * 5
    for i in range(10):
        C[hcol[i]] |= 1 << i
    for i in range(10):
        for t in range(m):
            v = 10 + i * m + t
            arcs.append((i, v))
            C[(hcol[i] + 1) % 5] |= 1 << v
    n, out, inn = make_digraph(n, arcs)
    assert is_source_free(n, out, inn)
    # Verify proper 5-coloring
    assert sum(C) == (1 << n) - 1
    for c in range(5):
        for u in bits_of(C[c]):
            assert (out[u] & C[c]) == 0
    c_deltas = [eval_safes0(n, out, inn, C[c])[0] for c in range(5)]
    c_deltas_p = [eval_safes0(n, out, inn, C[c])[1] for c in range(5)]
    sub_delta = eval_safes0(n, out, inn, (1 << 0) | (1 << 5))[0]
    assert c_deltas == [2, 2, 2, 2, 2] and c_deltas_p == [2, 2, 2, 2, 2] and sub_delta == -16
    print(
        f"  C_5[K_2<->] + 6 sinks/v (n=70, 5-col, thr=1): "
        f"all 5 color-class deltas={c_deltas} > 1 (REFUTED); subset {{0,5}} delta={sub_delta}."
    )

    # 3c. Known hard witnesses: D_15, O(T_5, 4/5/7), P_7^+
    # D_15
    arcs_d15 = []
    for x in range(5):
        arcs_d15.append((x, (x + 1) % 5))
        arcs_d15.append((x, (x + 2) % 5))
        for j in range(2):
            v = 5 + 2 * x + j
            arcs_d15.append((x, v))
            arcs_d15.append((v, (x + 3) % 5))
    n, out, inn = make_digraph(15, arcs_d15)
    d1 = min(eval_safes0(n, out, inn, 1 << i)[0] for i in range(n))
    d2 = min(
        eval_safes0(n, out, inn, (1 << i) | (1 << j))[0]
        for i in range(n)
        for j in range(i + 1, n)
        if not (((out[i] | inn[i]) >> j) & 1)
    )
    assert d1 == -3 and d2 == -6
    print(f"  D_15 (n=15, ori, sf, SC, thr=0): min1={d1}, min2={d2} (PASS).")

    # O(T_5, m) for m=4,5,7
    for m, exp_d1, exp_d2 in [(4, -1, -21), (5, 0, -26), (7, 2, -36)]:
        arcs_o = []
        for i in range(5):
            arcs_o.append((i, (i + 1) % 5))
            arcs_o.append((i, (i + 2) % 5))
            for j in range(m):
                v = 5 + i * m + j
                arcs_o.append((i, v))
                for t in range(5):
                    if t != i:
                        arcs_o.append((v, t))
        n, out, inn = make_digraph(5 * (m + 1), arcs_o)
        d1 = min(eval_safes0(n, out, inn, 1 << i)[0] for i in range(n))
        d2 = min(
            eval_safes0(n, out, inn, (1 << i) | (1 << j))[0]
            for i in range(n)
            for j in range(i + 1, n)
            if not (((out[i] | inn[i]) >> j) & 1)
        )
        assert d1 == exp_d1 and d2 == exp_d2
        print(f"  O(T_5, {m}) (n={n}, ori, sf, SC): min1={d1}, min2={d2} (PASS).")

    # P_7^+
    arcs_p7p = []
    for i in range(7):
        for d in (1, 2, 4):
            arcs_p7p.append((i, (i + d) % 7))
        arcs_p7p.append((i, 7 + i))
    n, out, inn = make_digraph(14, arcs_p7p)
    d1 = min(eval_safes0(n, out, inn, 1 << i)[0] for i in range(n))
    assert d1 == 0
    print(f"  P_7^+ (n=14, ori, sf, Delta^-=3, thr=1): min1={d1} (PASS).")


def suite_4_constructive_safes0_lift():
    """Constructively verify Covered-Source Completion + Safe-S0-Drop lift on 200 random digraphs."""
    print("[Suite 4] Constructive QK lift verification on 200 random source-free digraphs...")
    rng = random.Random(2026)

    def covered_source_qk(n, out, inn, sub_mask):
        """Return an IS Q <= sub_mask of size <= |sub_mask|//2 that 2-dominates sub_mask minus Src(sub_mask)."""
        if sub_mask == 0:
            return 0
        verts = bits_of(sub_mask)
        srcs = [v for v in verts if (inn[v] & sub_mask) == 0]
        if not srcs:
            # Source-free subgraph: find exact minimum QK by DFS (n <= 10 here)
            adj = [out[i] | inn[i] | (1 << i) for i in range(n)]
            best = None

            def dfs(idx, cur, avail):
                nonlocal best
                if best is not None and cur.bit_count() >= best.bit_count():
                    return
                # check 2-dom of sub_mask
                d1 = cur
                for u in bits_of(cur):
                    d1 |= out[u] & sub_mask
                d2 = d1
                for u in bits_of(d1):
                    d2 |= out[u] & sub_mask
                if d2 == sub_mask:
                    best = cur
                    return
                if idx == len(verts):
                    return
                v = verts[idx]
                if (avail >> v) & 1:
                    dfs(idx + 1, cur | (1 << v), avail & ~adj[v])
                dfs(idx + 1, cur, avail)

            dfs(0, 0, sub_mask)
            assert best is not None and best.bit_count() <= len(verts) // 2
            return best
        # Isolated source?
        for s in srcs:
            if (out[s] & sub_mask) == 0:
                return covered_source_qk(n, out, inn, sub_mask & ~(1 << s))
        s = srcs[0]
        rem = sub_mask & ~((1 << s) | (out[s] & sub_mask))
        return (1 << s) | covered_source_qk(n, out, inn, rem)

    for trial in range(200):
        n = rng.randint(5, 10)
        arcs = []
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.3:
                    arcs.append((u, v))
        n, out, inn = make_digraph(n, arcs)
        for u in range(n):
            if inn[u] == 0:
                v = (u + rng.randint(1, n - 1)) % n
                out[v] |= 1 << u
                inn[u] |= 1 << v
        # Pick a random nonempty IS I
        I = 0
        order = list(range(n))
        rng.shuffle(order)
        for v in order:
            if ((out[v] | inn[v]) & I) == 0 and (I == 0 or rng.random() < 0.35):
                I |= 1 << v
        delta, _, _ = eval_safes0(n, out, inn, I)
        # Construct Q explicitly following the proof
        all_mask = (1 << n) - 1
        Np = 0
        for x in bits_of(I):
            Np |= out[x]
        R = all_mask & ~(I | Np)
        S = sum(1 << v for v in bits_of(R) if (inn[v] & R) == 0)
        S0 = sum(1 << s for s in bits_of(S) if (out[s] & R) == 0)
        Sp = S & ~S0
        T = 0
        for s in bits_of(Sp):
            T |= out[s] & R
        Yp = R & ~(S | T)
        # Fixed point
        A = S0
        while True:
            S0rem = S0 & ~A
            ev = Sp | Yp | S0rem
            Np_Isafe = 0
            for x in bits_of(I):
                if (inn[x] & ev) == 0:
                    Np_Isafe |= out[x]
            newA = sum(1 << s for s in bits_of(A) if (inn[s] & Np_Isafe) != 0)
            if newA == A:
                break
            A = newA
        S0rem = S0 & ~A
        Q_Yp = covered_source_qk(n, out, inn, Yp)
        Q_R = Sp | S0rem | Q_Yp
        I_kept = sum(1 << x for x in bits_of(I) if (inn[x] & Q_R) == 0)
        Q = I_kept | Q_R
        assert is_qk(n, out, Q), f"Constructed Q is not a QK on trial {trial}!"
        assert Q.bit_count() <= (n + delta) // 2, f"Size bound violated on trial {trial}!"
    print("  200/200 random source-free digraphs: constructive Safe-S0-Drop QK verified (0 errors).")


if __name__ == "__main__":
    suite_1_sink_bearing_all_is_refutation()
    suite_2_sink_free_bounded_is_refutation()
    suite_3_five_colorable_and_benchmarks()
    suite_4_constructive_safes0_lift()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED (EXIT CODE 0).")
