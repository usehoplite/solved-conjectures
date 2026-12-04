#!/usr/bin/env python3
"""Exact integer/Fraction verifier for Lane 95 (Delta^- <= 3 & Delta^+ <= 3 SQK / Clow Conj 5.1)."""

from fractions import Fraction
import random
import sys


def build_in(n, out):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            assert u != v, "loop found"
            inn[v].add(u)
    return inn


def clow_sets(n, out, inn, v):
    np_closed = set(out[v]) | {v}
    rem = set(range(n)) - np_closed
    S = {u for u in rem if inn[u].isdisjoint(rem)}
    NS = set()
    for u in S:
        NS |= out[u]
    E = set(out[v]) | NS
    vin = v in NS
    return S, E, vin, len(E) - len(S) - (0 if vin else 1), len(E) - len(S) - 1


def is_qk(n, out, Q):
    Q = set(Q)
    for u in Q:
        if not out[u].isdisjoint(Q):
            return False
    cov1 = set(Q)
    for u in Q:
        cov1 |= out[u]
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= out[u]
    return len(cov2) == n


def is_strongly_connected(n, out, inn):
    for adj in (out, inn):
        vis = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) != n:
            return False
    return True


def find_sink_scc(n, out):
    # Tarjan's SCC; a sink SCC has no outgoing arcs to vertices outside it
    index = [0]
    idx = [-1] * n
    low = [0] * n
    on_stack = [False] * n
    st = []
    sccs = []

    def dfs(u):
        idx[u] = low[u] = index[0]
        index[0] += 1
        st.append(u)
        on_stack[u] = True
        for v in out[u]:
            if idx[v] == -1:
                dfs(v)
                low[u] = min(low[u], low[v])
            elif on_stack[v]:
                low[u] = min(low[u], idx[v])
        if low[u] == idx[u]:
            comp = set()
            while True:
                w = st.pop()
                on_stack[w] = False
                comp.add(w)
                if w == u:
                    break
            sccs.append(comp)

    for u in range(n):
        if idx[u] == -1:
            dfs(u)
    for comp in sccs:
        if all(out[u].issubset(comp) for u in comp):
            return comp
    raise AssertionError("No sink SCC found")


def test_suite_1():
    rng = random.Random(20261204)

    # 1A. Exact Sink-Defect Identity (Theorem 1.2) on 500 random Delta^- <= 3 digraphs (digons & sinks allowed)
    checked_id = 0
    for _ in range(500):
        nw = rng.randint(4, 12)
        nz = rng.randint(0, 6)
        n = nw + nz
        out = [set() for _ in range(n)]
        # Sink-free D' on 0..nw-1
        perm = list(range(nw))
        rng.shuffle(perm)
        for i in range(nw):
            out[perm[i]].add(perm[(i + 1) % nw])
        inn = build_in(n, out)
        for v in range(nw):
            td = rng.randint(1, 3)
            tries = 0
            while len(inn[v]) < td and tries < 20:
                tries += 1
                u = rng.randrange(nw)
                if u != v and v not in out[u]:
                    out[u].add(v)
                    inn[v].add(u)
        for z in range(nw, n):
            td = rng.randint(1, 3)
            tries = 0
            while len(inn[z]) < td and tries < 20:
                tries += 1
                u = rng.randrange(nw)
                if z not in out[u]:
                    out[u].add(z)
                    inn[z].add(u)
        assert all(1 <= len(inn[v]) <= 3 for v in range(n))
        assert all(len(out[v]) >= 1 for v in range(nw))
        assert all(len(out[z]) == 0 for z in range(nw, n))

        # Compute LHS = sum_{r in W} (|S_D(r)| - d^+_D(r) - 1)
        lhs = 0
        for r in range(nw):
            S_r, _, _, _, _ = clow_sets(n, out, inn, r)
            lhs += len(S_r) - len(out[r]) - 1

        # Compute D' quantities
        out_p = [out[v] & set(range(nw)) for v in range(nw)]
        inn_p = [inn[v] & set(range(nw)) for v in range(nw)]
        V1 = {v for v in range(nw) if len(inn_p[v]) == 1}

        # Compute R_D(z) for z in Z, and R_{D'}(s) for s in W
        R_z_term = 0
        for z in range(nw, n):
            Rz = {r for r in range(nw) if z not in out[r] and inn[z].issubset(out[r])}
            R_z_term += len(Rz) - len(inn[z])

        slack_sum = 0
        for s in range(nw):
            Rs = {r for r in range(nw) if r != s and s not in out_p[r] and inn_p[s].issubset(out_p[r])}
            ds = len(inn_p[s])
            xs = len(inn_p[s] & V1)
            rhs_bound = (1 if ds == 1 else 0) - xs
            actual = len(Rs) - ds - 1
            slack = rhs_bound - actual
            assert slack >= 0, f"Negative slack! ds={ds}, xs={xs}, |Rs|={len(Rs)}"
            slack_sum += slack

        delta1 = sum(len(out_p[v]) - 1 for v in V1)
        assert delta1 >= 0
        rhs = R_z_term - slack_sum - delta1
        assert lhs == rhs, f"Identity mismatch: lhs={lhs}, rhs={rhs}"
        checked_id += 1
    print(f"[PASS] Theorem 1.2 Exact Sink-Defect Identity verified on {checked_id}/500 random Delta^-<=3 digraphs (digons & sinks)")

    # 1B. Theorem 1.2(b): Every Delta^- <= 3 digraph with d^-(z) == 3 (or |R(z)| <= d^-(z)) for all sinks has min_{r in W}(|S|-d^+) <= 0
    checked_hi = 0
    for _ in range(300):
        nw = rng.randint(4, 12)
        nz = rng.randint(1, 5)
        n = nw + nz
        out = [set() for _ in range(n)]
        perm = list(range(nw))
        rng.shuffle(perm)
        for i in range(nw):
            out[perm[i]].add(perm[(i + 1) % nw])
        inn = build_in(n, out)
        for v in range(nw):
            td = rng.randint(1, 3)
            tries = 0
            while len(inn[v]) < td and tries < 20:
                tries += 1
                u = rng.randrange(nw)
                if u != v and v not in out[u]:
                    out[u].add(v)
                    inn[v].add(u)
        for z in range(nw, n):
            ins = rng.sample(range(nw), 3)
            for u in ins:
                out[u].add(z)
                inn[z].add(u)
        mn = min(len(clow_sets(n, out, inn, r)[0]) - len(out[r]) for r in range(nw))
        assert mn <= 0, f"Expected min(|S|-d+) <= 0, got {mn}"
        checked_hi += 1
    print(f"[PASS] Theorem 1.2(b) High-in-degree sink closure (d^-(z)=3 => exists r: |S(r)|<=d^+(r)) verified on {checked_hi}/300 instances")

    # 1B'. Theorem 1.1: Constructive verification of Universal |S(r)| <= d^+(r) Closure (Case 2: T(r)=empty, odd/even, sinks & digons)
    def find_small_qk_exact(m, out_h):
        best = [None]
        all_v = set(range(m))
        def dfs(Q, forb, cov2):
            if best[0] is not None and len(Q) >= len(best[0]):
                return
            if len(cov2) == m:
                best[0] = set(Q)
                return
            if len(Q) >= m // 2:
                return
            uncov = all_v - cov2
            w = next(iter(uncov))
            cands = [x for x in range(m) if x not in forb and (x == w or w in out_h[x] or any(w in out_h[y] for y in out_h[x]))]
            for x in cands:
                nf = forb | {x} | out_h[x] | {u for u in range(m) if x in out_h[u]}
                nc1 = {x} | out_h[x]
                nc2 = cov2 | nc1
                for y in out_h[x]:
                    nc2 |= out_h[y]
                dfs(Q | {x}, nf, nc2)
        dfs(set(), set(), set())
        return best[0]

    case2_checked = 0
    for _ in range(300):
        dp = rng.randint(1, 3)
        nh = rng.randint(3, 7)
        n = 1 + 2 * dp + nh
        out = [set() for _ in range(n)]
        for i in range(1, dp + 1):
            out[0].add(i)
            out[i].add(dp + i)
            if rng.random() < 0.5:
                out[dp + i].add(1 + rng.randrange(dp))
        h0_start = 1 + 2 * dp
        for i in range(nh):
            out[h0_start + i].add(h0_start + ((i + 1) % nh))
        for u in range(h0_start, n):
            for _ in range(2):
                v = rng.randrange(n)
                if v != u and not (dp + 1 <= v <= 2 * dp):
                    out[u].add(v)
        out[h0_start].add(0)
        inn = build_in(n, out)
        S0, E0, vin0, _, _ = clow_sets(n, out, inn, 0)
        if len(S0) != dp or not E0.issubset(out[0]) or vin0:
            continue
        out_h = [{v - h0_start for v in out[h0_start + i] if v >= h0_start} for i in range(nh)]
        Q0_loc = find_small_qk_exact(nh, out_h)
        assert Q0_loc is not None and len(Q0_loc) <= nh // 2
        Q0 = {h0_start + v for v in Q0_loc}
        Q = (Q0 | S0) if (Q0 & inn[0]) else (Q0 | {0})
        assert len(Q) <= n // 2 and is_qk(n, out, Q)
        case2_checked += 1
    assert case2_checked >= 150
    print(f"[PASS] Theorem 1.1 Universal |S(r)|<=d^+(r) Case-2 T(r)=empty lift (odd/even, sinks, digons) verified on {case2_checked} instances")

    # 1C. Theorem 1.2(c) Probabilistic Bridge + Sharp Sink-Bearing Witnesses (K4^{<->}+2sinks & T7+2sinks)
    # K4^{<->} + 2 sinks/vertex (n=12, |W|=4, |Z|=8)
    n = 12
    out = [set() for _ in range(n)]
    for u in range(4):
        for v in range(4):
            if u != v:
                out[u].add(v)
        out[u].add(4 + 2 * u)
        out[u].add(4 + 2 * u + 1)
    inn = build_in(n, out)
    assert max(len(inn[v]) for v in range(n)) == 3
    for r in range(4):
        S_r, E_r, vin, m_t1, m_s = clow_sets(n, out, inn, r)
        assert len(S_r) == 6 and len(out[r]) == 5 and len(E_r) == 5 and m_t1 == -2
    # Exact simultaneous FSQK<=1/2 & WLQK>=1/2 distribution on K4^{<->}: uniform over 4 singletons {0},{1},{2},{3}
    qks_k4 = [{u} for u in range(4)]
    exp_sz = sum(Fraction(len(Q), 4) for Q in qks_k4)
    assert exp_sz == Fraction(1, 1) <= Fraction(4, 2)
    for u in range(4):
        cov_prob = sum(Fraction(1, 4) for Q in qks_k4 if u in Q or any(u in out[q] for q in Q))
        assert cov_prob == Fraction(1, 1) >= Fraction(1, 2)
    # Lifted QK on K4^{<->}+2sinks: {0} alone 2-dominates ALL 12 vertices!
    assert is_qk(n, out, {0})

    # T7 + 2 sinks/vertex (n=21, |W|=7, |Z|=14)
    n = 21
    out = [set() for _ in range(n)]
    for u in range(7):
        for d in (1, 2, 4):
            out[u].add((u + d) % 7)
        out[u].add(7 + 2 * u)
        out[u].add(7 + 2 * u + 1)
    inn = build_in(n, out)
    assert max(len(inn[v]) for v in range(n)) == 3
    for r in range(7):
        S_r, E_r, vin, m_t1, m_s = clow_sets(n, out, inn, r)
        assert len(S_r) == 6 and len(out[r]) == 5 and len(E_r) == 5 and m_t1 == -2
    # Uniform over 7 kings {0}..{6} of T7: E[|Q'|]=1<=7/2, Pr[u in N^+[Q']]=4/7>=1/2
    for u in range(7):
        cov_prob = sum(Fraction(1, 7) for q in range(7) if u == q or u in out[q])
        assert cov_prob == Fraction(4, 7) >= Fraction(1, 2)
    # Lifted QK on T7+2sinks: {0} plus 6 uncovered sinks (attached to 3,5,6) has size 7 <= 10
    Q_t7 = {0} | {7 + 2 * u + j for u in (3, 5, 6) for j in (0, 1)}
    assert len(Q_t7) == 7 <= 21 // 2 and is_qk(n, out, Q_t7)
    print("[PASS] Theorem 1.2(c) Bridge & Sharp Delta^-=3 Sink Witnesses verified (K4^{<->}+2sinks n=12, T7+2sinks n=21)")


def test_suite_2():
    rng = random.Random(20261205)

    # 2A. Theorem 2.1: Exhaustive n=4 (digons allowed) + 2,000 random sink-free Delta^+<=3, delta^+=1 digraphs
    # Verify constructive 3-hop witness u in {s, x} u S(s) u N^+(x) satisfies STRICT |E(u)| >= |S(u)| + 1
    exh_cnt = 0
    arcs = [(u, v) for u in range(4) for v in range(4) if u != v]
    for mask in range(1 << len(arcs)):
        out = [set() for _ in range(4)]
        for idx, (u, v) in enumerate(arcs):
            if (mask >> idx) & 1:
                out[u].add(v)
        if any(len(out[u]) == 0 or len(out[u]) > 3 for u in range(4)):
            continue
        if not any(len(out[u]) == 1 for u in range(4)):
            continue
        inn = build_in(4, out)
        if any(len(inn[u]) == 0 for u in range(4)):
            continue
        exh_cnt += 1
        s = next(u for u in range(4) if len(out[u]) == 1)
        x = next(iter(out[s]))
        S_s, _, _, _, _ = clow_sets(4, out, inn, s)
        loc = {s, x} | S_s | out[x]
        assert any(clow_sets(4, out, inn, u)[4] >= 0 for u in loc), f"Theorem 2.1 failed at n=4 mask={mask}"

    rand_cnt = 0
    for it in range(2000):
        n = rng.randint(5, 14)
        dig = (it % 2 == 1)
        out = [set() for _ in range(n)]
        out[0].add(1)
        for i in range(1, n):
            out[i].add((i + 1) % n)
        for u in range(1, n):
            td = rng.randint(1, 3)
            tries = 0
            while len(out[u]) < td and tries < 20:
                tries += 1
                v = rng.randrange(n)
                if v != u and v not in out[u] and (dig or u not in out[v]):
                    out[u].add(v)
        inn = build_in(n, out)
        assert all(len(inn[u]) >= 1 and 1 <= len(out[u]) <= 3 for u in range(n))
        assert len(out[0]) == 1
        s = 0
        x = 1
        S_s, _, _, _, _ = clow_sets(n, out, inn, s)
        loc = {s, x} | S_s | out[x]
        assert any(clow_sets(n, out, inn, u)[4] >= 0 for u in loc)
        rand_cnt += 1
    print(f"[PASS] Theorem 2.1 (delta^+=1 strict Clow Conj 5.1, digons allowed): {exh_cnt} exhaustive n=4 + {rand_cnt}/2000 random passed")

    # 2B. Sink-SCC inclusion check: for every v in sink SCC C, N^+_D(v)=N^+_C(v) and S_D(v) <= S_C(v)
    scc_cnt = 0
    for _ in range(500):
        n1 = rng.randint(3, 7)
        n2 = rng.randint(3, 7)
        n = n1 + n2
        out = [set() for _ in range(n)]
        for i in range(n1):
            out[i].add((i + 1) % n1)
        for i in range(n2):
            out[n1 + i].add(n1 + (i + 1) % n2)
        # Add arcs from C1 to C2 and internal arcs keeping d^+ <= 3
        out[0].add(n1)
        for u in range(n):
            td = rng.randint(1, 3)
            tries = 0
            while len(out[u]) < td and tries < 15:
                tries += 1
                v = rng.randrange(n) if u < n1 else rng.randrange(n1, n)
                if v != u and v not in out[u]:
                    out[u].add(v)
        inn = build_in(n, out)
        C = find_sink_scc(n, out)
        C_list = sorted(C)
        idx_map = {v: i for i, v in enumerate(C_list)}
        out_C = [{idx_map[w] for w in out[v]} for v in C_list]
        inn_C = build_in(len(C_list), out_C)
        for v in C_list:
            S_D, E_D, vin_D, m_D, ms_D = clow_sets(n, out, inn, v)
            S_C, E_C, vin_C, m_C, ms_C = clow_sets(len(C_list), out_C, inn_C, idx_map[v])
            assert {idx_map[w] for w in out[v]} == out_C[idx_map[v]]
            assert {idx_map[w] for w in S_D}.issubset(S_C)
            assert {idx_map[w] for w in E_D}.issubset(E_C)
        scc_cnt += 1
    print(f"[PASS] Sink-SCC inclusion (N^+_D(v)=N^+_C(v), S_D(v)<=S_C(v), E_D(v)<=E_C(v)) verified on {scc_cnt}/500 random digraphs")

    # 2C. Theorem 2.3: Oriented b_max=1 with an (a(s)=1, b(s)=1) vertex => strict Clow Conj 5.1 at s or x
    b1_cnt = 0
    for _ in range(500):
        nw = rng.randint(4, 10)
        nz = rng.randint(1, 4)
        n = nw + nz
        out = [set() for _ in range(n)]
        # Fix s=0: a(0)=1 -> {1}, b(0)=1 -> {nw}
        out[0].add(1)
        out[0].add(nw)
        for i in range(1, nw):
            out[i].add((i + 1) % nw)
        for z in range(1, nz):
            out[z % nw].add(nw + z)
        for u in range(1, nw):
            # add up to 3 out-arcs, keeping b(u) <= 1 and oriented
            for _ in range(6):
                if len(out[u]) >= 3:
                    break
                v = rng.randrange(n)
                if v == u or v in out[u] or u in out[v]:
                    continue
                if v >= nw and any(w >= nw for w in out[u]):
                    continue
                out[u].add(v)
        inn = build_in(n, out)
        if any(len(inn[v]) == 0 for v in range(n)):
            continue
        assert all(len(out[v]) <= 3 for v in range(nw))
        assert clow_sets(n, out, inn, 0)[4] >= 0 or clow_sets(n, out, inn, 1)[4] >= 0
        b1_cnt += 1
    print(f"[PASS] Theorem 2.3 (Oriented b_max=1, (a(s),b(s))=(1,1) => strict Clow at s or x) verified on {b1_cnt} instances")

    # 2D. Theorem 2.4: Explicit witnesses G_24, G_24', G_48 refuting min_v(|S(v)| - d^+(v)) <= 0 for Delta^+(D) <= 3
    def build_G(k, mode):
        # mode 0: G_24 (d^+ in [1,3]), mode 1: G_24' (d^+ in [2,3]), mode 2: G_48 (d^+ == 3 regular, k=4)
        n = 12 * k
        out = [set() for _ in range(n)]
        for i in range(k):
            b = 12 * i
            nh1 = 12 * ((i + 1) % k)
            nh2 = 12 * ((i + 2) % k)
            nh3 = 12 * ((i + 3) % k)
            h, a, bb, c = b, b + 1, b + 2, b + 3
            out[h] |= {a, bb, c}
            out[a] |= {b + 4, b + 5, nh1}
            out[bb] |= {b + 6, b + 7, nh1}
            out[c] |= {b + 4, b + 6, nh1}
            for j in range(4):
                u = b + 4 + j
                w = b + 8 + j
                out[u] |= {nh1, w}
                out[w].add(nh1)
                if mode == 1:
                    out[w].add(h)
                elif mode == 2:
                    out[u].add(nh2)
                    out[w] |= {nh2, nh3}
        return n, out

    for label, k, mode, exp_dmin, exp_dmax, exp_ms in [
        ("G_24", 2, 0, 1, 3, 2),
        ("G_24'", 2, 1, 2, 3, 2),
        ("G_48", 4, 2, 3, 3, 3),
    ]:
        n, out = build_G(k, mode)
        inn = build_in(n, out)
        # Oriented check
        for u in range(n):
            for v in out[u]:
                assert u not in out[v], f"{label} has digon {u}<->{v}"
        assert is_strongly_connected(n, out, inn), f"{label} not SC"
        dmin = min(len(out[u]) for u in range(n))
        dmax = max(len(out[u]) for u in range(n))
        assert (dmin, dmax) == (exp_dmin, exp_dmax)
        min_sd = min(len(clow_sets(n, out, inn, v)[0]) - len(out[v]) for v in range(n))
        min_ms = min(clow_sets(n, out, inn, v)[4] for v in range(n))
        assert min_sd == 1 and min_ms == exp_ms, f"{label}: min_sd={min_sd}, min_ms={min_ms}"
        print(f"[PASS] Theorem 2.4 witness {label} (n={n}, ori, SC, d+ in [{dmin},{dmax}]): min(|S|-d+)={min_sd}, min(margin_strict)={min_ms}")


if __name__ == "__main__":
    test_suite_1()
    test_suite_2()
    print("\nALL EXACT VERIFICATION SUITES PASSED (EXIT CODE 0).")
