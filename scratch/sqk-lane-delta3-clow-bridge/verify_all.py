#!/usr/bin/env python3
"""Exact integer/Fraction verification for Lane 97 (Delta <= 3 Clow Conj 5.1 & Sim Bridge)."""

from fractions import Fraction
import random
import sys


def build_in_adj(n, out_adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            assert u != v, f"Self-loop at {u}"
            in_adj[v].add(u)
    return in_adj


def clow_stats(n, out_adj):
    in_adj = build_in_adj(n, out_adj)
    stats = []
    for v in range(n):
        np_v = out_adj[v] | {v}
        S = {u for u in range(n) if u not in np_v and in_adj[u].issubset(np_v)}
        nplus_S = set()
        for u in S:
            nplus_S |= out_adj[u]
        v_in = v in nplus_S
        E = (out_adj[v] | nplus_S) - {v}
        m_str = len(E) - len(S) - 1
        m_t1 = m_str + (2 if v_in else 0)
        stats.append({
            "d_in": len(in_adj[v]),
            "d_out": len(out_adj[v]),
            "S": S,
            "E": E,
            "v_in": v_in,
            "m_str": m_str,
            "m_t1": m_t1,
        })
    return stats


def check_suite1_full_fan_in_and_oriented_delta0():
    rng = random.Random(9701)
    checked_ori = 0
    checked_dig = 0
    for trial in range(1200):
        oriented = (trial < 600)
        n = rng.choice([6, 7, 8, 9, 10, 12, 14])
        out_adj = [set() for _ in range(n)]
        for i in range(n):
            out_adj[i].add((i + 1) % n)
            out_adj[i].add((i + 2) % n)
        for i in range(n):
            if rng.random() < 0.5:
                j = rng.randrange(n)
                if j != i and j not in out_adj[i] and (not oriented or i not in out_adj[j]):
                    out_adj[i].add(j)
        st = clow_stats(n, out_adj)
        # Verify Full-Fan-In Drop Lemma & Containment Lemma
        for v in range(n):
            if st[v]["m_t1"] <= -1:
                for x in out_adj[v]:
                    if out_adj[x].issubset(st[v]["S"]):
                        assert len(st[x]["S"]) <= len(st[v]["S"]) - st[v]["d_out"]
                        assert len(st[x]["S"]) - st[x]["d_out"] <= len(st[v]["S"]) - st[v]["d_out"] - 2
            if not st[v]["v_in"]:
                for u in st[v]["S"]:
                    if out_adj[u].issubset(out_adj[v]):
                        in_adj = build_in_adj(n, out_adj)
                        allowed = (st[v]["S"] - {u}) | ({v} if in_adj[v].issubset(out_adj[u]) else set())
                        assert st[u]["S"].issubset(allowed)
        if oriented:
            checked_ori += 1
            delta_star = min(len(st[v]["S"]) - st[v]["d_out"] for v in range(n))
            if delta_star <= 0:
                assert max(st[v]["m_t1"] for v in range(n)) >= 0
        else:
            checked_dig += 1
    print(f"[PASS] Suite 1: Full-Fan-In Drop, Containment Lemma, & Oriented Delta*<=0 ({checked_ori} ori, {checked_dig} dig)")


def check_suite2_bmax1_11_digons():
    rng = random.Random(9702)
    tested = 0
    for trial in range(2500):
        nw = rng.choice([4, 5, 6, 7, 8, 9, 10])
        nz = rng.randint(1, nw)
        n = nw + nz
        out_adj = [set() for _ in range(n)]
        # Cycle on W
        for i in range(nw):
            out_adj[i].add((i + 1) % nw)
        # Attach sinks with b(v) <= 1
        parents = list(range(nw))
        rng.shuffle(parents)
        for z_idx in range(nz):
            out_adj[parents[z_idx]].add(nw + z_idx)
        # Force vertex 0 to have (a(0), b(0)) = (1, 1)
        if not any(y >= nw for y in out_adj[0]):
            out_adj[0].add(nw)
        # Add extra arcs on vertices 1..nw-1 respecting d+<=3, b<=1 (digons allowed!)
        for i in range(1, nw):
            target = rng.randint(1, 3)
            for _ in range(20):
                if len(out_adj[i]) >= target:
                    break
                j = rng.randrange(n)
                if j == i or j in out_adj[i]:
                    continue
                if j >= nw and any(y >= nw for y in out_adj[i]):
                    continue
                out_adj[i].add(j)
        # Verify valid b_max=1, a(v)>=1, source-free, and s=0 has (1,1)
        in_adj = build_in_adj(n, out_adj)
        if any(len(in_adj[v]) == 0 for v in range(n)):
            continue
        assert len([y for y in out_adj[0] if y < nw]) == 1
        assert len([y for y in out_adj[0] if y >= nw]) == 1
        st = clow_stats(n, out_adj)
        x = [y for y in out_adj[0] if y < nw][0]
        local_set = {0, x} | out_adj[x]
        assert any(st[u]["m_t1"] >= 0 for u in local_set if u < nw), "Theorem 1.3 failed!"
        tested += 1
    print(f"[PASS] Suite 2: Complete (a(s),b(s))=(1,1) Elimination for b_max=1, Digons Allowed ({tested} instances)")


def check_suite3_target1_refutations():
    # 3a. n=7 digon witness refuting strict argmin |S(v)| (rescued by v_in for t=1)
    g7 = [{3, 5}, {2, 5}, {1, 3, 5}, {4, 5}, {2, 5}, {0, 2, 6}, {3, 5}]
    st7 = clow_stats(7, g7)
    assert all(1 <= s["d_in"] and 2 <= s["d_out"] <= 3 for s in st7)
    min_s7 = min(len(s["S"]) for s in st7)
    assert min_s7 == 2 and len(st7[3]["S"]) == 2
    assert st7[3]["m_str"] == -1 and st7[3]["v_in"] is True and st7[3]["m_t1"] == 1

    # 3b. n=9 digon out-twin witness refuting argmin |S(v)| for Clow t=1
    g9 = [
        {4, 6}, {4, 7, 8}, {4, 6}, {4, 7, 8},
        {2, 5, 8}, {4, 6}, {0, 4}, {6, 8}, {1, 3, 4}
    ]
    st9 = clow_stats(9, g9)
    assert all(1 <= s["d_in"] and 2 <= s["d_out"] <= 3 for s in st9)
    min_s9 = min(len(s["S"]) for s in st9)
    assert min_s9 == 2
    for v in (0, 2, 5):
        assert len(st9[v]["S"]) == 2 and st9[v]["m_t1"] == -1
    # Yet argmin (|S|-d+) picks v=4 with m_t1 = +3
    dstar9 = min(len(s["S"]) - s["d_out"] for s in st9)
    assert dstar9 == -1 and len(st9[4]["S"]) - st9[4]["d_out"] == -1 and st9[4]["m_t1"] == 3

    # 3c. n=18 oriented witness refuting sum d^-(v)^2 * m_t1(v) >= 0 (sum = -114)
    g18 = [
        {14, 15}, {6, 13}, {4, 13}, {2, 13}, {7, 12, 13}, {6, 13, 16},
        {9, 11, 13}, {13, 15}, {0, 5}, {2, 13}, {8, 15, 17}, {2, 13},
        {13, 15}, {0, 10}, {5, 10}, {6, 13, 16}, {1, 3, 13}, {0, 5}
    ]
    st18 = clow_stats(18, g18)
    for u in range(18):
        for v in g18[u]:
            assert u not in g18[v], "g18 must be oriented"
    assert all(1 <= s["d_in"] and 2 <= s["d_out"] <= 3 for s in st18)
    sum_d2_t1 = sum((s["d_in"] ** 2) * s["m_t1"] for s in st18)
    assert sum_d2_t1 == -114, f"Expected -114, got {sum_d2_t1}"

    # 3d. n=8 oriented witness refuting sum d^-(v) * m_t1(v) >= 0 (sum = -2)
    g8 = [{1, 3, 6}, {4, 5}, {0, 5}, {4, 5}, {2, 7}, {0, 4}, {4, 5}, {0, 5}]
    st8 = clow_stats(8, g8)
    for u in range(8):
        for v in g8[u]:
            assert u not in g8[v], "g8 must be oriented"
    assert all(1 <= s["d_in"] and 2 <= s["d_out"] <= 3 for s in st8)
    sum_d1_t1 = sum(s["d_in"] * s["m_t1"] for s in st8)
    assert sum_d1_t1 == -2, f"Expected -2, got {sum_d1_t1}"

    # 3e. n=7 oriented witness refuting argmin_{v in W} |S(v)| for b_max=1
    g7_b1 = [{1, 3, 5}, {2, 3}, {0, 3}, {4}, {0, 1, 6}, set(), set()]
    st7_b1 = clow_stats(7, g7_b1)
    for u in range(7):
        for v in g7_b1[u]:
            assert u not in g7_b1[v]
    min_s_w = min(len(st7_b1[v]["S"]) for v in range(5))
    assert min_s_w == 1 and len(st7_b1[3]["S"]) == 1 and st7_b1[3]["m_t1"] == -1

    print("[PASS] Suite 3: All 5 Target 1 Sharp Refutation Witnesses verified exactly")


def exact_slack_decomposition(n, out_adj):
    in_adj = build_in_adj(n, out_adj)
    st = clow_stats(n, out_adj)
    V1 = {v for v in range(n) if len(in_adj[v]) == 1}
    total_def = sum(st[r]["d_out"] + 1 - len(st[r]["S"]) for r in range(n))
    slacks = []
    for s in range(n):
        c_s = sum(1 for r in range(n) if s in st[r]["S"])
        alpha_s = len(in_adj[s] & V1)
        sl = (1 if s in V1 else 0) - alpha_s + len(in_adj[s]) + 1 - c_s
        assert sl >= 0, f"Negative slack at {s}: {sl}"
        slacks.append(sl)
    v1_surplus = sum(len(out_adj[v]) - 1 for v in V1)
    assert total_def == sum(slacks) + v1_surplus
    return total_def, slacks, v1_surplus


def check_suite4_slack_and_d2_bmax1_closure():
    rng = random.Random(9704)
    # 4a. Verify H_k (k=2,3) has exact total_deficit == 0
    for k in (2, 3):
        n = 4 * k
        out_adj = [set() for _ in range(n)]
        for i in range(k):
            w = 4 * i
            wnext = 4 * ((i + 1) % k)
            for j in (1, 2, 3):
                out_adj[w].add(w + j)
                out_adj[w + j].add(wnext)
        td, _, _ = exact_slack_decomposition(n, out_adj)
        assert td == 0, f"Expected H_{k} total_deficit=0, got {td}"

    # 4b. Verify total_deficit(D') >= 4 for all Delta^-(D') = 2 (V2 != empty)
    checked_d2 = 0
    for _ in range(600):
        n = rng.choice([3, 4, 5, 6, 7, 8, 9, 10])
        out_adj = [set() for _ in range(n)]
        for i in range(n):
            out_adj[i].add((i + 1) % n)
        for _ in range(rng.randint(1, n)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v and v not in out_adj[u] and sum(1 for x in range(n) if v in out_adj[x]) < 2:
                out_adj[u].add(v)
        in_adj = build_in_adj(n, out_adj)
        if max(len(in_adj[v]) for v in range(n)) == 2:
            td, _, _ = exact_slack_decomposition(n, out_adj)
            assert td >= 4, f"Delta^-=2 had total_deficit={td} < 4!"
            checked_d2 += 1

    # 4c. Verify Theorem 2.1: Delta^-(D) <= 3 with d^-(z) >= 2 and b_max <= 1
    checked_thm21 = 0
    for _ in range(600):
        nw = rng.choice([5, 6, 7, 8, 9, 10])
        out_w = [set() for _ in range(nw)]
        for i in range(nw):
            out_w[i].add((i + 1) % nw)
        for _ in range(rng.randint(nw, 2 * nw)):
            u, v = rng.randrange(nw), rng.randrange(nw)
            if u != v and v not in out_w[u] and sum(1 for x in range(nw) if v in out_w[x]) < 3:
                out_w[u].add(v)
        exact_slack_decomposition(nw, out_w)
        # Attach sinks z with d^-(z) in {2, 3} and b_max <= 1 (pairwise disjoint parent sets!)
        avail = list(range(nw))
        rng.shuffle(avail)
        out_d = [set(s) for s in out_w]
        idx = 0
        nz = 0
        while idx + 2 <= nw:
            deg = rng.choice([2, 2, 3])
            if idx + deg > nw:
                deg = 2
            z = nw + nz
            out_d.append(set())
            for p in avail[idx:idx + deg]:
                out_d[p].add(z)
            idx += deg
            nz += 1
        n = nw + nz
        st_d = clow_stats(n, out_d)
        lhs = sum(len(st_d[r]["S"]) - st_d[r]["d_out"] - 1 for r in range(nw))
        assert lhs < 0, f"Theorem 2.1 sum not < 0: {lhs}"
        assert min(len(st_d[r]["S"]) - st_d[r]["d_out"] for r in range(nw)) <= 0
        checked_thm21 += 1

    print(f"[PASS] Suite 4: Exact Slack Identity, H_2/H_3 (td=0), Delta^-=2 (td>=4, {checked_d2} inst), & Thm 2.1 d^-(z)>=2 b_max<=1 ({checked_thm21} inst)")


def is_qk(n, out_adj, Q):
    for u in Q:
        for v in Q:
            if v in out_adj[u]:
                return False
    np_q = set(Q)
    for u in Q:
        np_q |= out_adj[u]
    n2_q = set(np_q)
    for u in np_q:
        n2_q |= out_adj[u]
    return len(n2_q) == n


def verify_sim_certificate(n, out_adj, dist):
    """Verify dist = list of (Q_set, Fraction weight) satisfies Sim(D') exactly."""
    assert sum(w for _, w in dist) == Fraction(1, 1)
    for Q, w in dist:
        assert w >= 0
        assert is_qk(n, out_adj, Q), f"{Q} is not a QK!"
    exp_sz = sum(w * len(Q) for Q, w in dist)
    assert exp_sz <= Fraction(n, 2), f"E[|Q|]={exp_sz} > {n}/2"
    for u in range(n):
        cov = Fraction(0, 1)
        for Q, w in dist:
            np_q = set(Q)
            for q in Q:
                np_q |= out_adj[q]
            if u in np_q:
                cov += w
        assert cov >= Fraction(1, 2), f"Pr[{u} in N^+[Q]]={cov} < 1/2"


def check_suite5_sim_certificates():
    # 5a. Paley T_7 exact Sim(T_7) certificate
    t7 = [{(i + q) % 7 for q in (1, 2, 4)} for i in range(7)]
    dist_t7 = [({i}, Fraction(1, 7)) for i in range(7)]
    verify_sim_certificate(7, t7, dist_t7)

    # 5b. K_4^{<->} exact Sim certificate
    k4 = [{j for j in range(4) if j != i} for i in range(4)]
    dist_k4 = [({i}, Fraction(1, 4)) for i in range(4)]
    verify_sim_certificate(4, k4, dist_k4)

    # 5c. Constructive 2-disjoint-QK Sim(D') proof on 300 random source-free bipartite (OKP) digraphs
    rng = random.Random(9705)
    tested_okp = 0
    for _ in range(300):
        na = rng.randint(2, 6)
        nb = rng.randint(2, 6)
        n = na + nb
        out_adj = [set() for _ in range(n)]
        # Ensure source-free bipartite: every b in B has an in-neighbor in A, every a in A has an in-neighbor in B
        for b in range(na, n):
            out_adj[rng.randrange(na)].add(b)
        for a in range(na):
            out_adj[na + rng.randrange(nb)].add(a)
        for a in range(na):
            for b in range(na, n):
                if rng.random() < 0.3:
                    out_adj[a].add(b)
                if rng.random() < 0.3:
                    out_adj[b].add(a)
        # For any source-free bipartite digraph, A and B are out-kernels of D' (and disjoint!)
        K1 = set(range(na))
        K2 = set(range(na, n))
        verify_sim_certificate(n, out_adj, [(K1, Fraction(1, 2)), (K2, Fraction(1, 2))])
        tested_okp += 1

    # 5d. Constructive 2-disjoint-QK Sim(D') proof on 200 random symmetric (undirected, OKP!) digraphs
    tested_sym = 0
    for _ in range(200):
        n = rng.randint(4, 12)
        out_adj = [set() for _ in range(n)]
        # Start with a cycle so every vertex has degree >= 2 (source-free)
        for i in range(n):
            j = (i + 1) % n
            out_adj[i].add(j)
            out_adj[j].add(i)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.25:
                    out_adj[i].add(j)
                    out_adj[j].add(i)
        # Greedy maximal independent set = out-kernel K1 of D'
        K1 = set()
        for v in range(n):
            if not (out_adj[v] & K1):
                K1.add(v)
        # Greedy maximal independent set of D' - K1 = out-kernel K2 of D' - K1
        K2 = set()
        for v in range(n):
            if v not in K1 and not (out_adj[v] & K2):
                K2.add(v)
        assert K1.isdisjoint(K2)
        verify_sim_certificate(n, out_adj, [(K1, Fraction(1, 2)), (K2, Fraction(1, 2))])
        tested_sym += 1

    print(f"[PASS] Suite 5: Exact Fraction Sim(D') Certificates (Paley T_7, K_4^{{<->}}, {tested_okp} bipartite, {tested_sym} symmetric OKP)")


if __name__ == "__main__":
    check_suite1_full_fan_in_and_oriented_delta0()
    check_suite2_bmax1_11_digons()
    check_suite3_target1_refutations()
    check_suite4_slack_and_d2_bmax1_closure()
    check_suite5_sim_certificates()
    print("ALL 5 EXACT VERIFICATION SUITES PASSED.")
    sys.exit(0)
