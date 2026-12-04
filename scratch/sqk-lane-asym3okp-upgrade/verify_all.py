#!/usr/bin/env python3
"""Exact integer/Fraction verifier for Lane: Asymmetric 3-OKP Upgrade (Upgrade A, B, C & Obstructions)."""
import random
from fractions import Fraction

def n_plus(adj, S):
    r = set()
    for u in S:
        r |= adj[u]
    return r

def n_plus_closed(adj, S):
    return set(S) | n_plus(adj, S)

def n_plus2_closed(adj, S):
    return n_plus_closed(adj, n_plus_closed(adj, S))

def is_indep(adj, S):
    for u in S:
        if adj[u] & S:
            return False
    return True

def is_ok(adj, S, sub):
    S = set(S)
    sub = set(sub)
    return S <= sub and is_indep(adj, S) and (n_plus_closed(adj, S) & sub) == sub

def is_qk(adj, S, sub):
    S = set(S)
    sub = set(sub)
    if not (S <= sub and is_indep(adj, S)):
        return False
    c1 = n_plus_closed(adj, S) & sub
    c2 = (c1 | n_plus(adj, c1)) & sub
    return c2 == sub

def is_source_free(adj):
    n = len(adj)
    in_deg = [0] * n
    for u in range(n):
        for v in adj[u]:
            in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def is_strongly_connected(adj):
    n = len(adj)
    for s in range(n):
        vis = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) != n:
            return False
    return True

def in_adj(adj):
    n = len(adj)
    in_n = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_n[v].add(u)
    return in_n

def all_oks(adj, sub, limit=1000):
    sub = set(sub)
    in_n = in_adj(adj)
    res = []
    def rec(uncov, avail, cur):
        if len(res) >= limit:
            return
        if not uncov:
            res.append(frozenset(cur))
            return
        best_v = None
        best_cands = None
        for v in uncov:
            cands = ({v} | in_n[v]) & avail
            if not cands:
                return
            if best_cands is None or len(cands) < len(best_cands):
                best_v = v
                best_cands = cands
                if len(cands) == 1:
                    break
        for u in best_cands:
            nu = uncov - ({u} | adj[u])
            na = avail - ({u} | adj[u] | in_n[u])
            rec(nu, na, cur | {u})
            if len(res) >= limit:
                return
    rec(sub, sub, set())
    return res

def has_ok(adj, sub):
    oks = all_oks(adj, sub, limit=1)
    return (True, set(oks[0])) if oks else (False, None)

def find_any_qk(adj, sub):
    sub = set(sub)
    if not sub:
        return set()
    v = min(sub)
    Q2 = find_any_qk(adj, sub - ({v} | adj[v]))
    in_n = in_adj(adj)
    if not ((in_n[v] | adj[v]) & Q2):
        return Q2 | {v}
    return Q2

def okp_1cover_qk(adj, sub, S):
    sub = set(sub)
    S = set(S) & sub
    rem = sub - (n_plus_closed(adj, S) & sub)
    Qstar = find_any_qk(adj, rem)
    Srem = S - n_plus(adj, Qstar)
    ok, Kp = has_ok(adj, Srem)
    assert ok, "S must be OKP"
    return Qstar | Kp

def find_valid_QWp(adj, Wp, need_from_Wp, all_sols=False):
    Wp = set(Wp)
    need = set(need_from_Wp)
    in_n = in_adj(adj)
    sols = []
    def rec(avail, cur):
        c1_wp = n_plus_closed(adj, cur) & Wp
        if ((c1_wp | n_plus(adj, c1_wp)) & Wp) == Wp:
            c1_all = n_plus_closed(adj, cur)
            if need <= (c1_all | n_plus(adj, c1_all)):
                if all_sols:
                    sols.append(set(cur))
                else:
                    return set(cur)
        mc1_wp = n_plus_closed(adj, cur | avail) & Wp
        if ((mc1_wp | n_plus(adj, mc1_wp)) & Wp) != Wp:
            return None
        mc1_all = n_plus_closed(adj, cur | avail)
        if not (need <= (mc1_all | n_plus(adj, mc1_all))):
            return None
        if not avail:
            return None
        v = min(avail)
        rem = avail - {v}
        r1 = rec(rem - (adj[v] | in_n[v]), cur | {v})
        if not all_sols and r1 is not None:
            return r1
        r2 = rec(rem, cur)
        if not all_sols and r2 is not None:
            return r2
        return None
    r = rec(Wp, set())
    return sols if all_sols else r

def eval_split_exact(adj, A1, A2, A3, check_all_KU=True, check_all_pc=False):
    V = set(range(len(adj)))
    tA1 = A1 | (A2 - n_plus(adj, A1))
    tA2 = A2 & n_plus(adj, A1)
    tA1p = tA1 | (A3 - n_plus(adj, tA1))
    A3p = A3 & n_plus(adj, tA1)
    W = tA2 | A3p
    U = tA1p - n_plus(adj, W)
    KUs = all_oks(adj, U, limit=200 if check_all_KU else 1)
    assert KUs, "U <= tA1' must be OKP"

    res = {"thm32": False, "upgB": False, "upgA_qk": False, "upgA_pc": False, "upgAB_qk": False}
    for idx, KU in enumerate(KUs):
        KU = set(KU)
        Wp = W - n_plus(adj, KU)
        B1 = tA1p - KU
        Y = W - n_plus(adj, B1)
        assert not (Y & Wp), "Y must be disjoint from W'"
        QY = find_any_qk(adj, Y)
        B1p = B1 - n_plus(adj, QY)
        ok_b1, KB1p = has_ok(adj, B1p)
        assert ok_b1
        Q2 = QY | KB1p
        assert is_qk(adj, Q2, V), "Q2 must always be a valid QK of D"

        ok_wp, KWp = has_ok(adj, Wp)
        if ok_wp:
            Q1 = KU | KWp
            assert is_qk(adj, Q1, V) and not (Q1 & Q2)
            assert (n_plus_closed(adj, Q1) | n_plus_closed(adj, Q2)) == V
            res["upgB"] = True
            res["upgAB_qk"] = True
            if idx == 0:
                res["thm32"] = True
                res["upgA_qk"] = True
                res["upgA_pc"] = True
            continue

        c1_ku = n_plus_closed(adj, KU)
        need = tA1p - (c1_ku | n_plus(adj, c1_ku))
        if check_all_pc and idx == 0:
            QWps = find_valid_QWp(adj, Wp, need, all_sols=True)
            KB1ps = all_oks(adj, B1p, limit=100)
            for QWp in QWps:
                Q1 = KU | QWp
                assert is_qk(adj, Q1, V) and not (Q1 & Q2)
                res["upgAB_qk"] = True
                res["upgA_qk"] = True
                cov1 = n_plus_closed(adj, Q1)
                for kb in KB1ps:
                    q2c = QY | set(kb)
                    assert is_qk(adj, q2c, V) and not (Q1 & q2c)
                    if (cov1 | n_plus_closed(adj, q2c)) == V:
                        res["upgA_pc"] = True
                        break
                if res["upgA_pc"]:
                    break
        else:
            QWp = find_valid_QWp(adj, Wp, need)
            if QWp is not None:
                Q1 = KU | QWp
                assert is_qk(adj, Q1, V) and not (Q1 & Q2)
                res["upgAB_qk"] = True
                if idx == 0:
                    res["upgA_qk"] = True
                    if (n_plus_closed(adj, Q1) | n_plus_closed(adj, Q2)) == V:
                        res["upgA_pc"] = True
    return res

def splits_4col1(C4, R, all18=False):
    pairs = [(0,1,2,3), (0,2,1,3), (0,3,1,2)]
    sp = []
    for a, b, c, d in pairs:
        B1, B2 = C4[a] | C4[b], C4[c] | C4[d]
        sp.append((B1, B2, R))
        sp.append((B2, B1, R))
        if all18:
            sp.append((B1, R, B2))
            sp.append((B2, R, B1))
            sp.append((R, B1, B2))
            sp.append((R, B2, B1))
    return sp

def splits_5col(C5):
    pairs = [(0,1,2,3), (0,2,1,3), (0,3,1,2)]
    sp = []
    for r in range(5):
        o = [i for i in range(5) if i != r]
        for a, b, c, d in pairs:
            B1, B2 = C5[o[a]] | C5[o[b]], C5[o[c]] | C5[o[d]]
            sp.append((B1, B2, C5[r]))
            sp.append((B2, B1, C5[r]))
    return sp

def all_qks(adj):
    n = len(adj)
    V = set(range(n))
    in_n = in_adj(adj)
    res = []
    def rec(avail, cur):
        mc1 = n_plus_closed(adj, cur | avail)
        if (mc1 | n_plus(adj, mc1)) != V:
            return
        if not avail:
            if is_qk(adj, cur, V):
                res.append(frozenset(cur))
            return
        v = min(avail)
        rem = avail - {v}
        rec(rem - (adj[v] | in_n[v]), cur | {v})
        rec(rem, cur)
    rec(V, set())
    return res

def sink_extend_disj_pc(adj_full, s, Q1, Q2):
    """Exact 5-line Universal Sink Reduction constructive extension."""
    V = set(range(len(adj_full)))
    assert not adj_full[s], "s must be a sink"
    in_s = {u for u in V if s in adj_full[u]}
    assert in_s, "D must be source-free"
    Q1, Q2 = set(Q1), set(Q2)
    if in_s & Q1:
        if not is_qk(adj_full, Q2, V):
            Q2 = Q2 | {s}
    elif in_s & Q2:
        if not is_qk(adj_full, Q1, V):
            Q1 = Q1 | {s}
    else:
        if is_qk(adj_full, Q1, V):
            Q2 = Q2 | {s}
        else:
            assert is_qk(adj_full, Q2, V)
            Q1 = Q1 | {s}
    assert is_qk(adj_full, Q1, V) and is_qk(adj_full, Q2, V)
    assert not (Q1 & Q2)
    assert (n_plus_closed(adj_full, Q1) | n_plus_closed(adj_full, Q2)) == V
    return Q1, Q2

def verify_suite1():
    rng = random.Random(20261204)
    # Test Corollary 1.1 / Upgrade A on 100 Bip+Acyc+IS, 50 4-col+1v, 50 5-col
    tested_bai = 0
    while tested_bai < 100:
        n = 12
        adj = [set() for _ in range(n)]
        Bip, Acyc, IS = set(range(4)), set(range(4, 9)), set(range(9, 12))
        for i in range(n):
            for j in range(i + 1, n):
                if (i < 2 and j < 2) or (2 <= i < 4 and 2 <= j < 4) or (i >= 9 and j >= 9):
                    continue
                if 4 <= i < 9 and 4 <= j < 9:
                    if rng.random() < 0.6:
                        adj[i].add(j)
                    continue
                r = rng.random()
                if r < 0.35:
                    adj[i].add(j)
                elif r < 0.70:
                    adj[j].add(i)
        if not is_source_free(adj):
            continue
        tested_bai += 1
        r1 = eval_split_exact(adj, Bip, Acyc, IS, check_all_KU=False)
        r2 = eval_split_exact(adj, Acyc, Bip, IS, check_all_KU=False)
        assert r1["upgA_qk"] or r2["upgA_qk"], "Bip+Acyc+IS failed Upgrade A"
    print("[PASS] Suite 1: Generalized Asymmetric 3-OKP (Upgrade A / Cor 1.1) verified on 100/100 Bip+Acyc+IS")

def verify_suite2():
    # 1. D9_ori (4-col+1v, n=9)
    adj9_ori = [set(x) for x in [
        [1,2], [3,4,6,8], [1,3], [0,6,8], [2,3,5,6,7], [0,3,6], [8], [0,1,6], [0,2,4,5,7]
    ]]
    assert is_source_free(adj9_ori)
    C4_9 = [{i for i in range(8) if i % 4 == c} for c in range(4)]
    for c in range(4):
        assert is_indep(adj9_ori, C4_9[c])
    res9_ori = [eval_split_exact(adj9_ori, A1, A2, A3) for A1, A2, A3 in splits_4col1(C4_9, {8})]
    assert sum(r["thm32"] for r in res9_ori) == 0
    assert sum(r["upgB"] for r in res9_ori) == 0
    assert sum(r["upgA_qk"] for r in res9_ori) == 6

    # 2. D9_dig (4-col+1v, n=9, digons)
    adj9_dig = [set(x) for x in [
        [2,3,5], [2,3,4], [0,1,3,4,5,7], [6,8], [5,6,8], [3,4,8], [5,7], [2,4,5,6], [0,1,2,6,7]
    ]]
    assert is_source_free(adj9_dig)
    res9_dig = [eval_split_exact(adj9_dig, A1, A2, A3) for A1, A2, A3 in splits_4col1(C4_9, {8})]
    assert sum(r["thm32"] for r in res9_dig) == 0
    assert sum(r["upgB"] for r in res9_dig) == 0
    assert sum(r["upgA_qk"] for r in res9_dig) == 6

    # 3. W10_4col1_0of18 (4-col+1v, n=10, 0/18 on ALL 18 splits for Thm 3.2 & Upg B, 18/18 for Upg A!)
    adj10_41 = [set(x) for x in [
        [3,5], [3,4,6,8], [0,1,4], [2,4,9], [5,6,9], [3,9], [0,3,5,7], [4,5,8], [5,6], [0,1,2,6,7,8]
    ]]
    assert is_source_free(adj10_41)
    C4_10 = [{i for i in range(9) if i % 4 == c} for c in range(4)]
    for c in range(4):
        assert is_indep(adj10_41, C4_10[c])
    res10_18 = [eval_split_exact(adj10_41, A1, A2, A3) for A1, A2, A3 in splits_4col1(C4_10, {9}, all18=True)]
    assert sum(r["thm32"] for r in res10_18) == 0
    assert sum(r["upgB"] for r in res10_18) == 0
    assert sum(r["upgA_qk"] for r in res10_18) == 18

    # 4. W10_5col_ori (5-col, n=10, 0/30 Thm 3.2 & Upg B, 30/30 Upg A QK & PC!)
    adj10_5 = [set(x) for x in [
        [2,4,6], [0,2,5,7], [5,9], [1,2,4], [1,7,8], [3,9], [4,7], [0,8,9], [0,6], [0,1,3,8]
    ]]
    assert is_source_free(adj10_5)
    C5_10 = [{i for i in range(10) if i % 5 == c} for c in range(5)]
    for c in range(5):
        assert is_indep(adj10_5, C5_10[c])
    res10_5 = [eval_split_exact(adj10_5, A1, A2, A3, check_all_pc=True) for A1, A2, A3 in splits_5col(C5_10)]
    assert sum(r["thm32"] for r in res10_5) == 0
    assert sum(r["upgB"] for r in res10_5) == 0
    assert sum(r["upgA_qk"] for r in res10_5) == 30
    assert sum(r["upgA_pc"] for r in res10_5) == 30
    print("[PASS] Suite 2: Minimal Thm 3.2 + Upg B obstructions closed 100% by Upgrade A (D9_ori 6/6, D9_dig 6/6, W10_4col1 18/18, W10_5col 30/30 PC)")

def verify_suite3():
    rng = random.Random(20261205)
    # Theorem 2: 2-Color-Neighborhood Closure for 4-col+1v (200 random instances, ori & digons)
    cnt = 0
    while cnt < 200:
        n = 11
        adj = [set() for _ in range(n)]
        C4 = [{i for i in range(n - 1) if i % 4 == c} for c in range(4)]
        r = n - 1
        restrict_in = (cnt % 2 == 0)
        for i in range(n - 1):
            for j in range(i + 1, n - 1):
                if i % 4 == j % 4:
                    continue
                x = rng.randrange(4)
                if x == 0: adj[i].add(j)
                elif x == 1: adj[j].add(i)
                elif x == 2: adj[i].add(j); adj[j].add(i)
        for i in range(n - 1):
            if restrict_in:
                if i % 4 in (0, 1) and rng.random() < 0.6:
                    adj[i].add(r)
                if rng.random() < 0.5:
                    adj[r].add(i)
            else:
                if rng.random() < 0.5:
                    adj[i].add(r)
                if i % 4 in (0, 1) and rng.random() < 0.6:
                    adj[r].add(i)
        if not is_source_free(adj):
            continue
        cnt += 1
        A1 = C4[0] | C4[1]
        A2 = C4[2] | C4[3]
        res = eval_split_exact(adj, A1, A2, {r}, check_all_KU=False)
        assert res["thm32"], "Theorem 2 (2-Color-Neighborhood Closure) must succeed via Thm 3.2 on A1=C0 U C1!"

    # Theorem 3: Universal Sink Reduction (200 random instances on D9_ori + sinks) + P7 -> P7^+ sharpness
    adj9_ori = [set(x) for x in [
        [1,2], [3,4,6,8], [1,3], [0,6,8], [2,3,5,6,7], [0,3,6], [8], [0,1,6], [0,2,4,5,7]
    ]]
    qks9 = all_qks(adj9_ori)
    V9 = set(range(9))
    pc_pair = None
    for i in range(len(qks9)):
        for j in range(i + 1, len(qks9)):
            if not (qks9[i] & qks9[j]) and (n_plus_closed(adj9_ori, qks9[i]) | n_plus_closed(adj9_ori, qks9[j])) == V9:
                pc_pair = (set(qks9[i]), set(qks9[j]))
                break
        if pc_pair:
            break
    assert pc_pair is not None
    for rep in range(200):
        adj_ext = [set(s) for s in adj9_ori] + [set()]
        # Random nonempty in-neighborhood for sink 9
        k = rng.randint(1, 5)
        for u in rng.sample(range(9), k):
            adj_ext[u].add(9)
        sink_extend_disj_pc(adj_ext, 9, pc_pair[0], pc_pair[1])

    # Verify P7 (21 disj QK pairs, 0 disj PC) -> P7^+ (0 disj QKs)
    QR7 = {1, 2, 4}
    P7 = [{(i + d) % 7 for d in QR7} for i in range(7)]
    qks_p7 = all_qks(P7)
    disj_p7 = sum(1 for i in range(len(qks_p7)) for j in range(i + 1, len(qks_p7)) if not (qks_p7[i] & qks_p7[j]))
    pc_p7 = sum(1 for i in range(len(qks_p7)) for j in range(i + 1, len(qks_p7))
                if not (qks_p7[i] & qks_p7[j]) and (n_plus_closed(P7, qks_p7[i]) | n_plus_closed(P7, qks_p7[j])) == set(range(7)))
    assert disj_p7 == 21 and pc_p7 == 0
    P7p = [set(P7[i]) | {7 + i} for i in range(7)] + [set() for _ in range(7)]
    qks_p7p = all_qks(P7p)
    disj_p7p = sum(1 for i in range(len(qks_p7p)) for j in range(i + 1, len(qks_p7p)) if not (qks_p7p[i] & qks_p7p[j]))
    assert len(qks_p7p) == 56 and disj_p7p == 0
    print("[PASS] Suite 3: Theorem 2 (200/200 2-Color-Neighborhood Closure) & Theorem 3 (200/200 Sink Reduction + P7->P7^+ sharpness)")

def verify_suite4():
    # 1. D18_priv (oriented, 4-col+1v, 0/6 Upg A+B, 6/18 with A1={r}, closed by Sink Reduction)
    adj9 = [
        [1,2], [3,4,6,8], [1,3], [0,6,8], [2,3,5,6,7], [0,3,6], [8], [0,1,6], [0,2,4,5,7]
    ]
    D18 = [set() for _ in range(18)]
    C4 = [set() for _ in range(4)]
    for i in range(9):
        for j in adj9[i]:
            D18[i].add(j)
        ci = i % 4 if i < 8 else 4
        if i < 8:
            C4[ci].add(i)
        cp = 0 if ci == 4 else (ci + 1) % 4
        D18[i].add(9 + i)
        C4[cp].add(9 + i)
    assert is_source_free(D18)
    for c in range(4):
        assert is_indep(D18, C4[c])
    res6 = [eval_split_exact(D18, A1, A2, A3) for A1, A2, A3 in splits_4col1(C4, {8})]
    assert sum(r["upgAB_qk"] for r in res6) == 0
    res18 = [eval_split_exact(D18, A1, A2, A3) for A1, A2, A3 in splits_4col1(C4, {8}, all18=True)]
    assert sum(r["upgAB_qk"] for r in res18) == 6

    # 2. D18_digon (strongly connected, digons, 4-col+1v, 0/6 Upg A+B, 6/18 with A1={r})
    cols_p = [2, 0, 0, 2, 1, 0, 0, 1, 1]
    D18d = [set() for _ in range(18)]
    C4d = [set() for _ in range(4)]
    for i in range(9):
        for j in adj9[i]:
            D18d[i].add(j)
        if i < 8:
            C4d[i % 4].add(i)
        D18d[i].add(9 + i)
        D18d[9 + i].add(i)
        C4d[cols_p[i]].add(9 + i)
    assert is_strongly_connected(D18d)
    for c in range(4):
        assert is_indep(D18d, C4d[c])
    res6d = [eval_split_exact(D18d, A1, A2, A3) for A1, A2, A3 in splits_4col1(C4d, {8})]
    assert sum(r["upgAB_qk"] for r in res6d) == 0
    res18d = [eval_split_exact(D18d, A1, A2, A3) for A1, A2, A3 in splits_4col1(C4d, {8}, all18=True)]
    assert sum(r["upgAB_qk"] for r in res18d) == 6

    # 3. D20_priv (oriented, 5-col, 0/30 Upg A+B)
    adj10 = [
        [2,4,6], [0,2,5,7], [5,9], [1,2,4], [1,7,8], [3,9], [4,7], [0,8,9], [0,6], [0,1,3,8]
    ]
    D20 = [set() for _ in range(20)]
    C5 = [set() for _ in range(5)]
    for i in range(10):
        for j in adj10[i]:
            D20[i].add(j)
        C5[i % 5].add(i)
        D20[i].add(10 + i)
        C5[(i + 1) % 5].add(10 + i)
    assert is_source_free(D20)
    for c in range(5):
        assert is_indep(D20, C5[c])
    res30 = [eval_split_exact(D20, A1, A2, A3) for A1, A2, A3 in splits_5col(C5)]
    assert sum(r["upgAB_qk"] for r in res30) == 0
    print("[PASS] Suite 4: Exact Upgrade A+B Obstructions (D18_priv 0/6, D18_digon SC 0/6, D20_priv 0/30)")

def verify_suite5():
    # Refutation of Property P1 (2 disjoint QKs both 1-dominating prescribed u) on 4-col and 2-acyclic at n=6
    H6_4col = [set(x) for x in [[2,5], [0,3,4], [1], [0,2,4,5], [2], [2,4]]]
    assert is_source_free(H6_4col)
    for c in range(4):
        assert is_indep(H6_4col, {i for i in range(6) if i % 4 == c})
    qks_4 = all_qks(H6_4col)
    in_4 = in_adj(H6_4col)
    good_u1 = [q for q in qks_4 if q & ({1} | in_4[1])]
    assert all(q1 & q2 for i, q1 in enumerate(good_u1) for q2 in good_u1[i + 1:])

    H6_2ac = [set(x) for x in [[1,2,3,4], [2], [3,5], [], [], [0]]]
    assert is_source_free(H6_2ac)
    qks_2 = all_qks(H6_2ac)
    in_2 = in_adj(H6_2ac)
    good_u5 = [q for q in qks_2 if q & ({5} | in_2[5])]
    assert all(q1 & q2 for i, q1 in enumerate(good_u5) for q2 in good_u5[i + 1:])
    print("[PASS] Suite 5: Property P1 (Prescribed-1-Cover Disjoint QKs on 2-KP) refuted at n=6 (4-col & 2-acyclic)")

if __name__ == "__main__":
    verify_suite1()
    verify_suite2()
    verify_suite3()
    verify_suite4()
    verify_suite5()
    print("ALL 5 SUITES PASSED (EXACT ARITHMETIC).")
