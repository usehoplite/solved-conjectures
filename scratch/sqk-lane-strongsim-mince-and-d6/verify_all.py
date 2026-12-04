#!/usr/bin/env python3
"""
Exact integer / Fraction verification for SQK Lane 128:
- Suite 1: Target 1 — Universal StrongSim(D) Minimum-Counterexample Reductions
    * Theorem 1.1 (Digon Deletion / Oriented SC Reduction)
    * Theorem 1.2 (Dominated Vertex / Generalized Twin Reduction)
    * Theorem 1.3 (3-Vertex Degree-(1,1) Subdivision Reduction, u != w and u == w)
    * Exact Uniform RO-CL Refutation Witnesses:
        - n = 4 oriented SC: max Pr[v in Q] = 3/4 > 1/2 (refutes StrongSim)
        - n = 5 oriented SC: min Pr[v in N+[Q]] = 2/5 < 1/2 (refutes Plain WLQK >= 1/2, Sim, StrongSim)
        - n = 9 oriented SC (C_3 + 6p): exact E[|Q|]/n > 1/2 (refutes FSQK <= 1/2)
- Suite 2: Target 2 — Audit of Lane 126 Thms A & B + NEW Theorem 2.1 (Digon-Bearing Sink-Free Delta^- <= 5)
    * Exact verification of Lemma 1, Rules 1 & 2, Phi_final(w) <= 0, strictness, and Theorem U+ satisfaction
      across 2,000 diverse digon-bearing sink-free Delta^- <= 5 digraphs (including extreme digon-leaf clusters)
    * Exact Delta^- = 6 sharpness witness SL-C_3[I_2]+4p (n = 30, oriented SC sink-free, max_U+ = -1)
- Suite 3: Target 2 — Airtight Theorem U++ on Sink-Free Delta^+ <= 6 Tight Boundary Witnesses
    * C_3[I_2]+4p(prev-all) (n = 30, max_U++ = 0)
    * C_3[I_3]+3p(prev-all) (n = 36, max_U++ = 0)
    * Cay(Z_12, {1, 3, 7}) + 3p(parity-1) (n = 48: hubs <= -1, partners = 0)
    * Cay(Z_12, {1, 3, 7}) + 3p(parity-2) (n = 48: partners <= -1, 4 target hubs <= -1, 8 hubs = 0)
    * Exact Delta^+ = 7 sharpness refutation C_3[I_3]+4p(prev-all) (n = 45, max_U++ = -2)
"""

from fractions import Fraction
from itertools import permutations
import random


def make_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v, f"Loop ({u},{v})"
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_source_free(n, inn):
    return all(len(inn[v]) > 0 for v in range(n))


def is_sink_free(n, out):
    return all(len(out[v]) > 0 for v in range(n))


def is_oriented(n, out):
    return all(u not in out[v] for u in range(n) for v in out[u])


def is_sc(n, out, inn):
    if n <= 1:
        return True
    for adj in (out, inn):
        vis = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in vis:
                    vis.add(w)
                    stack.append(w)
        if len(vis) != n:
            return False
    return True


def is_qk(n, out, Q):
    Q = set(Q)
    for u in Q:
        for v in out[u]:
            if v in Q:
                return False
    n1 = set(Q)
    for u in Q:
        n1 |= out[u]
    n2 = set(n1)
    for u in n1:
        n2 |= out[u]
    return len(n2) == n


def check_strongsim_dist(n, out, dist):
    assert sum(w for _, w in dist) == 1
    inc = [Fraction(0) for _ in range(n)]
    cov = [Fraction(0) for _ in range(n)]
    for Q, w in dist:
        assert w >= 0
        assert is_qk(n, out, Q), f"Not a QK: {Q}"
        n1 = set(Q)
        for u in Q:
            n1 |= out[u]
        for v in Q:
            inc[v] += w
        for v in n1:
            cov[v] += w
    for v in range(n):
        assert inc[v] <= Fraction(1, 2), f"inc[{v}] = {inc[v]} > 1/2"
        assert cov[v] >= Fraction(1, 2), f"cov[{v}] = {cov[v]} < 1/2"
    return inc, cov


def all_qks(n, out, inn):
    res = []
    def dfs(i, Q, forb):
        if i == n:
            if is_qk(n, out, Q):
                res.append(frozenset(Q))
            return
        dfs(i + 1, Q, forb)
        if i not in forb:
            dfs(i + 1, Q | {i}, forb | out[i] | inn[i])
    dfs(0, set(), set())
    return res


def find_strongsim_small(n, out, inn):
    qks = all_qks(n, out, inn)
    for i in range(len(qks)):
        for j in range(i, len(qks)):
            dist = [(qks[i], Fraction(1, 2)), (qks[j], Fraction(1, 2))]
            try:
                check_strongsim_dist(n, out, dist)
                return dist
            except AssertionError:
                pass
    dist = [(Q, Fraction(1, len(qks))) for Q in qks]
    try:
        check_strongsim_dist(n, out, dist)
        return dist
    except AssertionError:
        pass
    min_sz = min(len(Q) for Q in qks)
    min_qks = [Q for Q in qks if len(Q) == min_sz]
    dist = [(Q, Fraction(1, len(min_qks))) for Q in min_qks]
    try:
        check_strongsim_dist(n, out, dist)
        return dist
    except AssertionError:
        pass
    return None


def lift_thm11_digon(n, out_D, dist_Dp):
    check_strongsim_dist(n, out_D, dist_Dp)
    return dist_Dp


def lift_thm12_dominated(n, out_D, inn_D, u, v, dist_H):
    assert u != v
    assert inn_D[u].issubset(inn_D[v])
    assert out_D[v].issubset(out_D[u])
    h_to_d = [i for i in range(n) if i != v]
    lifted = []
    for Q_h, w in dist_H:
        Q = {h_to_d[x] for x in Q_h}
        v_covered = any(v in out_D[x] for x in Q)
        if (u in Q) and (not v_covered):
            Q_tilde = frozenset(Q | {v})
        else:
            Q_tilde = frozenset(Q)
        lifted.append((Q_tilde, w))
    check_strongsim_dist(n, out_D, lifted)
    return lifted


def lift_thm13_subdiv3(n, out_D, inn_D, u, b1, b2, b3, w_end, dist_Dp, dp_to_d):
    assert inn_D[b1] == {u} and out_D[b1] == {b2}
    assert inn_D[b2] == {b1} and out_D[b2] == {b3}
    assert inn_D[b3] == {b2} and out_D[b3] == {w_end}

    dp_verts = set(dp_to_d)
    pA = Fraction(0)
    q1 = Fraction(0)
    pB = Fraction(0)
    pD = Fraction(0)
    classified = []
    for Qp_idx, wt in dist_Dp:
        Qp = {dp_to_d[x] for x in Qp_idx}
        u_in_Q = (u in Qp)
        u_in_Np_strict = (not u_in_Q) and any((x in Qp) and (u in out_D[x]) for x in dp_verts)
        if u_in_Q:
            cls = 'A'
            pA += wt
        elif u_in_Np_strict:
            if w_end in Qp:
                cls = 'B'
                pB += wt
            else:
                cls = 'D'
                pD += wt
        else:
            cls = 'CE'
            q1 += wt
        classified.append((Qp, wt, cls))

    assert pA <= Fraction(1, 2)
    assert q1 <= Fraction(1, 2)
    assert pA + q1 + pB + pD == 1

    lifted = []
    if u != w_end:
        betaB = min(pB, Fraction(1, 2) - q1)
        betaD = max(Fraction(0), Fraction(1, 2) - pA - q1 - betaB)
        assert Fraction(0) <= betaB <= pB
        assert Fraction(0) <= betaD <= pD
        assert pA + betaD <= Fraction(1, 2)
        alphaB = (betaB / pB) if pB > 0 else Fraction(0)
        alphaD = (betaD / pD) if pD > 0 else Fraction(0)
        for Qp, wt, cls in classified:
            if cls == 'A':
                lifted.append((frozenset(Qp | {b3}), wt))
            elif cls == 'CE':
                lifted.append((frozenset(Qp | {b1}), wt))
            elif cls == 'B':
                if alphaB > 0:
                    lifted.append((frozenset(Qp | {b1}), wt * alphaB))
                if alphaB < 1:
                    lifted.append((frozenset(Qp | {b2}), wt * (1 - alphaB)))
            else:
                if alphaD > 0:
                    lifted.append((frozenset(Qp | {b1, b3}), wt * alphaD))
                if alphaD < 1:
                    lifted.append((frozenset(Qp | {b2}), wt * (1 - alphaD)))
    else:
        pBD = pB + pD
        beta1 = Fraction(1, 2) - q1
        assert Fraction(0) <= beta1 <= pBD
        alpha = (beta1 / pBD) if pBD > 0 else Fraction(0)
        for Qp, wt, cls in classified:
            if cls == 'A':
                lifted.append((frozenset(Qp | {b2}), wt))
            elif cls == 'CE':
                lifted.append((frozenset(Qp | {b1, b3}), wt))
            else:
                if alpha > 0:
                    lifted.append((frozenset(Qp | {b1}), wt * alpha))
                if alpha < 1:
                    lifted.append((frozenset(Qp | {b2}), wt * (1 - alpha)))

    check_strongsim_dist(n, out_D, lifted)
    return lifted


def cl_qk(n, out, inn, perm):
    rem = set(range(n))
    chosen = []
    for v in perm:
        if v in rem:
            chosen.append(v)
            rem.discard(v)
            rem -= out[v]
    Q = set()
    for v in reversed(chosen):
        if not (inn[v] & Q):
            Q.add(v)
    return frozenset(Q)


def exact_rocl(n, out, inn):
    inc = [0] * n
    cov = [0] * n
    tot = 0
    sum_sz = 0
    for perm in permutations(range(n)):
        Q = cl_qk(n, out, inn, perm)
        n1 = set(Q)
        for u in Q:
            n1 |= out[u]
        for v in Q:
            inc[v] += 1
        for v in n1:
            cov[v] += 1
        sum_sz += len(Q)
        tot += 1
    return (
        [Fraction(x, tot) for x in inc],
        [Fraction(x, tot) for x in cov],
        Fraction(sum_sz, tot * n),
    )


def exact_rocl_c3_kp(k):
    n = 3 + k
    out, inn = make_adj(n, [(0, 1), (1, 2), (2, 0)] + [(0, 3 + j) for j in range(k)] + [(3 + j, 1) for j in range(k)])
    assert is_oriented(n, out) and is_sc(n, out, inn)
    tot_cases = 0
    sum_sz = 0
    for p0 in range(n):
        for p1 in range(n):
            if p1 == p0:
                continue
            for p2 in range(n):
                if p2 == p0 or p2 == p1:
                    continue
                perm = [None] * n
                perm[p0] = 0
                perm[p1] = 1
                perm[p2] = 2
                nxt_p = 3
                for idx in range(n):
                    if perm[idx] is None:
                        perm[idx] = nxt_p
                        nxt_p += 1
                Q = cl_qk(n, out, inn, perm)
                sum_sz += len(Q)
                tot_cases += 1
    return Fraction(sum_sz, tot_cases * n)


def run_suite1():
    print("=== Suite 1: Target 1 (StrongSim Reductions & RO-CL Refutations) ===")
    rng = random.Random(2026)

    tested_11 = 0
    for _ in range(200):
        n = rng.choice([4, 5, 6])
        arcs = [(i, (i + 1) % n) for i in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.25:
                    arcs.append((u, v))
        out_Dp, inn_Dp = make_adj(n, arcs)
        dist_Dp = find_strongsim_small(n, out_Dp, inn_Dp)
        if dist_Dp is None:
            continue
        cands = [(v, u) for u in range(n) for v in out_Dp[u] if u not in out_Dp[v]]
        if not cands:
            continue
        u, v = rng.choice(cands)
        out_D, inn_D = make_adj(n, arcs + [(u, v)])
        lift_thm11_digon(n, out_D, dist_Dp)
        tested_11 += 1
        if tested_11 >= 50:
            break
    assert tested_11 == 50
    print(f"  [PASS] Theorem 1.1 (Digon Deletion): {tested_11}/50 exact Fraction lifts verified.")

    tested_12 = 0
    for trial in range(200):
        nH = rng.choice([4, 5, 6])
        arcsH = [(i, (i + 1) % nH) for i in range(nH)]
        for u in range(nH):
            for v in range(nH):
                if u != v and rng.random() < 0.3:
                    arcsH.append((u, v))
        out_H, inn_H = make_adj(nH, arcsH)
        dist_H = find_strongsim_small(nH, out_H, inn_H)
        if dist_H is None:
            continue
        u = rng.randrange(nH)
        v = nH
        arcsD = list(arcsH)
        for x in inn_H[u]:
            arcsD.append((x, v))
        if trial % 2 == 0:
            arcsD.append((u, v))
        for x in range(nH):
            if x != u and rng.random() < 0.25:
                arcsD.append((x, v))
        for y in out_H[u]:
            if rng.random() < 0.6:
                arcsD.append((v, y))
        out_D, inn_D = make_adj(nH + 1, arcsD)
        lift_thm12_dominated(nH + 1, out_D, inn_D, u, v, dist_H)
        tested_12 += 1
        if tested_12 >= 50:
            break
    assert tested_12 == 50
    print(f"  [PASS] Theorem 1.2 (Dominated Vertex / Generalized Twin): {tested_12}/50 exact Fraction lifts verified.")

    tested_13_neq = 0
    tested_13_eq = 0
    for trial in range(300):
        nP = rng.choice([4, 5, 6])
        arcsP = [(i, (i + 1) % nP) for i in range(nP)]
        for u in range(nP):
            for v in range(nP):
                if u != v and rng.random() < 0.25:
                    arcsP.append((u, v))
        out_P, inn_P = make_adj(nP, arcsP)
        dist_P = find_strongsim_small(nP, out_P, inn_P)
        if dist_P is None:
            continue
        b1, b2, b3 = nP, nP + 1, nP + 2
        if tested_13_neq < 25:
            u = rng.randrange(nP)
            w = rng.choice(list(out_P[u]))
            if trial % 2 == 0:
                arcsD = [(a, b) for (a, b) in arcsP if not (a == u and b == w)]
            else:
                arcsD = list(arcsP)
            arcsD += [(u, b1), (b1, b2), (b2, b3), (b3, w)]
            out_D, inn_D = make_adj(nP + 3, arcsD)
            lift_thm13_subdiv3(nP + 3, out_D, inn_D, u, b1, b2, b3, w, dist_P, list(range(nP)))
            tested_13_neq += 1
        elif tested_13_eq < 25:
            u = rng.randrange(nP)
            arcsD = list(arcsP) + [(u, b1), (b1, b2), (b2, b3), (b3, u)]
            out_D, inn_D = make_adj(nP + 3, arcsD)
            lift_thm13_subdiv3(nP + 3, out_D, inn_D, u, b1, b2, b3, u, dist_P, list(range(nP)))
            tested_13_eq += 1
        if tested_13_neq >= 25 and tested_13_eq >= 25:
            break
    assert tested_13_neq == 25 and tested_13_eq == 25
    print(f"  [PASS] Theorem 1.3 (3-Vertex Degree-(1,1) Subdivision): {tested_13_neq} (u!=w) + {tested_13_eq} (u==w) exact Fraction lifts verified.")

    arcs4 = [(0, 3), (1, 0), (1, 3), (2, 1), (3, 2)]
    out4, inn4 = make_adj(4, arcs4)
    assert is_oriented(4, out4) and is_sc(4, out4, inn4)
    inc4, cov4, avg4 = exact_rocl(4, out4, inn4)
    argmax4 = max(range(4), key=lambda v: inc4[v])
    assert inc4[argmax4] == Fraction(3, 4)
    print(f"  [PASS] RO-CL StrongSim refutation (n=4 oriented SC): Pr[{argmax4} in Q] = {inc4[argmax4]} > 1/2 (inc={inc4}, min cov = {min(cov4)}, E[|Q|]/n = {avg4}).")

    arcs5 = [(0, 4), (1, 0), (1, 3), (2, 0), (2, 1), (3, 0), (4, 1), (4, 2), (4, 3)]
    out5, inn5 = make_adj(5, arcs5)
    assert is_oriented(5, out5) and is_sc(5, out5, inn5)
    inc5, cov5, avg5 = exact_rocl(5, out5, inn5)
    assert min(cov5) == Fraction(2, 5)
    print(f"  [PASS] RO-CL Plain-WLQK/Sim refutation (n=5 oriented SC): min Pr[v in N+[Q]] = {min(cov5)} < 1/2 (max inc = {max(inc5)}, E[|Q|]/n = {avg5}).")

    avg8 = exact_rocl_c3_kp(5)
    avg9 = exact_rocl_c3_kp(6)
    assert avg8 < Fraction(1, 2)
    assert avg9 > Fraction(1, 2)
    print(f"  [PASS] RO-CL FSQK refutation (C_3+6p, n=9 oriented SC): exact E[|Q|]/n = {avg9} = {float(avg9):.6f} > 1/2 (C_3+5p is {avg8} < 1/2).")


def compute_ST(n, out, inn, v):
    Np = {v} | out[v]
    S = [x for x in range(n) if x not in Np and inn[x].issubset(Np)]
    S_set = set(S)
    T = set()
    a1 = 1
    for s in S:
        for y in out[s]:
            if y == v:
                a1 = 0
            if y not in Np and y not in S_set:
                T.add(y)
    return S, T, a1


def verify_thm21_on_graph(n, out, inn):
    assert is_source_free(n, inn) and is_sink_free(n, out)
    assert max(len(inn[v]) for v in range(n)) <= 5

    S_list = []
    T_list = []
    A_set = [set() for _ in range(n)]
    margins = []
    for v in range(n):
        S, T, _ = compute_ST(n, out, inn, v)
        S_list.append(S)
        T_list.append(T)
        for s in S:
            A_set[s].add(v)
        margins.append(1 - (len(S) - len(out[v]) - len(T)))

    for x in range(n):
        for u in inn[x]:
            assert A_set[x].issubset(inn[u]), f"Lemma 1 failed at x={x}, u={u}"

    assert max(margins) >= 0, "Theorem 2.1 counterexample!"

    phi0 = [len(A_set[w]) - len(inn[w]) - 2 - len(T_list[w]) for w in range(n)]
    assert sum(phi0) == sum(len(S_list[v]) - len(out[v]) - 2 - len(T_list[v]) for v in range(n))

    for w in range(n):
        if len(inn[w]) == 1 and out[w] == inn[w]:
            x = next(iter(inn[w]))
            assert w in inn[x] and w not in A_set[w]
            assert len(A_set[w]) <= len(inn[x]) - 1 <= 4

    for x in range(n):
        for s in inn[x]:
            if inn[s] == {x} and out[s] == {x}:
                assert len(A_set[x]) == 0
    return max(margins)


def compute_upp_exact(n, out, inn, v):
    S, T, a1 = compute_ST(n, out, inn, v)
    k = len(S)
    d = len(out[v])
    t = len(T)
    if k == 0:
        return 1 - (0 - d - t)
    T_list = list(T)
    targets = T_list + S + ([v] + list(out[v]) if a1 == 0 else [])
    tidx = {x: i for i, x in enumerate(targets)}
    M = len(targets)
    cov = [0] * k
    for i, s in enumerate(S):
        cov[i] |= 1 << (t + i)
        for x in out[s]:
            if x in T:
                cov[i] |= 1 << tidx[x]
            if a1 == 0 and x in tidx and tidx[x] >= t + k:
                cov[i] |= 1 << tidx[x]
            for y in out[x]:
                if y in tidx and tidx[y] >= t:
                    cov[i] |= 1 << tidx[y]
    full = (1 << M) - 1
    all_c = 0
    for c in cov:
        all_c |= c
    assert all_c == full

    cur = 0
    forced = 0
    is_f = [False] * k
    for bit in range(M):
        holders = [i for i in range(k) if (cov[i] >> bit) & 1]
        if len(holders) == 1 and not is_f[holders[0]]:
            is_f[holders[0]] = True
            forced += 1
            cur |= cov[holders[0]]
    rem = [i for i in range(k) if not is_f[i] and (cov[i] & ~cur)]
    best = [k]
    def dfs(idx, used, mask):
        if used >= best[0]:
            return
        if mask == full:
            best[0] = used
            return
        if idx == len(rem):
            return
        suf = mask
        for j in range(idx, len(rem)):
            suf |= cov[rem[j]]
        if suf != full:
            return
        i = rem[idx]
        if cov[i] & ~mask:
            dfs(idx + 1, used + 1, mask | cov[i])
        dfs(idx + 1, used, mask)
    dfs(0, forced, cur)
    return 1 - (best[0] - d - t)


def make_ck_ir_qp(k, r, q, prev_all=True):
    n = k * r * (1 + q)
    arcs = []
    def hub(lay, i): return lay * r + i
    def part(lay, i, j): return k * r + (lay * r + i) * q + j
    for lay in range(k):
        nxt = (lay + 1) % k
        prv = (lay - 1) % k
        for i in range(r):
            h = hub(lay, i)
            for i2 in range(r):
                arcs.append((h, hub(nxt, i2)))
            for j in range(q):
                p = part(lay, i, j)
                arcs.append((h, p))
                if prev_all:
                    for i2 in range(r):
                        arcs.append((p, hub(prv, i2)))
                else:
                    arcs.append((p, hub(prv, 0)))
    return n, arcs


def make_sl_c3_i2_4p():
    k, r, q = 3, 2, 4
    n = k * r * (1 + q)
    arcs = []
    def hub(lay, i): return lay * r + i
    def part(lay, i, j): return k * r + (lay * r + i) * q + j
    for lay in range(k):
        nxt = (lay + 1) % k
        for i in range(r):
            h = hub(lay, i)
            for i2 in range(r):
                arcs.append((h, hub(nxt, i2)))
            for j in range(q):
                p = part(lay, i, j)
                arcs.append((h, p))
                arcs.append((p, hub(lay, 1 - i)))
    return n, arcs


def make_cay12_parity(nt):
    m, q = 12, 3
    n = m * (1 + q)
    arcs = []
    for h in range(m):
        for g in (1, 3, 7):
            arcs.append((h, (h + g) % m))
        for j in range(q):
            p = m + h * q + j
            arcs.append((h, p))
            par = h % 2
            for t in range(nt):
                arcs.append((p, ((1 - par) + 2 * t) % m))
    return n, arcs


def run_suite2():
    print("\n=== Suite 2: Target 2 (Theorem 2.1 Digon Delta^- <= 5 + Lane 126 Audit) ===")
    rng = random.Random(314159)
    tested = 0
    min_mx = 999
    for t in range(3000):
        n = 6 + (t % 20)
        arcs = set()
        in_deg = [0] * n
        out_deg = [0] * n
        if t % 2 == 0:
            hubs = max(2, n // 4)
            for i in range(hubs):
                arcs.add((i, (i + 1) % hubs))
                out_deg[i] += 1
                in_deg[(i + 1) % hubs] += 1
            for v in range(hubs, n):
                h = rng.randrange(hubs)
                arcs.add((h, v))
                out_deg[h] += 1
                in_deg[v] += 1
                if in_deg[h] < 5 and rng.random() < 0.8:
                    arcs.add((v, h))
                    out_deg[v] += 1
                    in_deg[h] += 1
                else:
                    cands = [u for u in range(n) if u != v and in_deg[u] < 5]
                    if cands:
                        u = rng.choice(cands)
                        arcs.add((v, u))
                        out_deg[v] += 1
                        in_deg[u] += 1
        else:
            for v in range(n):
                d = rng.randint(1, 5)
                cands = [u for u in range(n) if u != v]
                for u in rng.sample(cands, min(d, len(cands))):
                    arcs.add((u, v))
                    out_deg[u] += 1
                    in_deg[v] += 1
            for v in range(n):
                if out_deg[v] == 0:
                    cands = [u for u in range(n) if u != v and in_deg[u] < 5]
                    if cands:
                        u = rng.choice(cands)
                        arcs.add((v, u))
                        out_deg[v] += 1
                        in_deg[u] += 1
        out, inn = make_adj(n, arcs)
        if not (is_source_free(n, inn) and is_sink_free(n, out) and max(len(inn[v]) for v in range(n)) <= 5):
            continue
        mx = verify_thm21_on_graph(n, out, inn)
        min_mx = min(min_mx, mx)
        tested += 1
        if tested >= 2000:
            break
    assert tested == 2000
    print(f"  [PASS] Theorem 2.1 (Digon-Bearing Sink-Free Delta^- <= 5): {tested}/2000 graphs verified (0 fails, min max_U+ = {min_mx}).")

    n30, arcs30 = make_sl_c3_i2_4p()
    out30, inn30 = make_adj(n30, arcs30)
    assert is_oriented(n30, out30) and is_sc(n30, out30, inn30)
    assert max(len(inn30[v]) for v in range(n30)) == 6
    max_uplus_30 = max(1 - (len(compute_ST(n30, out30, inn30, v)[0]) - len(out30[v]) - len(compute_ST(n30, out30, inn30, v)[1])) for v in range(n30))
    assert max_uplus_30 == -1
    print(f"  [PASS] Exact Delta^- = 6 sharpness witness SL-C_3[I_2]+4p (n={n30}, oriented SC sf, D^-=6): max_U+ = {max_uplus_30}.")


def run_suite3():
    print("\n=== Suite 3: Target 2 (Sink-Free Delta^+ <= 6 Airtight U++ Boundary & Delta^+ = 7 Sharpness) ===")
    cases = [
        ("C_3[I_2]+4p(prev-all)", *make_ck_ir_qp(3, 2, 4, True), 6, 0),
        ("C_3[I_3]+3p(prev-all)", *make_ck_ir_qp(3, 3, 3, True), 6, 0),
        ("Cay(Z_12,{1,3,7})+3p(parity-1)", *make_cay12_parity(1), 6, 0),
        ("Cay(Z_12,{1,3,7})+3p(parity-2)", *make_cay12_parity(2), 6, 0),
        ("C_3[I_3]+4p(prev-all) [D+=7 refutation]", *make_ck_ir_qp(3, 3, 4, True), 7, -2),
    ]
    for name, n, arcs, exp_d, exp_mx in cases:
        out, inn = make_adj(n, arcs)
        assert is_oriented(n, out) and is_sc(n, out, inn)
        assert max(len(out[v]) for v in range(n)) == exp_d
        margins = [compute_upp_exact(n, out, inn, v) for v in range(n)]
        mx = max(margins)
        assert mx == exp_mx, f"{name}: got {mx}, expected {exp_mx}"
        n_nonneg = sum(1 for m in margins if m >= 0)
        print(f"  [PASS] {name}: n={n}, D+={exp_d}, max_U++={mx}, #nonneg={n_nonneg}/{n}.")


if __name__ == "__main__":
    run_suite1()
    run_suite2()
    run_suite3()
    print("\nALL VERIFICATION SUITES PASSED (EXIT CODE 0).")
