#!/usr/bin/env python3
"""Exact integer and fractions.Fraction verification suite for SQK Lane 156."""

import random
from fractions import Fraction

# ---------- Core Bitmask Digraph Helpers ----------

def build_digraph(n, arcs):
    out = [0] * n
    inc = [0] * n
    for u, v in arcs:
        assert u != v, f"loop ({u},{v})"
        out[u] |= (1 << v)
        inc[v] |= (1 << u)
    return out, inc

def reach2(out, S):
    r = S
    n1 = 0
    m = S
    while m:
        lsb = m & -m
        n1 |= out[lsb.bit_length() - 1]
        m ^= lsb
    r |= n1
    m = n1
    while m:
        lsb = m & -m
        r |= out[lsb.bit_length() - 1]
        m ^= lsb
    return r

def nplus_closed(out, S):
    r = S
    m = S
    while m:
        lsb = m & -m
        r |= out[lsb.bit_length() - 1]
        m ^= lsb
    return r

def is_indep(out, S):
    m = S
    while m:
        lsb = m & -m
        if out[lsb.bit_length() - 1] & S:
            return False
        m ^= lsb
    return True

def is_qk(out, S, mask):
    return (S & ~mask) == 0 and is_indep(out, S) and (reach2(out, S) & mask) == mask

def is_sc(n, out):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = out[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                nxt ^= lsb
        if vis != full:
            return False
    return True

def is_oriented(n, out):
    for u in range(n):
        for v in range(u + 1, n):
            if ((out[u] >> v) & 1) and ((out[v] >> u) & 1):
                return False
    return True

def is_source_free(n, inc):
    return all(inc[u] != 0 for u in range(n))

def alpha_exact(n, out, inc):
    best = 0
    def dfs(avail, cur):
        nonlocal best
        if cur + avail.bit_count() <= best:
            return
        if avail == 0:
            best = max(best, cur)
            return
        lsb = avail & -avail
        v = lsb.bit_length() - 1
        rest = avail ^ lsb
        dfs(rest & ~out[v] & ~inc[v], cur + 1)
        dfs(rest, cur)
    dfs((1 << n) - 1, 0)
    return best

def all_qks_sub(n, out, inc, mask):
    res = []
    def dfs(cur, avail):
        if avail == 0:
            if (reach2(out, cur) & mask) == mask:
                res.append(cur)
            return
        lsb = avail & -avail
        v = lsb.bit_length() - 1
        rest = avail ^ lsb
        dfs(cur | lsb, rest & ~out[v] & ~inc[v])
        dfs(cur, rest)
    dfs(0, mask)
    return res

def wt(mask, w):
    s = 0
    while mask:
        lsb = mask & -mask
        s += w[lsb.bit_length() - 1]
        mask ^= lsb
    return s

def F_bound(w):
    W = sum(w)
    return Fraction(W, 2) + Fraction(sum(x * x for x in w), 2 * W)

def weighted_king_lex(out, mask, w):
    best_v = -1
    best_key = (-1, -1)
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        cov = ((1 << v) | out[v]) & mask
        key = (wt(cov, w), cov.bit_count())
        if key > best_key:
            best_key = key
            best_v = v
        m ^= lsb
    return best_v

def normgreedy_dist(n, out, inc, w, extend_to_mis=False):
    full = (1 << n) - 1
    dist = {}
    def rec(curI, avail, prob):
        Wa = wt(avail, w)
        if Wa == 0:
            Q = curI
            if extend_to_mis:
                rem = avail
                while rem:
                    lsb = rem & -rem
                    v = lsb.bit_length() - 1
                    Q |= lsb
                    rem &= ~lsb & ~out[v] & ~inc[v]
            dist[Q] = dist.get(Q, Fraction(0)) + prob
            return
        m = avail
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if w[v] > 0:
                p = prob * Fraction(w[v], Wa)
                rec(curI | lsb, avail & ~lsb & ~out[v] & ~inc[v], p)
            m ^= lsb
    rec(0, full, Fraction(1))
    return dist

def cl_repair_exact(n, out, inc, I, w, extend_mis=True):
    full = (1 << n) - 1
    Q = I
    seen = set()
    while True:
        B = full & ~reach2(out, Q)
        if B == 0:
            assert is_qk(out, Q, full)
            return Q, False
        if Q in seen:
            return None, True
        seen.add(Q)
        qbs = all_qks_sub(n, out, inc, B)
        bestQ = None
        bestW = -1
        for qb in qbs:
            cand = qb | (Q & ~nplus_closed(out, qb))
            if extend_mis:
                adj = cand
                m = cand
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    adj |= out[u] | inc[u]
                    m ^= lsb
                rem = full & ~adj
                while rem:
                    # pick highest weight vertex (break ties by smallest index)
                    bestv = -1
                    bw = -1
                    m2 = rem
                    while m2:
                        lsb2 = m2 & -m2
                        v = lsb2.bit_length() - 1
                        if w[v] > bw:
                            bw = w[v]
                            bestv = v
                        m2 ^= lsb2
                    cand |= (1 << bestv)
                    rem &= ~(1 << bestv) & ~out[bestv] & ~inc[bestv]
            val = wt(nplus_closed(out, cand), w)
            if val > bestW:
                bestW = val
                bestQ = cand
        Q = bestQ

def eval_randcl_exact(n, out, inc, w):
    full = (1 << n) - 1
    W = sum(w)
    memo = {}
    def dist(mask):
        if mask in memo:
            return memo[mask]
        if mask == 0:
            memo[mask] = {0: Fraction(1)}
            return memo[mask]
        Wm = wt(mask, w)
        res = {}
        if Wm == 0:
            v = (mask & -mask).bit_length() - 1
            rem = mask & ~((1 << v) | out[v])
            for qp, p in dist(rem).items():
                q = qp if (qp & inc[v]) else (qp | (1 << v))
                res[q] = res.get(q, Fraction(0)) + p
        else:
            m = mask
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                if w[v] > 0:
                    pv = Fraction(w[v], Wm)
                    rem = mask & ~((1 << v) | out[v])
                    for qp, p in dist(rem).items():
                        q = qp if (qp & inc[v]) else (qp | (1 << v))
                        res[q] = res.get(q, Fraction(0)) + pv * p
                m ^= lsb
        memo[mask] = res
        return res
    final_d = dist(full)
    assert sum(final_d.values()) == 1
    exp_cov = Fraction(0)
    for q, p in final_d.items():
        assert is_qk(out, q, full)
        exp_cov += p * wt(nplus_closed(out, q), w)
    return exp_cov / W

def sccs_kosaraju(n, out, inc):
    vis = [False] * n
    order = []
    def dfs1(u):
        vis[u] = True
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if not vis[v]:
                dfs1(v)
            m ^= lsb
        order.append(u)
    for i in range(n):
        if not vis[i]:
            dfs1(i)
    comp = [-1] * n
    comps = []
    def dfs2(u, cid):
        comp[u] = cid
        comps[cid] |= (1 << u)
        m = inc[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if comp[v] == -1:
                dfs2(v, cid)
            m ^= lsb
    for u in reversed(order):
        if comp[u] == -1:
            comps.append(0)
            dfs2(u, len(comps) - 1)
    source_sccs = []
    for cid, mask in enumerate(comps):
        has_in = False
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if inc[u] & ~mask:
                has_in = True
                break
            m ^= lsb
        if not has_in:
            source_sccs.append(mask)
    return comps, source_sccs

# ---------- SUITE 1: Independent Audit of Lane 154 ----------
def suite1_audit_lane154():
    rng = random.Random(15401)
    # 1a. Audit Thm 2.1 (Source-SCC Reduction for alpha<=2) + lex tie-breaking catch
    # First, verify the lex tie-breaking catch on a 3-vertex tournament 0->1, 1->2, 0->2 (transitive)
    # Wait: in 0->1->2, 0->2 with w=(0,1,0), N^+[0]={0,1,2} (w=1), N^+[1]={1,2} (w=1).
    # Vertex 1 maximizes w(N^+[v])=1, yet 1 is NOT a king (misses 0)! Lex maximizer picks 0 (|N^+|=3 > 2).
    out3, inc3 = build_digraph(3, [(0, 1), (1, 2), (0, 2)])
    w3 = [0, 1, 0]
    assert wt(nplus_closed(out3, 1 << 1), w3) == wt(nplus_closed(out3, 1 << 0), w3) == 1
    assert not is_qk(out3, 1 << 1, 7)
    k3 = weighted_king_lex(out3, 7, w3)
    assert k3 == 0 and is_qk(out3, 1 << k3, 7)

    r2_checked = 0
    r1_checked = 0
    for trial in range(1500):
        n = rng.randint(4, 7)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.78:
                    r = rng.random()
                    if r < 0.12:
                        arcs.append((i, j)); arcs.append((j, i))
                    elif r < 0.56:
                        arcs.append((i, j))
                    else:
                        arcs.append((j, i))
        out, inc = build_digraph(n, arcs)
        if alpha_exact(n, out, inc) > 2:
            continue
        comps, srcs = sccs_kosaraju(n, out, inc)
        if len(comps) == 1:
            continue
        assert 1 <= len(srcs) <= 2
        w = [rng.choice([0, 0, 1, 2, 5, 10]) for _ in range(n)]
        if sum(w) == 0:
            w[0] = 1
        Fw = F_bound(w)
        full = (1 << n) - 1
        if len(srcs) == 2:
            c1, c2 = srcs
            k1 = weighted_king_lex(out, c1, w)
            k2 = weighted_king_lex(out, c2, w)
            Q = (1 << k1) | (1 << k2)
            assert is_qk(out, Q, full)
            assert wt(nplus_closed(out, Q), w) >= Fw
            r2_checked += 1
        else:
            c1 = srcs[0]
            # Find best QK of D[c1]
            qcs = all_qks_sub(n, out, inc, c1)
            best_qc = max(qcs, key=lambda q: wt(nplus_closed(out, q) & c1, w))
            if best_qc.bit_count() == 2:
                Q = best_qc
            else:
                R0 = (full ^ c1) & ~nplus_closed(out, best_qc)
                if R0 == 0:
                    Q = best_qc
                else:
                    y = weighted_king_lex(out, R0, w)
                    Q = best_qc | (1 << y)
            assert is_qk(out, Q, full)
            assert wt(nplus_closed(out, Q), w) >= Fw
            r1_checked += 1
    assert r2_checked >= 20 and r1_checked >= 40

    # 1b. Audit Thm 2.2 (Universal Zero-Out-Weight Deletion via CL on D - N^+[z], all alpha)
    t22_checked = 0
    for trial in range(400):
        n = rng.randint(4, 7)
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < 0.35]
        out, inc = build_digraph(n, arcs)
        w = [rng.choice([0, 0, 1, 3, 7]) for _ in range(n)]
        if sum(w) == 0:
            w[0] = 1
        z = rng.randrange(n)
        # Force w(N^+(z)) = 0
        m = out[z]
        while m:
            lsb = m & -m
            w[lsb.bit_length() - 1] = 0
            m ^= lsb
        if sum(w) == 0:
            w[z] = 1
        full = (1 << n) - 1
        rem = full & ~((1 << z) | out[z])
        qps = all_qks_sub(n, out, inc, rem)
        W_rem = wt(rem, w)
        if W_rem > 0:
            F_rem = Fraction(W_rem, 2) + Fraction(sum(w[i]**2 for i in range(n) if (rem >> i) & 1), 2 * W_rem)
            good_qps = [q for q in qps if wt(nplus_closed(out, q) & rem, w) >= F_rem]
        else:
            good_qps = qps
        if not good_qps:
            continue
        qp = good_qps[0]
        Q = qp if (qp & inc[z]) else (qp | (1 << z))
        assert is_qk(out, Q, full)
        assert wt(nplus_closed(out, Q), w) >= F_bound(w)
        t22_checked += 1
    assert t22_checked >= 150

    # 1c. Audit Thm 3.1 (Universal NormGreedy Independent Set >= F(w), all alpha)
    ng_checked = 0
    for trial in range(150):
        n = rng.randint(4, 7)
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < 0.35]
        out, inc = build_digraph(n, arcs)
        w = [rng.choice([0, 1, 2, 5, 13]) for _ in range(n)]
        if sum(w) == 0:
            w[0] = 1
        dist = normgreedy_dist(n, out, inc, w, extend_to_mis=False)
        assert sum(dist.values()) == 1
        exp_cov = sum(p * wt(nplus_closed(out, I), w) for I, p in dist.items())
        for I in dist:
            assert is_indep(out, I)
        assert exp_cov >= F_bound(w)
        ng_checked += 1
    assert ng_checked == 150

    # 1d. Audit Thm 3.3 (QK-Restricted Sampling Breaks: T4 exact 1/4 and 12203/112404)
    outT4, incT4 = build_digraph(4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (3, 1)])
    assert is_sc(4, outT4) and alpha_exact(4, outT4, incT4) == 1
    kings = [v for v in range(4) if is_qk(outT4, 1 << v, 15)]
    assert kings == [0, 2, 3]
    # w = (0, 3, 0, 1) -> only king 2 has? Wait: w[2]=0, w[3]=1 -> let's put w[1]=3, w[2]=1, w[0]=w[3]=0
    wT4_a = [0, 3, 0, 0]
    wT4_a[2] = 1
    S1 = sum(wT4_a[v] for v in kings)
    exp_a = sum(Fraction(wT4_a[v], S1) * wt(nplus_closed(outT4, 1 << v), wT4_a) for v in kings) / sum(wT4_a)
    assert exp_a == Fraction(1, 4)
    wT4_b = [1, 1000, 100, 1]
    S1b = sum(wT4_b[v] for v in kings)
    exp_b = sum(Fraction(wT4_b[v], S1b) * wt(nplus_closed(outT4, 1 << v), wT4_b) for v in kings) / sum(wT4_b)
    assert exp_b == Fraction(12203, 112404)
    print(f"[PASS] Suite 1 (Audit Lane 154): lex-catch verified; Thm 2.1 ({r2_checked} r=2, {r1_checked} r=1), "
          f"Thm 2.2 ({t22_checked}), Thm 3.1 ({ng_checked}), Thm 3.3 T4 (1/4 & 12203/112404).")

# ---------- SUITE 2: New Target 2 Theorems (Heavy-Vertex Reduction & King-Partner Closure) ----------
def suite2_target2_theorems():
    rng = random.Random(15602)
    # 2a. New Theorem 2.1: Universal Heavy-Vertex / Small-Out-Weight Reduction (w(N^+(z)) <= w(z), ALL alpha)
    hv_checked = 0
    for trial in range(300):
        n = rng.randint(4, 7)
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < 0.35]
        out, inc = build_digraph(n, arcs)
        w = [rng.choice([0, 1, 2, 4, 9]) for _ in range(n)]
        z = rng.randrange(n)
        # Force w(N^+(z)) <= w(z) with w(N^+(z)) > 0 whenever out[z] != 0
        w[z] = max(1, wt(out[z], w) + rng.choice([0, 1, 2]))
        full = (1 << n) - 1
        rem = full & ~((1 << z) | out[z])
        qps = all_qks_sub(n, out, inc, rem)
        W_rem = wt(rem, w)
        good_qps = [q for q in qps if wt(nplus_closed(out, q) & rem, w) * 2 >= W_rem]
        if not good_qps:
            continue
        for qp in good_qps[:3]:
            Q = qp if (qp & inc[z]) else (qp | (1 << z))
            assert is_qk(out, Q, full)
            assert wt(nplus_closed(out, Q), w) * 2 >= sum(w)
        hv_checked += 1
    assert hv_checked >= 200

    # 2b. Sharpness of Thm 2.1 for F(w): on C3 (0->1->2->0) with w=(1,1,0), z=0 has w(N^+(0))=1<=w(0)=1,
    # D - N^+[0] = {2}, unique Q' = {2}, 2->0 lifts to Q = {2} with cov=1 = W/2 < F(w) = 3/2!
    outC3, incC3 = build_digraph(3, [(0, 1), (1, 2), (2, 0)])
    wC3 = [1, 1, 0]
    assert wt(outC3[0], wC3) == 1 == wC3[0]
    assert wt(nplus_closed(outC3, 1 << 2), wC3) == 1
    assert Fraction(1, 1) == Fraction(sum(wC3), 2) and Fraction(1, 1) < F_bound(wC3)

    # 2c. New Theorem 2.2: King-Partner Closure for alpha<=2 (NO H1/H2) whenever some v in S_ok has Phi(v) >= F(w)
    kp_checked = 0
    for trial in range(2000):
        n = 7
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.78:
                    if rng.random() < 0.5: arcs.append((i, j))
                    else: arcs.append((j, i))
        out, inc = build_digraph(n, arcs)
        if alpha_exact(n, out, inc) > 2 or not is_sc(n, out):
            continue
        full = (1 << n) - 1
        B = [full & ~reach2(out, 1 << i) for i in range(n)]
        M = [full ^ (1 << i) ^ out[i] ^ inc[i] for i in range(n)]
        # Require H1 failure
        h1_fail = any((B[i] & B[j]) != 0 for i in range(n) for j in range(i + 1, n) if (M[i] >> j) & 1)
        if not h1_fail:
            continue
        w = [rng.randint(1, 10) for _ in range(n)]
        Fw = F_bound(w)
        s_ok = [v for v in range(n) if B[v] == 0]
        good_v = [v for v in s_ok if wt(nplus_closed(out, 1 << v), w) + Fraction(wt(M[v], w), 2) >= Fw]
        if not good_v:
            continue
        v = good_v[0]
        if M[v] == 0:
            Q = 1 << v
        else:
            kv = weighted_king_lex(out, M[v], w)
            Q = (1 << v) | (1 << kv)
        assert is_qk(out, Q, full)
        assert wt(nplus_closed(out, Q), w) >= Fw
        kp_checked += 1
        if kp_checked >= 100:
            break
    assert kp_checked == 100
    print(f"[PASS] Suite 2 (Target 2 New Theorems): Heavy-Vertex Reduction ({hv_checked} instances + C3 F-sharpness), "
          f"King-Partner Closure ({kp_checked} H1-failing SC alpha<=2 instances).")

# ---------- SUITE 3: Target 3 (NormGreedy + CL-Repair & RandCL Theorems and Witnesses) ----------
def suite3_target3_repair_and_randcl():
    rng = random.Random(15603)
    # 3a. Theorem 3.1: Semicomplete (alpha=1) Zero-Loss CL-Repair
    sc1_checked = 0
    for trial in range(100):
        n = rng.randint(4, 7)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.15:
                    arcs.append((i, j)); arcs.append((j, i))
                elif r < 0.575:
                    arcs.append((i, j))
                else:
                    arcs.append((j, i))
        out, inc = build_digraph(n, arcs)
        assert alpha_exact(n, out, inc) == 1
        w = [rng.choice([0, 1, 2, 5, 10]) for _ in range(n)]
        if sum(w) == 0: w[0] = 1
        dist = normgreedy_dist(n, out, inc, w, extend_to_mis=False)
        exp_rep = Fraction(0)
        for I, p in dist.items():
            Q, cyc = cl_repair_exact(n, out, inc, I, w, extend_mis=False)
            assert not cyc
            # Pointwise zero-loss: N^+[I] subseteq N^+[Q]!
            assert (nplus_closed(out, I) & ~nplus_closed(out, Q)) == 0
            exp_rep += p * wt(nplus_closed(out, Q), w)
        assert exp_rep >= F_bound(w)
        sc1_checked += 1

    # 3b. Theorem 3.2: Non-maximal NormGreedy + CL-Repair breaks at n=4, 5
    # (i) C4 cycles at w=(1,0,0,0)
    outC4, incC4 = build_digraph(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    Q_c4, cyc_c4 = cl_repair_exact(4, outC4, incC4, 1 << 0, [1, 0, 0, 0], extend_mis=False)
    assert cyc_c4 is True

    # (ii) W4_CL (n=4, SC, alpha=2): exact 1/5 < 1/2
    outW4, incW4 = build_digraph(4, [(0, 3), (1, 2), (2, 0), (2, 1), (3, 1)])
    wW4 = [4, 0, 0, 16]
    assert is_sc(4, outW4) and alpha_exact(4, outW4, incW4) == 2
    distW4 = normgreedy_dist(4, outW4, incW4, wW4, extend_to_mis=False)
    expW4 = Fraction(0)
    for I, p in distW4.items():
        Q, cyc = cl_repair_exact(4, outW4, incW4, I, wW4, extend_mis=False)
        assert not cyc
        expW4 += p * wt(nplus_closed(outW4, Q), wW4)
    assert expW4 / sum(wW4) == Fraction(1, 5)

    # (iii) W5_CL_a2 (n=5, strictly oriented, SC, alpha=2): exact 0!
    outW5a2, incW5a2 = build_digraph(5, [(0, 1), (1, 2), (1, 3), (2, 0), (3, 4), (4, 0), (4, 2)])
    wW5a2 = [2, 0, 0, 0, 16]
    assert is_sc(5, outW5a2) and is_oriented(5, outW5a2) and alpha_exact(5, outW5a2, incW5a2) == 2
    distW5a2 = normgreedy_dist(5, outW5a2, incW5a2, wW5a2, extend_to_mis=False)
    expW5a2 = Fraction(0)
    for I, p in distW5a2.items():
        Q, cyc = cl_repair_exact(5, outW5a2, incW5a2, I, wW5a2, extend_mis=False)
        assert not cyc
        expW5a2 += p * wt(nplus_closed(outW5a2, Q), wW5a2)
    assert expW5a2 == 0

    # 3c. Theorem 3.3: Maximal MIS-NormGreedy + CL-Repair (w > 0) breaks -> 0 at n=6 (alpha=2) and n=7 (alpha=3)
    # (i) W6_NGR (n=6, 10 arcs, strictly oriented, SC, alpha=2)
    arcs_W6 = [(0, 1), (1, 4), (1, 5), (2, 0), (2, 3), (3, 1), (3, 5), (4, 0), (4, 2), (5, 0)]
    outW6, incW6 = build_digraph(6, arcs_W6)
    assert is_sc(6, outW6) and is_oriented(6, outW6) and alpha_exact(6, outW6, incW6) == 2
    wW6_sa = [285, 1, 1, 100000, 1, 6]
    distW6 = normgreedy_dist(6, outW6, incW6, wW6_sa, extend_to_mis=True)
    expW6_sa = Fraction(0)
    for I, p in distW6.items():
        Q, cyc = cl_repair_exact(6, outW6, incW6, I, wW6_sa, extend_mis=True)
        assert not cyc
        expW6_sa += p * wt(nplus_closed(outW6, Q), wW6_sa)
    ratW6_sa = expW6_sa / sum(wW6_sa)
    assert ratW6_sa < Fraction(7, 1000)

    # 1-parameter family w(M) = (M, 1, 1, M^2, 1, 2) -> 0 as M -> inf
    fam_vals = []
    for M in [10, 100, 1000]:
        wM = [M, 1, 1, M * M, 1, 2]
        dM = normgreedy_dist(6, outW6, incW6, wM, extend_to_mis=True)
        eM = Fraction(0)
        for I, p in dM.items():
            Q, cyc = cl_repair_exact(6, outW6, incW6, I, wM, extend_mis=True)
            assert not cyc
            eM += p * wt(nplus_closed(outW6, Q), wM)
        rM = eM / sum(wM)
        fam_vals.append((M, rM))
    assert fam_vals[0][1] < Fraction(1, 4) and fam_vals[1][1] < Fraction(1, 40) and fam_vals[2][1] < Fraction(1, 400)

    # (ii) W7_NGR_a3 (n=7, 12 arcs, strictly oriented, SC, alpha=3)
    arcs_W7 = [(0, 1), (1, 3), (2, 0), (2, 1), (2, 6), (3, 2), (4, 0), (4, 3), (4, 5), (5, 1), (6, 3), (6, 4)]
    outW7, incW7 = build_digraph(7, arcs_W7)
    assert is_sc(7, outW7) and is_oriented(7, outW7) and alpha_exact(7, outW7, incW7) == 3
    wW7 = [7496, 1, 1, 99, 1, 10000, 1]
    distW7 = normgreedy_dist(7, outW7, incW7, wW7, extend_to_mis=True)
    expW7 = Fraction(0)
    for I, p in distW7.items():
        Q, cyc = cl_repair_exact(7, outW7, incW7, I, wW7, extend_mis=True)
        assert not cyc
        expW7 += p * wt(nplus_closed(outW7, Q), wW7)
    ratW7 = expW7 / sum(wW7)
    assert ratW7 < Fraction(16, 1000)

    # 3d. Theorem 3.4: RandCL(D, w) exact checks (T4 = 13/16; W6_RCL_a2 < 1/2; W7_RCL_ori < 1/2)
    outT4, incT4 = build_digraph(4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (3, 1)])
    rT4 = eval_randcl_exact(4, outT4, incT4, [0, 3, 1, 0])
    assert rT4 == Fraction(13, 16)

    arcs_R6 = [(0, 3), (0, 4), (1, 2), (3, 1), (3, 2), (3, 5), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3)]
    outR6, incR6 = build_digraph(6, arcs_R6)
    assert alpha_exact(6, outR6, incR6) == 2
    rR6 = eval_randcl_exact(6, outR6, incR6, [0, 1775, 2501, 5000, 0, 5001])
    assert rR6 < Fraction(1, 2)

    arcs_R7 = [(1, 0), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 3), (2, 5), (4, 2), (4, 6), (6, 1), (6, 2)]
    outR7, incR7 = build_digraph(7, arcs_R7)
    assert is_oriented(7, outR7) and is_source_free(7, incR7)
    rR7 = eval_randcl_exact(7, outR7, incR7, [149, 197, 194, 167, 0, 171, 0])
    assert rR7 < Fraction(1, 2)

    print(f"[PASS] Suite 3 (Target 3 Repair & RandCL): Semicomplete zero-loss ({sc1_checked}); "
          f"Non-MIS breaks (C4 cycle, W4=1/5, W5=0); "
          f"MIS-NormGreedy+CL-Repair breaks W6_NGR (SA={float(ratW6_sa):.6f}, M=10:{float(fam_vals[0][1]):.5f}, "
          f"M=100:{float(fam_vals[1][1]):.5f}, M=1000:{float(fam_vals[2][1]):.5f}) & W7_NGR_a3 ({float(ratW7):.6f}); "
          f"RandCL (T4=13/16, R6={float(rR6):.6f}, R7={float(rR7):.6f}).")

if __name__ == "__main__":
    suite1_audit_lane154()
    suite2_target2_theorems()
    suite3_target3_repair_and_randcl()
    print("ALL 3 EXACT INTEGER/FRACTION SUITES PASSED (EXIT 0).")
