#!/usr/bin/env python3
"""Exact integer and Fraction verifier for scratch/sqk-lane-cluster-hall-5col."""
from fractions import Fraction

def from_masks(out_masks):
    n = len(out_masks)
    out = list(out_masks)
    inn = [0] * n
    for u in range(n):
        assert (out[u] >> u) & 1 == 0, f"Loop at {u}"
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= (1 << u)
    return n, out, inn

def from_arcs(n, arcs):
    out = [0] * n
    for u, v in arcs:
        assert u != v
        out[u] |= (1 << v)
    return from_masks(out)

def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))

def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))

def is_strongly_connected(n, out, inn):
    all_m = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        q = 1
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != all_m:
            return False
    return True

def popcount(x):
    return bin(x).count("1")

def enum_qks_mask(n, mask, out, inn, max_sz=None):
    vs = [i for i in range(n) if (mask >> i) & 1]
    m = len(vs)
    r2 = [0] * n
    adj = [0] * n
    for u in vs:
        o = out[u] & mask
        r = (1 << u) | o
        t = o
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            r |= (out[j] & mask)
        r2[u] = r
        adj[u] = ((1 << u) | out[u] | inn[u]) & mask
    qks = []
    def dfs(idx, cur, cov, avail, sz):
        if cov == mask:
            qks.append(cur)
        if max_sz is not None and sz >= max_sz:
            return
        if idx >= m:
            return
        rem = avail
        for k in range(idx):
            rem &= ~(1 << vs[k])
        if cov != mask:
            mc = cov
            t = rem
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                mc |= r2[u]
            if mc != mask:
                return
        if not rem:
            return
        u = (rem & -rem).bit_length() - 1
        next_idx = idx
        while next_idx < m and vs[next_idx] <= u:
            next_idx += 1
        dfs(next_idx, cur | (1 << u), cov | r2[u], avail & ~adj[u], sz + 1)
        dfs(next_idx, cur, cov, avail & ~(1 << u), sz)
    dfs(0, 0, 0, mask, 0)
    # Independent direct validation of every returned QK
    for q in qks:
        cov = 0
        t = q
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            assert (out[u] & q) == 0
            cov |= r2[u]
        assert cov == mask
    return qks

def build_balls(n, out, inn, max_r=6):
    undir = [out[i] | inn[i] for i in range(n)]
    ball = [[0] * n for _ in range(max_r + 1)]
    for i in range(n):
        ball[0][i] = 1 << i
    for r in range(1, max_r + 1):
        for i in range(n):
            prev = ball[r - 1][i]
            cur = prev
            t = prev
            while t:
                j = (t & -t).bit_length() - 1
                t &= t - 1
                cur |= undir[j]
            ball[r][i] = cur
    return ball

def get_clusters(q_mask, k, ball):
    rem = q_mask
    clusters = []
    while rem:
        s = (rem & -rem).bit_length() - 1
        comp = 1 << s
        frontier = comp
        rem &= ~comp
        while frontier:
            u = (frontier & -frontier).bit_length() - 1
            frontier &= frontier - 1
            nxt = ball[2 * k][u] & rem
            comp |= nxt
            frontier |= nxt
            rem &= ~nxt
        bk = 0
        t = comp
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            bk |= ball[k][u]
        bk &= ~q_mask
        clusters.append((comp, bk))
    return clusters

def cluster_hall_deficit(q_mask, k, ball):
    return max(popcount(c) - popcount(bk) for c, bk in get_clusters(q_mask, k, ball))

def max_matching(n, q_mask, nb):
    mr = [-1] * n
    vmq = ((1 << n) - 1) & ~q_mask
    def aug(u, vis):
        cand = nb[u] & vmq & ~vis[0]
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            vis[0] |= (1 << v)
            if mr[v] == -1 or aug(mr[v], vis):
                mr[v] = u
                return True
        return False
    m = 0
    qm = q_mask
    while qm:
        u = (qm & -qm).bit_length() - 1
        qm &= qm - 1
        if aug(u, [0]):
            m += 1
    return m

# Constructors
def make_ch1_ce(m_extra, k):
    a_sz = 3 + m_extra
    n = 4 + a_sz + 3 * k
    arcs = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]
    a0 = 4
    for i in range(3):
        arcs.append((a0 + i, i))
    arcs += [(0, a0 + 2), (1, a0 + 0), (2, a0 + 1)]
    for j in range(a_sz):
        arcs.append((3, a0 + j))
    l0 = a0 + a_sz
    for i in range(3):
        for r in range(k):
            arcs.append((i, l0 + i * k + r))
    return from_arcs(n, arcs)

def make_sc_ch1_ce(m_extra, k):
    a_sz = 3 + m_extra
    n = 5 + a_sz + 3 * k
    r = 4
    arcs = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3), (r, 3)]
    a0 = 5
    for i in range(3):
        arcs.append((a0 + i, i))
    arcs += [(0, a0 + 2), (1, a0 + 0), (2, a0 + 1)]
    for j in range(a_sz):
        arcs.append((3, a0 + j))
        arcs.append((a0 + j, r))
    l0 = a0 + a_sz
    for i in range(3):
        for t in range(k):
            lf = l0 + i * k + t
            arcs.append((i, lf))
            arcs.append((lf, r))
    return from_arcs(n, arcs)

def make_coupled_hub(b, sub=False):
    n = 6 + 3 * b + (6 if sub else 0)
    arcs = []
    for i in range(3):
        arcs.append((i, (i + 1) % 3))
        arcs.append((3 + i, 3 + (i + 1) % 3))
        arcs.append((3 + i, i))
        arcs.append(((i + 1) % 3, 3 + i))
    idx = 6
    for i in range(3):
        for _ in range(b):
            arcs.append((3 + i, idx))
            idx += 1
    if sub:
        for i in range(3):
            p, q = idx, idx + 1
            idx += 2
            arcs.append((i, p))
            arcs.append((p, q))
    return from_arcs(n, arcs)

def suite1_distance4_cluster_replacement():
    # Verify Theorem 1 on a connected multi-cluster digraph: C_7 (0..6) and C_5 (11..15)
    # joined by a length-5 bridge 0->7->8->9<-10<-11 so {0} 2-doms {7,8} and {11} 2-doms {10,9},
    # giving genuine proper distance-<=4 clusters at undirected distance 5!
    n = 16
    arcs = [(i, (i + 1) % 7) for i in range(7)]
    arcs += [(0, 7), (7, 8), (8, 9), (10, 9), (11, 10)]
    arcs += [(11 + i, 11 + (i + 1) % 5) for i in range(5)]
    n, out, inn = from_arcs(n, arcs)
    assert is_source_free(n, inn)
    all_m = (1 << n) - 1
    qks = enum_qks_mask(n, all_m, out, inn, max_sz=7)
    min_sz = min(popcount(q) for q in qks)
    ball = build_balls(n, out, inn, 6)
    checked_proper = 0
    for q in qks:
        if popcount(q) != min_sz:
            continue
        clusters = get_clusters(q, 2, ball)
        for comp, b2 in clusters:
            vh = comp | b2
            # Verify H = D[vh] is source-free!
            t = vh
            while t:
                v = (t & -t).bit_length() - 1
                t &= t - 1
                assert (inn[v] & vh) != 0, f"Source {v} in H!"
            # Verify N^{<=2}[comp] <= vh
            r2_comp = comp
            t = comp
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                o = out[u]
                r2_comp |= o
                tt = o
                while tt:
                    w = (tt & -tt).bit_length() - 1
                    tt &= tt - 1
                    r2_comp |= out[w]
            assert (r2_comp & ~vh) == 0, "Orphaned 2-step target!"
            # Verify independence with Q \ comp
            q_rest = q & ~comp
            if q_rest:
                checked_proper += 1
                t = vh
                while t:
                    v = (t & -t).bit_length() - 1
                    t &= t - 1
                    assert ((out[v] | inn[v]) & q_rest) == 0, "Edge between V(H) and Q\\A!"
            assert popcount(b2) >= popcount(comp), "C_H2 failed!"
    assert checked_proper > 0
    print(f"[PASS] Suite 1 (Theorem 1: Distance-4 Cluster-Hall Replacement): verified {checked_proper} proper clusters (source-free, 0 orphans, auto-independent, C_H2 holds).")

def suite2_ch1_refutations():
    # 2a. Oriented C_H1_allmin fail at n=21
    n, out, inn = make_ch1_ce(2, 4)
    assert n == 21 and is_source_free(n, inn) and is_oriented(n, out, inn)
    qks = enum_qks_mask(n, (1 << n) - 1, out, inn, max_sz=6)
    min_sz = min(popcount(q) for q in qks)
    assert min_sz == 5
    ball = build_balls(n, out, inn, 6)
    min_qks = [q for q in qks if popcount(q) == min_sz]
    fails = sum(1 for q in min_qks if cluster_hall_deficit(q, 1, ball) > 0)
    assert fails == 13 and len(min_qks) == 20
    assert any(cluster_hall_deficit(q, 1, ball) <= 0 for q in qks)
    print(f"[PASS] Suite 2a (CH1_CE(2,4), n=21, ori, sf): min_qk=5, C_H1 fails on {fails}/{len(min_qks)} min QKs (refutes C_H1_allmin).")

    # 2b. Oriented C_H1_anymin fail at n=24 (ALL 16 min QKs fail!)
    n, out, inn = make_ch1_ce(2, 5)
    assert n == 24 and is_source_free(n, inn) and is_oriented(n, out, inn)
    qks = enum_qks_mask(n, (1 << n) - 1, out, inn, max_sz=6)
    min_sz = min(popcount(q) for q in qks)
    assert min_sz == 5
    ball = build_balls(n, out, inn, 6)
    min_qks = [q for q in qks if popcount(q) == min_sz]
    fails = sum(1 for q in min_qks if cluster_hall_deficit(q, 1, ball) > 0)
    assert fails == 16 and len(min_qks) == 16
    assert any(cluster_hall_deficit(q, 1, ball) <= 0 for q in qks)
    print(f"[PASS] Suite 2b (CH1_CE(2,5), n=24, ori, sf): min_qk=5, C_H1 fails on ALL {fails}/{len(min_qks)} min QKs (refutes C_H1_anymin); C_H1_any holds.")

    # 2c. Strongly Connected Oriented C_H1_anymin fail at n=29 (ALL 19 min QKs fail!)
    n, out, inn = make_sc_ch1_ce(3, 6)
    assert n == 29 and is_source_free(n, inn) and is_oriented(n, out, inn) and is_strongly_connected(n, out, inn)
    qks = enum_qks_mask(n, (1 << n) - 1, out, inn, max_sz=7)
    min_sz = min(popcount(q) for q in qks)
    assert min_sz == 6
    ball = build_balls(n, out, inn, 6)
    min_qks = [q for q in qks if popcount(q) == min_sz]
    fails = sum(1 for q in min_qks if cluster_hall_deficit(q, 1, ball) > 0)
    assert fails == 19 and len(min_qks) == 19
    assert any(cluster_hall_deficit(q, 1, ball) <= 0 for q in qks)
    print(f"[PASS] Suite 2c (SC_CH1_CE(3,6), n=29, SC ori): min_qk=6, C_H1 fails on ALL {fails}/{len(min_qks)} min QKs (refutes SC C_H1_anymin); C_H1_any holds.")

def suite3_hd3_and_tight():
    # 3a. Coupled multi-hub Hd3_any & C_H1_any
    for b, sub in [(4, False), (4, True), (5, False)]:
        n, out, inn = make_coupled_hub(b, sub)
        assert is_source_free(n, inn) and is_oriented(n, out, inn)
        qks = enum_qks_mask(n, (1 << n) - 1, out, inn, max_sz=b + 4)
        ball = build_balls(n, out, inn, 4)
        nb3 = [ball[3][i] & ~(1 << i) for i in range(n)]
        assert any(max_matching(n, q, nb3) == popcount(q) for q in qks)
        assert any(cluster_hall_deficit(q, 1, ball) <= 0 for q in qks)
    # 3b. Tight digraphs H2_allmin & Hd2_allmin check (C_7, C_5+C_4, C_7+C_4)
    for name, lens in [("C_7", [7]), ("C_5+C_4", [5, 4]), ("C_7+C_4", [7, 4])]:
        n = sum(lens)
        arcs = []
        off = 0
        for L in lens:
            for j in range(L):
                arcs.append((off + j, off + (j + 1) % L))
            off += L
        n, out, inn = from_arcs(n, arcs)
        qks = enum_qks_mask(n, (1 << n) - 1, out, inn, max_sz=n // 2)
        min_sz = min(popcount(q) for q in qks)
        assert min_sz == n // 2
        ball = build_balls(n, out, inn, 2)
        nb1 = [ball[1][i] & ~(1 << i) for i in range(n)]
        for q in qks:
            if popcount(q) == min_sz:
                assert max_matching(n, q, nb1) == min_sz
    print("[PASS] Suite 3 (Hd3_any on CoupledHub + Tight-Digraph H2_allmin exact witnesses).")

def lemma1_is_exact(n, out, inn, w):
    rem = (1 << n) - 1
    S = 0
    while rem:
        best_v = -1
        best_m = None
        t = rem
        while t:
            v = (t & -t).bit_length() - 1
            t &= t - 1
            np = ((1 << v) | out[v]) & rem
            nm = (inn[v] & ~np) & rem
            wp = sum(w[u] for u in range(n) if (np >> u) & 1)
            wm = sum(w[u] for u in range(n) if (nm >> u) & 1)
            margin = wp - wm
            if best_m is None or margin > best_m:
                best_m = margin
                best_v = v
        S |= (1 << best_v)
        rem &= ~((1 << best_v) | out[best_v] | inn[best_v])
    return S

def suite4_target2_lemma1_obstructions():
    # 4a. Exact 3-vertex SC oriented obstruction C_3 (chi=3) for 1-step CL lift of Lemma 1
    n, out, inn = from_arcs(3, [(0, 1), (1, 2), (2, 0)])
    w = [Fraction(1), Fraction(1), Fraction(10)]
    W = sum(w)
    S = lemma1_is_exact(n, out, inn, w)
    assert S == (1 << 1) # vertex 1
    npS = S | out[1]
    assert sum(w[u] for u in range(n) if (npS >> u) & 1) == Fraction(11) > W / 2
    R = ((1 << n) - 1) & ~npS
    assert R == (1 << 0)
    qps = enum_qks_mask(n, R, out, inn)
    assert qps == [1 << 0]
    Qp = qps[0]
    Q = Qp | (S & ~out[0])
    assert Q == (1 << 0)
    npQ = Q | out[0]
    wQ = sum(w[u] for u in range(n) if (npQ >> u) & 1)
    assert wQ == Fraction(2) and wQ / W == Fraction(1, 6) < Fraction(1, 2)
    print(f"[PASS] Suite 4a (Exact C_3 1-step CL Lemma-1 Obstruction): w(N^+[S])/W = 11/12 > 1/2, unique CL lift Q={{0}} has w(N^+[Q])/W = {wQ/W} < 1/2.")

    # 4b. Exact 4-vertex SC oriented bipartite obstruction C_4 (chi=2) for 2-step unblocked lift
    n, out, inn = from_arcs(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    r2_0 = (1 << 0) | out[0] | out[1]
    rem2 = ((1 << n) - 1) & ~r2_0
    assert rem2 == (1 << 3)
    assert (out[3] >> 0) & 1 == 1 # 3 -> 0 blocks S={0}!
    print("[PASS] Suite 4b (Exact C_4 2-step Unblocked Lift Obstruction): bipartite SC oriented, 3 in V\\N^{<=2}[0] has arc 3->0 blocking S={0}.")

    # 4c. Exact 7-vertex 5-colorable oriented OPT-Q' Lemma-1 lift failure witness
    n, out, inn = from_masks([66, 48, 3, 7, 64, 12, 40])
    assert is_oriented(n, out, inn)
    # Verify 5-coloring i -> i % 5 is proper
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                assert (u % 5) != (v % 5)
    w = [Fraction(x) for x in [11, 5, 7, 16, 1, 20, 9]]
    W = sum(w)
    assert W == Fraction(69)
    S = lemma1_is_exact(n, out, inn, w)
    npS = S
    for i in range(n):
        if (S >> i) & 1:
            npS |= out[i]
    wS = sum(w[u] for u in range(n) if (npS >> u) & 1)
    assert wS > W / 2
    R = ((1 << n) - 1) & ~npS
    qps = enum_qks_mask(n, R, out, inn)
    best_wQ = Fraction(0)
    for Qp in qps:
        npQp = 0
        for i in range(n):
            if (Qp >> i) & 1:
                npQp |= out[i]
        Q = Qp | (S & ~npQp)
        npQ = Q
        for i in range(n):
            if (Q >> i) & 1:
                npQ |= out[i]
        wQ = sum(w[u] for u in range(n) if (npQ >> u) & 1)
        if wQ > best_wQ:
            best_wQ = wQ
    assert best_wQ == Fraction(33) and best_wQ / W == Fraction(11, 23) < Fraction(1, 2)
    # Confirm SOME QK of D still achieves >= W/2
    all_qks = enum_qks_mask(n, (1 << n) - 1, out, inn)
    best_any = max(
        sum(w[u] for u in range(n) if ((Q | sum((out[i] for i in range(n) if (Q >> i) & 1), 0)) >> u) & 1)
        for Q in all_qks
    )
    assert best_any >= W / 2
    print(f"[PASS] Suite 4c (Exact 7v 5-col OPT-Q' Lemma-1 Failure Witness): w(N^+[S])/W = {wS}/{W} > 1/2, max over all Q' in Q(D[R]) gives {best_wQ}/{W} = {best_wQ/W} < 1/2, while best QK gives {best_any}/{W} >= 1/2.")

def main():
    suite1_distance4_cluster_replacement()
    suite2_ch1_refutations()
    suite3_hd3_and_tight()
    suite4_target2_lemma1_obstructions()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED!")

if __name__ == "__main__":
    main()
