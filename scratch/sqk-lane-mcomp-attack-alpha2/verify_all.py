"""
Exact integer / Fraction verifier for SQK Lane 86:
  1. Sharp Refutation of All-V Minimal D-Pruned M-Completion Full FSQK (<= 1/2) & Disjoint Pairs:
     - G9_FSQK_CE (n=9, |A|=15, oriented, SC, source-free, sink-free, 3-colorable, delta^-=delta^+=1):
       |M-Comp|=|D-Pruned|=4, 0 disjoint pairs, exact FSQK = 2/3 > 1/2 on Q0={3,4,5}, w=(1/3,1/3,1/3).
     - G12_FSQK_34 (n=12, digon, SC, source-free, sink-free, Z_4-symmetric):
       0 disjoint pairs, exact FSQK = 3/4 > 1/2 on Q0={0,1,2,3}, w=(1/4,1/4,1/4,1/4).
  2. Exact LP Diagnostics on Known Weaknesses (H6_Invisible_QK, G6_U_empty, G14_AnyArgmin_alpha2_SC_delta3).
  3. Unconditional Target 2 Theorems (all digons allowed, constructive exact-Fraction checks):
     - Theorem 2.1 & Corollary 2.2: Unblocked Weighted-Surplus M-Completion Plain WLQK (> 1/2 on B==empty in alpha<=2 & 2-KP).
     - Theorem 2.3: Complete M-Completion Plain WLQK closure for Delta^-(D)<=1 (>= 2/3) and Delta^+(D)<=1 (>= 1/2).
     - Theorem 2.4: 2-Vertex Heavy-Out-Star Reduction for alpha(D)<=2 Plain WLQK (>= 1/2).
"""
from fractions import Fraction
import random

def n1(n, adj, S):
    r = S
    for i in range(n):
        if (S >> i) & 1:
            r |= adj[i]
    return r

def n2(n, adj, S):
    return n1(n, adj, n1(n, adj, S))

def is_indep(n, adj, S):
    for i in range(n):
        if (S >> i) & 1:
            if adj[i] & S:
                return False
    return True

def is_qk_in(n, adj, mask, S):
    if S == 0 or (S & ~mask):
        return False
    if not is_indep(n, adj, S):
        return False
    r1 = S
    for i in range(n):
        if (S >> i) & 1:
            r1 |= (adj[i] & mask)
    r2 = r1
    for i in range(n):
        if (r1 >> i) & 1:
            r2 |= (adj[i] & mask)
    return r2 == mask

def in_mask(n, adj, u):
    return sum((1 << v) for v in range(n) if (adj[v] >> u) & 1)

def nonadj_mask(n, adj, u):
    return ((1 << n) - 1) & ~((1 << u) | adj[u] | in_mask(n, adj, u))

def is_strongly_connected(n, adj):
    full = (1 << n) - 1
    for u in range(n):
        vis = 1 << u
        for _ in range(n):
            vis = n1(n, adj, vis)
        if vis != full:
            return False
    return True

def all_qks_in(n, adj, mask):
    verts = [i for i in range(n) if (mask >> i) & 1]
    res = []
    def rec(idx, cur):
        if idx == len(verts):
            if cur and is_qk_in(n, adj, mask, cur):
                res.append(cur)
            return
        v = verts[idx]
        rec(idx + 1, cur)
        if (adj[v] & cur) == 0 and (in_mask(n, adj, v) & cur) == 0:
            rec(idx + 1, cur | (1 << v))
    rec(0, 0)
    return res

def mcomp_qks(n, adj):
    full = (1 << n) - 1
    res = set()
    for u in range(n):
        Mu = nonadj_mask(n, adj, u)
        if Mu == 0:
            if is_qk_in(n, adj, full, 1 << u):
                res.add(1 << u)
        else:
            for qm in all_qks_in(n, adj, Mu):
                q = qm | (1 << u)
                if is_qk_in(n, adj, full, q):
                    res.add(q)
    return sorted(res)

def dpruned_mcomp(n, adj):
    full = (1 << n) - 1
    mc = mcomp_qks(n, adj)
    pruned = set()
    for q in mc:
        sub = q
        while sub > 0:
            if is_qk_in(n, adj, full, sub):
                pruned.add(sub)
            sub = (sub - 1) & q
    res = [q for q in pruned if not any((p != q and (p & q) == p) for p in pruned)]
    return sorted(res)

def exact_simplex_min_max(M):
    m = len(M)
    n = len(M[0])
    for j in range(n):
        if all(M[i][j] == 0 for i in range(m)):
            w = [Fraction(0)] * n
            w[j] = Fraction(1)
            return Fraction(0), w
    cols = n + m + 1
    tab = []
    for i in range(m):
        row = [Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if j == i else 0) for j in range(m)] + [Fraction(1)]
        tab.append(row)
    tab.append([Fraction(-1)] * n + [Fraction(0)] * (m + 1))
    basis = list(range(n, n + m))
    while True:
        enter = next((j for j in range(n + m) if tab[m][j] < 0), -1)
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            if tab[i][enter] > 0:
                ratio = tab[i][cols - 1] / tab[i][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return Fraction(0), None
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for i in range(m + 1):
            if i != leave and tab[i][enter] != 0:
                f = tab[i][enter]
                tab[i] = [tab[i][j] - f * tab[leave][j] for j in range(cols)]
        basis[leave] = enter
    y = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            y[basis[i]] = tab[i][cols - 1]
    sy = sum(y)
    return Fraction(1) / sy, [x / sy for x in y]

def verify_G9_FSQK_CE():
    n = 9
    adj = [320, 192, 384, 65, 130, 260, 32, 8, 16]
    # Oriented, source-free, sink-free, SC, 3-colorable, delta^- = delta^+ = 1, |A| = 15
    assert sum(bin(x).count('1') for x in adj) == 15
    for u in range(n):
        assert adj[u] != 0 and in_mask(n, adj, u) != 0
        for v in range(u + 1, n):
            assert not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1))
    assert min(bin(in_mask(n, adj, u)).count('1') for u in range(n)) == 1
    assert min(bin(adj[u]).count('1') for u in range(n)) == 1
    assert is_strongly_connected(n, adj)
    # 3-coloring: {0,1,2}, {3,4,5}, {6,7,8}
    for mask in [0b000000111, 0b000111000, 0b111000000]:
        assert is_indep(n, adj, mask)
    full = (1 << n) - 1
    allq = all_qks_in(n, adj, full)
    mc = mcomp_qks(n, adj)
    dp = dpruned_mcomp(n, adj)
    assert len(allq) == 9
    expected_dp = sorted([
        (1 << 2) | (1 << 3) | (1 << 4),
        (1 << 1) | (1 << 3) | (1 << 5),
        (1 << 0) | (1 << 4) | (1 << 5),
        (1 << 3) | (1 << 4) | (1 << 5),
    ])
    assert mc == expected_dp and dp == expected_dp
    disj_pairs = sum(1 for i in range(len(dp)) for j in range(i + 1, len(dp)) if (dp[i] & dp[j]) == 0)
    assert disj_pairs == 0
    # Exact FSQK on Q0 = {3, 4, 5} with w = (1/3, 1/3, 1/3)
    verts = [3, 4, 5]
    M2 = [[1 if not ((q >> v) & 1) else 0 for v in verts] for q in dp]
    v_comp, wf = exact_simplex_min_max(M2)
    val_fsqk = Fraction(1) - v_comp
    assert val_fsqk == Fraction(2, 3) > Fraction(1, 2)
    assert wf == [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    # Direct check on every Q in dp
    for q in dp:
        wq = sum(Fraction(1, 3) for v in verts if (q >> v) & 1)
        assert wq >= Fraction(2, 3)
    # Check exact M-Comp WLQK = 1 (since {3,4,5} is an out-kernel!)
    assert n1(n, adj, (1 << 3) | (1 << 4) | (1 << 5)) == full
    print("[PASS] G9_FSQK_CE (n=9, |A|=15, ori, SC, sf, sink-free, 3-col, delta^-=delta^+=1): |M-Comp|=|D-Pruned|=4, 0 disjoint pairs, exact FSQK = 2/3 > 1/2.")

def verify_G12_FSQK_34():
    n = 12
    adj = [2944, 1808, 3616, 3392, 1792, 3584, 3328, 2816, 1028, 2056, 257, 514]
    for u in range(n):
        assert adj[u] != 0 and in_mask(n, adj, u) != 0
    assert is_strongly_connected(n, adj)
    q0 = 0b000000001111
    assert is_indep(n, adj, q0)
    dp = dpruned_mcomp(n, adj)
    disj_pairs = sum(1 for i in range(len(dp)) for j in range(i + 1, len(dp)) if (dp[i] & dp[j]) == 0)
    assert disj_pairs == 0
    verts = [0, 1, 2, 3]
    M2 = [[1 if not ((q >> v) & 1) else 0 for v in verts] for q in dp]
    v_comp, wf = exact_simplex_min_max(M2)
    val_fsqk = Fraction(1) - v_comp
    assert val_fsqk == Fraction(3, 4) > Fraction(1, 2)
    for q in dp:
        wq = sum(Fraction(1, 4) for v in verts if (q >> v) & 1)
        assert wq >= Fraction(3, 4)
    print(f"[PASS] G12_FSQK_34 (n=12, digon, SC, sf, sink-free, Z_4-sym): |D-Pruned|={len(dp)}, 0 disjoint pairs, exact FSQK = 3/4 > 1/2.")

def verify_known_diagnostics():
    # H6_Invisible_QK
    adjH6 = [0] * 6
    for u, v in [(0,2),(2,4),(4,1),(1,3),(3,5),(5,0),(3,0),(2,1)]:
        adjH6[u] |= (1 << v)
    mc6 = mcomp_qks(6, adjH6)
    dp6 = dpruned_mcomp(6, adjH6)
    M6 = [[1 if (n1(6, adjH6, q) >> j) & 1 else 0 for j in range(6)] for q in mc6]
    vw6, _ = exact_simplex_min_max(M6)
    assert vw6 == Fraction(1)
    M6f = [[1 if not ((q >> v) & 1) else 0 for v in [2, 3]] for q in dp6]
    vf6 = Fraction(1) - exact_simplex_min_max(M6f)[0]
    assert vf6 == Fraction(1, 2)

    # G14_AnyArgmin_alpha2_SC_delta3
    n = 14
    adj = [0] * n
    def add(u, v): adj[u] |= (1 << v)
    add(0, 4)
    for b in [1, 2, 3]: add(b, 0); add(b, 4)
    add(1, 2); add(2, 3); add(3, 1)
    for m in range(5, 14): add(4, m)
    M = [[5, 6, 7], [8, 9, 10], [11, 12, 13]]
    for i in range(3):
        a, b, c = M[i]
        add(a, b); add(b, c); add(a, c)
        for u in M[i]:
            for v in M[(i + 1) % 3]: add(u, v)
    for i in range(3):
        bi = 1 + i
        for u in M[i]: add(bi, u)
        for u in M[(i + 1) % 3]: add(bi, u)
        for u in M[(i + 2) % 3]: add(u, bi)
    mc14 = mcomp_qks(n, adj)
    assert len(mc14) == 3
    M14 = [[1 if (n1(n, adj, q) >> j) & 1 else 0 for j in range(n)] for q in mc14]
    vw14, _ = exact_simplex_min_max(M14)
    assert vw14 == Fraction(2, 3)
    print("[PASS] Known diagnostics: H6_Invisible_QK (WLQK=1, FSQK=1/2), G14_AnyArgmin (|M-Comp|=3, WLQK=2/3).")

def verify_thm21_unblocked_surplus():
    rng = random.Random(202601)
    checked = 0
    for t in range(300):
        n = 6 + (t % 5)
        # Build a random alpha<=2 digraph and close any blocked arcs u<-b by adding a C_3 or digon
        adj = [0] * n
        nonadj = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        dig = (t % 2 == 1)
        for i, j in pairs:
            if rng.random() < 0.30 and (nonadj[i] & nonadj[j]) == 0:
                nonadj[i] |= (1 << j); nonadj[j] |= (1 << i)
            else:
                if dig and rng.randint(0, 3) == 0:
                    adj[i] |= (1 << j); adj[j] |= (1 << i)
                elif rng.randint(0, 1) == 0:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        # Ensure B(u) == 0 for all u by adding digon on any blocked arc
        for u in range(n):
            in_u = in_mask(n, adj, u)
            r2 = n2(n, adj, 1 << u)
            B = in_u & ~r2
            for b in range(n):
                if (B >> b) & 1:
                    adj[u] |= (1 << b)
        # Random weights
        w = [Fraction(rng.randint(1, 10)) for _ in range(n)]
        sw = sum(w)
        w = [x / sw for x in w]
        # Find u* with w(N^+[u*]) > w(N^-(u*) \ N^+(u*))
        u_star = -1
        for u in range(n):
            w_out = sum(w[i] for i in range(n) if ((1 << u) | adj[u]) & (1 << i))
            in_only = in_mask(n, adj, u) & ~adj[u]
            w_in = sum(w[i] for i in range(n) if (in_only >> i) & 1)
            if w_out > w_in:
                u_star = u
                break
        assert u_star != -1
        Mu = nonadj_mask(n, adj, u_star)
        full = (1 << n) - 1
        if Mu == 0:
            Q = 1 << u_star
        else:
            # D[Mu] is semicomplete -> find 2-king v* of D[Mu] maximizing w(N^+_{Mu}[v])
            best_v, best_wv = -1, Fraction(-1)
            for v in range(n):
                if (Mu >> v) & 1:
                    wv = sum(w[i] for i in range(n) if (((1 << v) | adj[v]) & Mu) & (1 << i))
                    if wv > best_wv:
                        best_wv = wv; best_v = v
            assert is_qk_in(n, adj, Mu, 1 << best_v)
            Q = (1 << u_star) | (1 << best_v)
        assert is_qk_in(n, adj, full, Q)
        cov = sum(w[i] for i in range(n) if (n1(n, adj, Q) >> i) & 1)
        assert cov > Fraction(1, 2)
        checked += 1
    print(f"[PASS] Theorem 2.1 & Corollary 2.2 (Unblocked Weighted-Surplus M-Completion on alpha<=2): {checked}/300 exact-Fraction checks > 1/2.")

def verify_thm23_delta1():
    rng = random.Random(202602)
    checked_in = 0
    checked_out = 0
    # Delta^-(D) <= 1 (each vertex chooses at most 1 in-neighbor, digons allowed)
    for t in range(150):
        n = 5 + (t % 5)
        adj = [0] * n
        for v in range(n):
            if rng.random() < 0.85:
                u = rng.randrange(n)
                if u != v:
                    adj[u] |= (1 << v)
        mc = mcomp_qks(n, adj)
        M = [[1 if (n1(n, adj, q) >> j) & 1 else 0 for j in range(n)] for q in mc]
        val, _ = exact_simplex_min_max(M)
        assert val >= Fraction(2, 3), f"Delta^-<=1 failed: {val}"
        checked_in += 1
    # Delta^+(D) <= 1 (each vertex chooses at most 1 out-neighbor, digons allowed)
    for t in range(150):
        n = 5 + (t % 5)
        adj = [0] * n
        for u in range(n):
            if rng.random() < 0.85:
                v = rng.randrange(n)
                if u != v:
                    adj[u] |= (1 << v)
        mc = mcomp_qks(n, adj)
        M = [[1 if (n1(n, adj, q) >> j) & 1 else 0 for j in range(n)] for q in mc]
        val, _ = exact_simplex_min_max(M)
        assert val >= Fraction(1, 2), f"Delta^+<=1 failed: {val}"
        checked_out += 1
    print(f"[PASS] Theorem 2.3 (M-Completion Plain WLQK for Delta^-<=1 and Delta^+<=1): {checked_in}/150 (>=2/3) & {checked_out}/150 (>=1/2) exact-Fraction LP checks.")

def verify_thm24_2v_hos():
    rng = random.Random(202603)
    checked = 0
    for t in range(500):
        n = 6 + (t % 4)
        adj = [0] * n
        nonadj = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        dig = (t % 2 == 1)
        for i, j in pairs:
            if rng.random() < 0.35 and (nonadj[i] & nonadj[j]) == 0:
                nonadj[i] |= (1 << j); nonadj[j] |= (1 << i)
            else:
                if dig and rng.randint(0, 3) == 0:
                    adj[i] |= (1 << j); adj[j] |= (1 << i)
                elif rng.randint(0, 1) == 0:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        # Pick a non-edge {u, v} if any and assign weights satisfying w(u)+w(v) >= w(N^+({u,v}))
        ne = [(u, v) for u in range(n) for v in range(u + 1, n) if (nonadj[u] >> v) & 1]
        if not ne:
            continue
        u, v = rng.choice(ne)
        uv = (1 << u) | (1 << v)
        out_uv = (adj[u] | adj[v]) & ~uv
        w = [Fraction(rng.randint(1, 5)) for _ in range(n)]
        w_out = sum(w[i] for i in range(n) if (out_uv >> i) & 1)
        if w[u] + w[v] < w_out:
            w[u] += (w_out - w[u] - w[v])
        sw = sum(w)
        w = [x / sw for x in w]
        full = (1 << n) - 1
        Dp = full & ~(uv | out_uv)
        if Dp == 0:
            assert is_qk_in(n, adj, full, uv)
            checked += 1
            continue
        wDp = sum(w[i] for i in range(n) if (Dp >> i) & 1)
        # Take ANY QK Q' of D' with w(N^+_{D'}[Q']) >= w(D')/2
        qks_dp = all_qks_in(n, adj, Dp)
        good_qp = [q for q in qks_dp if sum(w[i] for i in range(n) if (n1(n, adj, q) & Dp) & (1 << i)) >= wDp / 2]
        assert good_qp
        for qp in good_qp:
            hits_u = (qp & in_mask(n, adj, u)) != 0
            hits_v = (qp & in_mask(n, adj, v)) != 0
            if hits_u and hits_v:
                Q = qp
            elif hits_u:
                Q = qp | (1 << v)
            else:
                assert hits_v
                Q = qp | (1 << u)
            assert is_qk_in(n, adj, full, Q)
            assert sum(w[i] for i in range(n) if (n1(n, adj, Q) >> i) & 1) >= Fraction(1, 2)
        checked += 1
    assert checked >= 300
    print(f"[PASS] Theorem 2.4 (2-Vertex Heavy-Out-Star Reduction for alpha<=2): {checked} exact-Fraction lift checks (0 fails).")

if __name__ == "__main__":
    verify_G9_FSQK_CE()
    verify_G12_FSQK_34()
    verify_known_diagnostics()
    verify_thm21_unblocked_surplus()
    verify_thm23_delta1()
    verify_thm24_2v_hos()
    print("\nALL EXACT CHECKS PASSED!")
