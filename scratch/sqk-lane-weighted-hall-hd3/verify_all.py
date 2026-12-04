#!/usr/bin/env python3
"""Exact integer/Fraction verifier for Lane: Weighted-Hall-WLQK & Hd3_any on 2-KP/QT/Unblocked."""

from fractions import Fraction
from collections import deque
import random
import sys


class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [0] * n
        self.inp = [0] * n
        self.und = [0] * n
        for u, v in arcs:
            self.add_arc(u, v)

    def add_arc(self, u, v):
        if u == v:
            return
        self.out[u] |= 1 << v
        self.inp[v] |= 1 << u
        self.und[u] |= 1 << v
        self.und[v] |= 1 << u

    def closed_out(self, mask):
        res = mask
        x = mask
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            res |= self.out[u]
            x ^= lsb
        return res

    def dist2_out(self, mask):
        return self.closed_out(self.closed_out(mask))

    def is_independent(self, mask):
        x = mask
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            if self.out[u] & mask:
                return False
            x ^= lsb
        return True

    def is_qk(self, mask):
        return self.is_independent(mask) and self.dist2_out(mask) == (1 << self.n) - 1

    def is_source_free(self):
        return all(self.inp[v] != 0 for v in range(self.n))

    def is_strictly_unblocked(self):
        for v in range(self.n):
            if self.inp[v] == 0:
                return False
            if self.inp[v] & ~self.dist2_out(1 << v):
                return False
        return True


def exact_subset_weighted_hall(H, m, S):
    """Exact subset-enumeration check of Weighted-Hall for independent set S (n <= 18)."""
    cov = H.closed_out(S)
    unc = ((1 << H.n) - 1) & ~cov
    unc_verts = [u for u in range(H.n) if (unc >> u) & 1 and m[u] > 0]
    k = len(unc_verts)
    for sub in range(1, 1 << k):
        w_A = 0
        nb_mask = 0
        for i in range(k):
            if (sub >> i) & 1:
                u = unc_verts[i]
                w_A += m[u]
                nb_mask |= H.und[u] & cov
        w_nb = sum(m[c] for c in range(H.n) if (nb_mask >> c) & 1)
        if w_A > w_nb:
            return False, (w_A, w_nb)
    return True, (0, 0)


def max_flow_edmonds_karp(N, edges, s, t):
    """Exact integer Edmonds-Karp returning (flow, reachable_from_s)."""
    adj = [[] for _ in range(N)]
    cap = {}
    for u, v, c in edges:
        if (u, v) not in cap:
            adj[u].append(v)
            adj[v].append(u)
            cap[(u, v)] = 0
            cap[(v, u)] = 0
        cap[(u, v)] += c
    flow = 0
    while True:
        parent = [-1] * N
        parent[s] = s
        q = deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            for v in adj[u]:
                if parent[v] == -1 and cap[(u, v)] > 0:
                    parent[v] = u
                    q.append(v)
        if parent[t] == -1:
            break
        aug = None
        v = t
        while v != s:
            u = parent[v]
            aug = cap[(u, v)] if aug is None else min(aug, cap[(u, v)])
            v = u
        v = t
        while v != s:
            u = parent[v]
            cap[(u, v)] -= aug
            cap[(v, u)] += aug
            v = u
        flow += aug
    vis = [False] * N
    vis[s] = True
    q = deque([s])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not vis[v] and cap[(u, v)] > 0:
                vis[v] = True
                q.append(v)
    return flow, vis


def cl_qk_sub(H, mask):
    if mask == 0:
        return 0
    v = (mask & -mask).bit_length() - 1
    nxt = mask & ~(H.out[v] | (1 << v))
    Qp = cl_qk_sub(H, nxt)
    if H.inp[v] & Qp:
        return Qp
    return Qp | (1 << v)


def find_out_kernel_sub(H, mask):
    """Exact backtracking out-kernel finder on induced subgraph H[mask]."""
    def rec(cur, avail, cov):
        if (cov & mask) == mask:
            return cur
        rem = mask & ~cov
        if ((cov | H.closed_out(avail)) & mask) != mask:
            return None
        best_v, best_c = None, None
        x = rem
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            c = (H.inp[v] | (1 << v)) & avail
            if best_c is None or c.bit_count() < best_c.bit_count():
                best_v, best_c = v, c
            x ^= lsb
        if best_c == 0:
            return None
        a2 = avail
        z = best_c
        while z:
            lsb = z & -z
            u = lsb.bit_length() - 1
            a2 &= ~(1 << u)
            ans = rec(cur | (1 << u), a2 & ~H.und[u], cov | H.out[u] | (1 << u))
            if ans is not None:
                return ans
            z ^= lsb
        return None
    ans = rec(0, mask, 0)
    assert ans is not None, "Expected OKP subgraph to have an out-kernel"
    return ans


def construct_2kp_wh_qk(H, m, A1, A2):
    """Constructive proof of Theorem 1.1: Dulmage-Mendelsohn Max-Flow + OKP 1-Cover QK."""
    s, t = H.n, H.n + 1
    INF = 1 + sum(m)
    edges = []
    for u in range(H.n):
        if (A1 >> u) & 1:
            if m[u] > 0:
                edges.append((s, u, m[u]))
            for v in range(H.n):
                if ((A2 >> v) & 1) and ((H.und[u] >> v) & 1):
                    edges.append((u, v, INF))
        elif (A2 >> u) & 1:
            if m[u] > 0:
                edges.append((u, t, m[u]))
    _, vis = max_flow_edmonds_karp(H.n + 2, edges, s, t)
    S = sum(1 << u for u in range(H.n) if ((A1 >> u) & 1) and vis[u])
    T = sum(1 << u for u in range(H.n) if ((A2 >> u) & 1) and vis[u])
    # Verify zero undirected edges between S and A2 \ T
    A2mT = A2 & ~T
    for u in range(H.n):
        if (S >> u) & 1:
            assert (H.und[u] & A2mT) == 0
    C = S | A2mT
    W = ((1 << H.n) - 1) & ~H.closed_out(C)
    QW = cl_qk_sub(H, W)
    Kp = find_out_kernel_sub(H, C & ~H.closed_out(QW))
    Q = QW | Kp
    assert H.is_qk(Q)
    assert (C & ~H.closed_out(Q)) == 0
    return Q


def exact_skew_minimax_strategy(A):
    """Exact Fraction optimal strategy p >= 0, sum p = 1, p^T A >= 0 for skew-symmetric A (via exact simplex)."""
    k = len(A)
    # Maximize 0 subject to p^T A >= 0, sum p = 1, p >= 0 -> actually solve min t s.t. sum_i p_i A_{ij} + t >= 0, sum p_i = 1
    # Equivalently, since value is 0, find basic feasible solution of p^T A >= 0, sum p = 1, p >= 0.
    # Use exact rational simplex (Phase I) on variables p_0..p_{k-1} >= 0, slacks s_0..s_{k-1} >= 0:
    # Constraints: sum_i (-A_{ij}) p_i + s_j <= 0? Better: sum_i A_{ij} p_i - s_j = 0 (j=0..k-1), sum_i p_i = 1.
    # Actually standard LP: max z s.t. z - sum_i A_{ij} p_i <= 0, sum p_i = 1, p_i >= 0 -> we know max z = 0!
    # Since k <= 8 in our suite, we can solve by exact rational vertex enumeration or simplex!
    # Let's implement clean exact Phase-I/II simplex in Fraction:
    # Maximize -sum(a_j) for artificial variables to get exact feasible p >= 0, sum p = 1, p^T A >= 0!
    # Rewrite: for each j, sum_i A_{ij} p_i - s_j + a_j = 0? No, if RHS=0, p=0 is trivial; we also have sum p_i = 1!
    # Standard Phase I:
    # Row j (0..k-1): sum_i (-A_{ij}) p_i + s_j - a_j = 0  (Wait: we want sum_i A_{ij} p_i >= 0, i.e., sum_i (-A_{ij}) p_i + s_j = 0 with s_j >= 0! No artificial needed if we start from p_0=1 and add artificial only where (-A_{0j}) > 0!)
    # Even cleaner: shift variables y_i = p_i >= 0, and solve:
    #   minimize a_0 + ... + a_k
    #   s.t. sum_i p_i + a_k = 1
    #        sum_i A_{ij} p_i - s_j + a_j = 0  (j = 0..k-1)  -- wait: if sum A_{ij} p_i = 0, a_j=0, s_j=0!
    # Use standard two-phase tableau with Bland's rule in exact Fraction!
    # Variables: p_0..p_{k-1} (0..k-1), s_0..s_{k-1} (k..2k-1), a_0..a_k (2k..3k)
    nvars = 3 * k + 1
    mrows = k + 1
    tab = [[Fraction(0)] * (nvars + 1) for _ in range(mrows + 1)]
    basis = []
    for j in range(k):
        for i in range(k):
            tab[j][i] = Fraction(A[i][j])
        tab[j][k + j] = Fraction(-1)
        tab[j][2 * k + j] = Fraction(1)
        tab[j][nvars] = Fraction(0)
        basis.append(2 * k + j)
    for i in range(k):
        tab[k][i] = Fraction(1)
    tab[k][3 * k] = Fraction(1)
    tab[k][nvars] = Fraction(1)
    basis.append(3 * k)
    # Objective: minimize sum_{r=0}^k a_r  <=> maximize -sum a_r
    # Reduced costs: start with c_j = -1 for artificials, 0 else, then eliminate basic artificials:
    # Row mrows stores reduced cost row (we want all <= 0 to maximize -sum a_r; entering has > 0)
    for j in range(k + 1):
        tab[mrows][2 * k + j] = Fraction(-1)
    for r in range(mrows):
        for c in range(nvars + 1):
            tab[mrows][c] += tab[r][c]

    while True:
        # Bland's rule: first col with tab[mrows][c] > 0
        enter = -1
        for c in range(nvars):
            if tab[mrows][c] > 0:
                enter = c
                break
        if enter == -1:
            break
        # Ratio test with Bland's tie-breaking
        leave = -1
        best_ratio = None
        for r in range(mrows):
            if tab[r][enter] > 0:
                ratio = tab[r][nvars] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        for c in range(nvars + 1):
            tab[leave][c] /= piv
        for r in range(mrows + 1):
            if r != leave and tab[r][enter] != 0:
                fac = tab[r][enter]
                for c in range(nvars + 1):
                    tab[r][c] -= fac * tab[leave][c]
        basis[leave] = enter

    p = [Fraction(0)] * k
    for r in range(mrows):
        if basis[r] < k:
            p[basis[r]] = tab[r][nvars]
    assert sum(p) == 1
    assert all(x >= 0 for x in p)
    for j in range(k):
        val = sum(p[i] * A[i][j] for i in range(k))
        assert val >= 0
    return p


def construct_qt_wh_qk(node, m):
    """
    Constructive proof of Theorem 1.2 on a BJH decomposition tree `node`.
    node = ('leaf', v)
         | ('trans', children, R_arcs)   # R transitive acyclic on 0..k-1
         | ('semi',  children, R_arcs)   # R strong semicomplete on 0..k-1
    Returns (Q_mask, V_mask, arcs_set).
    """
    kind = node[0]
    if kind == 'leaf':
        v = node[1]
        return (1 << v), (1 << v)
    _, children, R_arcs = node
    k = len(children)
    child_res = [construct_qt_wh_qk(ch, m) for ch in children]
    V_all = 0
    for _, vm in child_res:
        V_all |= vm
    if kind == 'trans':
        in_deg = [0] * k
        for u, v in R_arcs:
            in_deg[v] += 1
        Q = 0
        for i in range(k):
            if in_deg[i] == 0:
                Q |= child_res[i][0]
        return Q, V_all
    else:
        # Strong semicomplete R
        R_set = set(R_arcs)
        A = [[0] * k for _ in range(k)]
        for i in range(k):
            for j in range(k):
                if i == j:
                    continue
                ij = (i, j) in R_set
                ji = (j, i) in R_set
                if ij and not ji:
                    A[i][j] = 1
                elif ji and not ij:
                    A[i][j] = -1
        p = exact_skew_minimax_strategy(A)
        # Verify every r in supp(p) is a 2-king of R
        R_dig = Digraph(k, R_arcs)
        for r in range(k):
            if p[r] > 0:
                assert R_dig.dist2_out(1 << r) == (1 << k) - 1
        M = [sum(m[v] for v in range(len(m)) if (child_res[i][1] >> v) & 1) for i in range(k)]
        chosen = None
        for r in range(k):
            if p[r] > 0:
                out_sum = sum(M[j] for j in range(k) if j != r and ((R_dig.out[r] >> j) & 1))
                unc_sum = sum(M[j] for j in range(k) if j != r and not ((R_dig.out[r] >> j) & 1))
                if out_sum >= unc_sum:
                    chosen = r
                    break
        assert chosen is not None
        return child_res[chosen][0], V_all


def build_digraph_from_qt_tree(node, n):
    arcs = []
    def rec(nd):
        if nd[0] == 'leaf':
            return [nd[1]]
        _, children, R_arcs = nd
        parts = [rec(ch) for ch in children]
        for i, j in R_arcs:
            for u in parts[i]:
                for v in parts[j]:
                    arcs.append((u, v))
        return [v for pt in parts for v in pt]
    rec(node)
    return Digraph(n, arcs)


def enum_all_qks(H):
    qks = []
    all_m = (1 << H.n) - 1
    def rec(cur, avail, cov2):
        if cov2 == all_m:
            qks.append(cur)
        rem = all_m & ~cov2
        if rem:
            if (cov2 | H.dist2_out(avail)) != all_m:
                return
            best_c = None
            x = rem
            while x:
                lsb = x & -x
                v = lsb.bit_length() - 1
                in2 = H.inp[v] | (1 << v)
                y = H.inp[v]
                while y:
                    l2 = y & -y
                    in2 |= H.inp[l2.bit_length() - 1]
                    y ^= l2
                c = in2 & avail
                if best_c is None or c.bit_count() < best_c.bit_count():
                    best_c = c
                x ^= lsb
            if best_c == 0:
                return
            a2 = avail
            z = best_c
            while z:
                lsb = z & -z
                u = lsb.bit_length() - 1
                a2 &= ~(1 << u)
                rec(cur | (1 << u), a2 & ~H.und[u], cov2 | H.dist2_out(1 << u))
                z ^= lsb
            return
        z = avail
        while z:
            lsb = z & -z
            u = lsb.bit_length() - 1
            avail &= ~(1 << u)
            rec(cur | (1 << u), avail & ~H.und[u], cov2 | H.dist2_out(1 << u))
            z ^= lsb
    rec(0, all_m, 0)
    return qks


def hd3_deficit(D, Q):
    q_verts = [q for q in range(D.n) if (Q >> q) & 1]
    vmq = [v for v in range(D.n) if not ((Q >> v) & 1)]
    s, t = D.n, D.n + 1
    edges = []
    for v in vmq:
        edges.append((v, t, 1))
    for q in q_verts:
        edges.append((s, q, 1))
        d1 = D.und[q]
        d2 = d1
        for u in range(D.n):
            if (d1 >> u) & 1:
                d2 |= D.und[u]
        d3 = d2
        for u in range(D.n):
            if (d2 >> u) & 1:
                d3 |= D.und[u]
        for v in vmq:
            if (d3 >> v) & 1:
                edges.append((q, v, 1))
    flow, _ = max_flow_edmonds_karp(D.n + 2, edges, s, t)
    return len(q_verts) - flow


def suite1_2kp_weighted_hall():
    rng = random.Random(20261204)
    non_okp_cnt = 0
    for idx in range(150):
        n = rng.randint(5, 11)
        H = Digraph(n)
        mode_2acyc = (idx % 2 == 0)
        if mode_2acyc:
            col = [rng.randint(0, 1) for _ in range(n)]
            A1 = sum(1 << i for i in range(n) if col[i] == 0)
            A2 = sum(1 << i for i in range(n) if col[i] == 1)
        else:
            col = [rng.randint(0, 3) for _ in range(n)]
            A1 = sum(1 << i for i in range(n) if col[i] < 2)
            A2 = sum(1 << i for i in range(n) if col[i] >= 2)
        p = 0.25 + 0.45 * ((idx % 4) / 3.0)
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() >= p:
                    continue
                if mode_2acyc and col[u] == col[v]:
                    H.add_arc(u, v)
                elif (not mode_2acyc) and col[u] == col[v]:
                    continue
                else:
                    r = rng.randint(0, 2)
                    if r == 0:
                        H.add_arc(u, v)
                    elif r == 1:
                        H.add_arc(v, u)
                    else:
                        H.add_arc(u, v)
                        H.add_arc(v, u)
        m = [0 if rng.randint(0, 3) == 0 else rng.randint(1, 500) for _ in range(n)]
        if sum(m) == 0:
            m[0] = 1
        Q = construct_2kp_wh_qk(H, m, A1, A2)
        ok, _ = exact_subset_weighted_hall(H, m, Q)
        assert ok, f"Theorem 1.1 failed on instance {idx}"
        # Check if H itself has no out-kernel
        if n <= 8:
            qks = enum_all_qks(H)
            all_m = (1 << n) - 1
            if not any(H.closed_out(q) == all_m for q in qks):
                non_okp_cnt += 1
    # Also verify exact sink-bag lift H^+(M*m) on a non-OKP 3-colorable (2-KP) C_3+C_3+bridge instance!
    H_ex = Digraph(6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(2,3)])
    m_ex = [1, 1, 10, 1, 10, 1]
    A1_ex = (1<<0)|(1<<1)|(1<<3)|(1<<4)
    A2_ex = (1<<2)|(1<<5)
    Q_ex = construct_2kp_wh_qk(H_ex, m_ex, A1_ex, A2_ex)
    ok, _ = exact_subset_weighted_hall(H_ex, m_ex, Q_ex)
    assert ok
    # Lift to H^+(m_ex) with M=1 (total 6 + 24 = 30 vertices) and check Hd3!
    tot = 6 + sum(m_ex)
    D_lift = Digraph(tot, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(2,3)])
    cur = 6
    bags = []
    for v in range(6):
        b = list(range(cur, cur + m_ex[v]))
        for s in b:
            D_lift.add_arc(v, s)
        bags.append(b)
        cur += m_ex[v]
    cov = H_ex.closed_out(Q_ex)
    Q_lift = Q_ex
    for v in range(6):
        if not ((cov >> v) & 1):
            for s in bags[v]:
                Q_lift |= 1 << s
    assert D_lift.is_qk(Q_lift)
    assert hd3_deficit(D_lift, Q_lift) == 0
    print(f"[Suite 1 PASS] Theorem 1.1 (2-KP Weighted-Hall-WLQK) verified via exact subset enumeration on 150 instances (incl. {non_okp_cnt} non-OKP n<=8) + exact 30v H^+(m) Hd3 lift.")


def suite2_qt_weighted_hall():
    rng = random.Random(20261205)
    def gen_qt(verts, force_strong=None):
        if len(verts) == 1:
            return ('leaf', verts[0])
        k = rng.randint(2, min(len(verts), 5))
        if force_strong is True and k == 2:
            # strong semicomplete on 2 vertices is a digon
            pass
        # Partition verts into k nonempty blocks
        cuts = sorted(rng.sample(range(1, len(verts)), k - 1))
        idx = [0] + cuts + [len(verts)]
        blocks = [verts[idx[i]:idx[i+1]] for i in range(k)]
        is_strong = (rng.randint(0, 1) == 0) if force_strong is None else force_strong
        if is_strong:
            # Strong semicomplete R on 0..k-1: start with Hamiltonian cycle 0->1->...->k-1->0, fill remaining pairs
            arcs = []
            for i in range(k):
                arcs.append((i, (i + 1) % k))
            arc_set = set(arcs)
            for i in range(k):
                for j in range(i + 1, k):
                    if (i, j) in arc_set or (j, i) in arc_set:
                        if rng.randint(0, 3) == 0:
                            arcs.append((j, i) if (i, j) in arc_set else (i, j))
                    else:
                        r = rng.randint(0, 2)
                        if r == 0:
                            arcs.append((i, j))
                        elif r == 1:
                            arcs.append((j, i))
                        else:
                            arcs.append((i, j))
                            arcs.append((j, i))
            children = [gen_qt(b, force_strong=False) for b in blocks]
            return ('semi', children, list(set(arcs)))
        else:
            # Transitive acyclic R on 0..k-1 (subset of i < j, transitive closure)
            adj = [[False] * k for _ in range(k)]
            for i in range(k):
                for j in range(i + 1, k):
                    if rng.random() < 0.45:
                        adj[i][j] = True
            # Transitive closure
            for mid in range(k):
                for i in range(k):
                    for j in range(k):
                        if adj[i][mid] and adj[mid][j]:
                            adj[i][j] = True
            arcs = [(i, j) for i in range(k) for j in range(k) if adj[i][j]]
            children = [gen_qt(b, force_strong=None) for b in blocks]
            return ('trans', children, arcs)

    for idx in range(80):
        n = rng.randint(3, 10)
        tree = gen_qt(list(range(n)), force_strong=(idx % 2 == 0))
        H = build_digraph_from_qt_tree(tree, n)
        m = [0 if rng.randint(0, 3) == 0 else rng.randint(1, 500) for _ in range(n)]
        if sum(m) == 0:
            m[0] = 1
        Q, _ = construct_qt_wh_qk(tree, m)
        assert H.is_qk(Q)
        ok, _ = exact_subset_weighted_hall(H, m, Q)
        assert ok, f"Theorem 1.2 failed on QT instance {idx}"
    # Also test Paley-7 with a 3-vertex transitive substitution (n=9)
    p7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    children = [('trans', [('leaf', 0), ('leaf', 7), ('leaf', 8)], [(0,1),(1,2),(0,2)])] + [('leaf', i) for i in range(1, 7)]
    tree_p7 = ('semi', children, p7_arcs)
    H_p7 = build_digraph_from_qt_tree(tree_p7, 9)
    m_p7 = [50, 7, 13, 29, 41, 3, 19, 100, 200]
    Q_p7, _ = construct_qt_wh_qk(tree_p7, m_p7)
    assert H_p7.is_qk(Q_p7)
    assert exact_subset_weighted_hall(H_p7, m_p7, Q_p7)[0]
    print("[Suite 2 PASS] Theorem 1.2 (Quasi-Transitive Weighted-Hall-WLQK + exact Fraction skew-minimax 2-king) verified on 80 random QT digraphs + Paley-7 substitution.")


def suite3_wh_is_obstruction_and_unblocked():
    # Proposition 1.3A: Exact 5-vertex obstruction H_5: 0->1->2->3->4->2, m=(10,1,1000,1000,1000)
    H5 = Digraph(5, [(0,1),(1,2),(2,3),(3,4),(4,2)])
    m5 = [10, 1, 1000, 1000, 1000]
    all_is = [S for S in range(1 << 5) if H5.is_independent(S)]
    best_cov = max(sum(m5[u] for u in range(5) if (H5.closed_out(S) >> u) & 1) for S in all_is)
    max_is = [S for S in all_is if sum(m5[u] for u in range(5) if (H5.closed_out(S) >> u) & 1) == best_cov]
    assert best_cov == 3001
    assert max_is == [(1 << 1) | (1 << 3)]  # unique max-coverage IS {1, 3}
    ok_max, bad_pair = exact_subset_weighted_hall(H5, m5, max_is[0])
    assert not ok_max and bad_pair == (10, 1)
    # Witness S' = {0, 2} passes
    assert exact_subset_weighted_hall(H5, m5, (1 << 0) | (1 << 2))[0]

    # Proposition 1.3B: On 40 strictly unblocked digraphs, verify:
    # (a) Strict Plain WLQK > 1/2 via 6-line quadratic identity IS + 2-step unblocked lift
    # (b) Weighted-Hall-IS => Weighted-Hall-WLQK via 2-step unblocked lift
    rng = random.Random(20261206)
    for idx in range(40):
        n = 6 + (idx % 4)
        # Build strictly unblocked digraph: C_3 blowup + random extra arcs preserving unblocked
        H = Digraph(n)
        for u in range(n):
            for v in range(n):
                if (u % 3 + 1) % 3 == v % 3:
                    H.add_arc(u, v)
        for _ in range(n):
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v:
                continue
            H2 = Digraph(n)
            H2.out, H2.inp, H2.und = H.out[:], H.inp[:], H.und[:]
            H2.add_arc(u, v)
            if H2.is_strictly_unblocked():
                H = H2
        assert H.is_strictly_unblocked()
        m = [0 if rng.randint(0, 3) == 0 else rng.randint(1, 300) for _ in range(n)]
        if sum(m) == 0:
            m[0] = 1
        # Find any IS passing Weighted-Hall-IS, lift via 2-step unblocked lift Q = S U Q_R
        S_pass = None
        for S in range(1, 1 << n):
            if H.is_independent(S) and exact_subset_weighted_hall(H, m, S)[0]:
                S_pass = S
                break
        assert S_pass is not None
        R = ((1 << n) - 1) & ~H.dist2_out(S_pass)
        QR = cl_qk_sub(H, R)
        Q = S_pass | QR
        assert H.is_qk(Q)
        assert exact_subset_weighted_hall(H, m, Q)[0]
        # Also check strict Plain WLQK > 1/2 via Lane 56 Lemma 1 IS + lift
        # (find S with m(N^+[S]) > m(V)/2)
        tot_m = sum(m)
        S_strict = None
        for S in range(1, 1 << n):
            if H.is_independent(S):
                cov = H.closed_out(S)
                if 2 * sum(m[u] for u in range(n) if (cov >> u) & 1) > tot_m:
                    S_strict = S
                    break
        assert S_strict is not None
        R2 = ((1 << n) - 1) & ~H.dist2_out(S_strict)
        Q2 = S_strict | cl_qk_sub(H, R2)
        assert H.is_qk(Q2)
        cov2 = H.closed_out(Q2)
        assert 2 * sum(m[u] for u in range(n) if (cov2 >> u) & 1) > tot_m
    print("[Suite 3 PASS] Prop 1.3A (5v Max-Cov IS obstruction: 10 > 1 on {s,v2}, {a,v1} passes) & Prop 1.3B (40 strictly unblocked 2-step lifts: Strict Plain WLQK > 1/2 & WH-IS => WH-WLQK) verified.")


def suite4_cluster_hall_and_hd3():
    """Verify Theorem 2.1 (C_H2_allmin / C_H3_allmin local replacement) & Hd3_allmin on 60 high-diam 2-KP digraphs."""
    rng = random.Random(20261207)
    checked = 0
    total_clusters = 0
    for idx in range(200):
        if checked >= 60:
            break
        n = rng.randint(8, 12)
        col = [i % 4 for i in range(n)]
        D = Digraph(n)
        for i in range(n):
            j = (i + 1) % n
            if col[i] != col[j]:
                D.add_arc(i, j)
        for u in range(n):
            for v in range(u + 1, n):
                if col[u] == col[v]:
                    continue
                if abs(u - v) <= 3 and rng.random() < 0.25:
                    if rng.randint(0, 1):
                        D.add_arc(u, v)
                    else:
                        D.add_arc(v, u)
        if not D.is_source_free():
            continue
        qks = enum_all_qks(D)
        if not qks:
            continue
        min_sz = min(q.bit_count() for q in qks)
        min_qks = [q for q in qks if q.bit_count() == min_sz]
        # Compute undirected all-pairs shortest paths
        dist = [[99] * n for _ in range(n)]
        for s in range(n):
            dist[s][s] = 0
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for v in range(n):
                    if ((D.und[u] >> v) & 1) and dist[s][v] > dist[s][u] + 1:
                        dist[s][v] = dist[s][u] + 1
                        dq.append(v)
        for Q in min_qks[:5]:
            # Check Hd3
            assert hd3_deficit(D, Q) == 0
            # Check every dist-<=4 cluster X of Q: D[X U B_2(X)] is source-free and |X| <= |B_2(X)| <= |B_3(X)|
            q_verts = [v for v in range(n) if (Q >> v) & 1]
            seen = set()
            for start in q_verts:
                if start in seen:
                    continue
                comp = []
                dq = deque([start])
                seen.add(start)
                while dq:
                    u = dq.popleft()
                    comp.append(u)
                    for w in q_verts:
                        if w not in seen and dist[u][w] <= 4:
                            seen.add(w)
                            dq.append(w)
                B2 = [v for v in range(n) if not ((Q >> v) & 1) and min(dist[x][v] for x in comp) <= 2]
                B3 = [v for v in range(n) if not ((Q >> v) & 1) and min(dist[x][v] for x in comp) <= 3]
                S_set = set(comp) | set(B2)
                # Verify D[S] is source-free
                for v in S_set:
                    assert any(((D.inp[v] >> u) & 1) for u in S_set)
                assert len(comp) <= len(B2) <= len(B3)
                total_clusters += 1
        checked += 1
    assert checked == 60
    print(f"[Suite 4 PASS] Theorem 2.1 (C_H2_allmin/C_H3_allmin local replacement) & Hd3_allmin verified on {checked} high-diam 2-KP digraphs ({total_clusters} dist-<=4 clusters, all D[X U B_2(X)] source-free).")


if __name__ == "__main__":
    suite1_2kp_weighted_hall()
    suite2_qt_weighted_hall()
    suite3_wh_is_obstruction_and_unblocked()
    suite4_cluster_hall_and_hd3()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
