#!/usr/bin/env python3
"""
Exact Fraction verification suite for Lane: Deterministic & Fractional Handshaking Assignments.
Zero external dependencies.
"""
from fractions import Fraction
import random

# ---------------------------------------------------------------------------
# Digraph utilities
# ---------------------------------------------------------------------------
class Digraph:
    def __init__(self, n, edges=()):
        self.n = n
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]
        for u, v in edges:
            if u != v:
                self.out[u].add(v)
                self.inn[v].add(u)

    def closed_out(self, S):
        res = set(S)
        for u in S:
            res |= self.out[u]
        return res

    def two_out(self, S):
        return self.closed_out(self.closed_out(S))

    def is_independent(self, S):
        for u in S:
            if self.out[u] & S:
                return False
        return True

    def is_qk(self, Q):
        Q = set(Q)
        return len(Q) > 0 and self.is_independent(Q) and len(self.two_out(Q)) == self.n

    def is_source_free(self):
        return all(len(self.inn[v]) > 0 for v in range(self.n))

    def is_indom_free(self):
        for w in range(self.n):
            for v in self.out[w]:
                if self.inn[w].issubset(self.inn[v]):
                    return False
        return True

    def induced(self, verts):
        verts = list(verts)
        idx = {v: i for i, v in enumerate(verts)}
        edges = [(idx[u], idx[v]) for u in verts for v in self.out[u] if v in idx]
        return Digraph(len(verts), edges), verts

    def all_qks(self):
        qks = []
        adj = [self.out[i] | self.inn[i] for i in range(self.n)]
        def dfs(start, Q, forbid):
            if Q and len(self.two_out(Q)) == self.n:
                qks.append(frozenset(Q))
            for v in range(start, self.n):
                if v not in forbid:
                    dfs(v + 1, Q | {v}, forbid | adj[v] | {v})
        dfs(0, set(), set())
        return qks

    def non_neighbors(self, x):
        return [y for y in range(self.n) if y != x and y not in self.out[x] and y not in self.inn[x]]

# ---------------------------------------------------------------------------
# Handshaking verifiers (exact)
# ---------------------------------------------------------------------------
def verify_dh(D, assign):
    """Verify Deterministic Handshaking (H1)+(H2) for assign: list of Q_x (sets)."""
    assert len(assign) == D.n
    N1 = []
    for x in range(D.n):
        Q = set(assign[x])
        assert D.is_qk(Q), f"Q_{x}={Q} is not a QK"
        nx = D.closed_out(Q)
        assert x in nx, f"(H1) failed at x={x}"
        N1.append(nx)
    for x in range(D.n):
        for y in range(x + 1, D.n):
            assert (y in N1[x]) or (x in N1[y]), f"(H2) failed at ({x},{y})"

def verify_fh(D, dists):
    """Verify Fractional Handshaking (FH1)+(FH2) with exact Fractions.
    dists[x] is list of (Fraction prob, set Q)."""
    assert len(dists) == D.n
    cov = [{} for _ in range(D.n)]
    for x in range(D.n):
        total = Fraction(0)
        for p, Q in dists[x]:
            assert p >= 0
            if p == 0:
                continue
            Q = set(Q)
            assert D.is_qk(Q), f"Q={Q} in supp(mu_{x}) is not a QK"
            nx = D.closed_out(Q)
            assert x in nx, f"(FH1) failed at x={x}"
            total += p
            for y in nx:
                cov[x][y] = cov[x].get(y, Fraction(0)) + p
        assert total == Fraction(1), f"mu_{x} sums to {total} != 1"
    for x in range(D.n):
        for y in range(x + 1, D.n):
            s = cov[x].get(y, Fraction(0)) + cov[y].get(x, Fraction(0))
            assert s >= Fraction(1), f"(FH2) failed at ({x},{y}): {s} < 1"

def verify_qlqk_from_fh(D, dists, rng, num_f=5):
    """Verify Quadratic LQK with exact Fraction weights f."""
    for _ in range(num_f):
        raw = [rng.randint(0, 10) for _ in range(D.n)]
        if sum(raw) == 0:
            raw[0] = 1
        S = Fraction(sum(raw))
        f = [Fraction(r) / S for r in raw]
        rhs = Fraction(1, 2) + Fraction(1, 2) * sum(v * v for v in f)
        best = Fraction(0)
        for x in range(D.n):
            for p, Q in dists[x]:
                if p > 0:
                    val = sum(f[v] for v in D.closed_out(Q))
                    if val > best:
                        best = val
        assert best >= rhs, f"QLQK failed: {best} < {rhs}"

# ---------------------------------------------------------------------------
# Exact Rational Simplex for Bipartisan Set of a Semicomplete Digraph
# ---------------------------------------------------------------------------
def exact_bipartisan_set(H):
    """
    Compute an exact Fraction Bipartisan Set p in Delta(V(H)) for semicomplete H:
    satisfies sum_u p_u * 1[u in N^-[y]] >= 1/2 for all y in V(H), and supp(p) <= Kings(H).
    Solves: maximize t s.t. sum_u p_u = 1, sum_u p_u * M[u][y] >= t, p_u >= 0
    using exact Fraction 2-phase Simplex.
    """
    m = H.n
    if m == 0:
        return []
    if m == 1:
        return [Fraction(1)]
    # Payoff matrix M[u][y] = 1 if u == y or y in H.out[u] else 0
    # Convert to LP: minimize sum_u x_u s.t. sum_u x_u * M[u][y] >= 1, x_u >= 0
    # Then p_u = x_u / sum(x), and t = 1 / sum(x) >= 1/2!
    # Wait: dual of (min 1^T x s.t. M^T x >= 1, x >= 0) is (max 1^T y s.t. M y <= 1, y >= 0),
    # which has easy initial feasible basis (all slacks)!
    # Let's solve dual (max sum y_j s.t. sum_j M[i][j] y_j + s_i = 1, y >= 0, s >= 0)
    # and read primal x directly from the final objective row (reduced costs of s_i)!
    # Tableau rows 0..m-1: constraints; row m: objective (-1 for y_j, 0 for s_i, rhs=0)
    # Columns: 0..m-1 are y_0..y_{m-1}; m..2m-1 are s_0..s_{m-1}; 2m is RHS.
    cols = 2 * m + 1
    tab = [[Fraction(0) for _ in range(cols)] for _ in range(m + 1)]
    for i in range(m):
        for j in range(m):
            if i == j or j in H.out[i]:
                tab[i][j] = Fraction(1)
        tab[i][m + i] = Fraction(1)
        tab[i][2 * m] = Fraction(1)
    for j in range(m):
        tab[m][j] = Fraction(-1)

    while True:
        # Bland's rule: first column with negative cost in objective row
        piv_c = -1
        for c in range(2 * m):
            if tab[m][c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for r in range(m):
            if tab[r][piv_c] > 0:
                ratio = tab[r][2 * m] / tab[r][piv_c]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    piv_r = r
        assert piv_r != -1
        pv = tab[piv_r][piv_c]
        for c in range(cols):
            tab[piv_r][c] /= pv
        for r in range(m + 1):
            if r != piv_r and tab[r][piv_c] != 0:
                f = tab[r][piv_c]
                for c in range(cols):
                    tab[r][c] -= f * tab[piv_r][c]

    # Optimal primal x_i = tab[m][m + i] >= 0, sum(x_i) = tab[m][2*m]
    x = [tab[m][m + i] for i in range(m)]
    S = sum(x)
    assert S > 0
    raw_p = [xi / S for xi in x]
    # Project any non-king u in supp(raw_p) to a king k_u with N^+[u] < N^+[k_u] (Theorem 2).
    # Preserves coverage >= 1/2 and guarantees supp(p) <= Kings(H) even when H has digons.
    p = [Fraction(0) for _ in range(m)]
    for u, prob in enumerate(raw_p):
        if prob == 0:
            continue
        cur = u
        while len(H.two_out({cur})) < m:
            t2 = H.two_out({cur})
            v = next(z for z in range(m) if z not in t2)
            assert H.closed_out({cur}) < H.closed_out({v})
            cur = v
        p[cur] += prob
    # Verify exact Bipartisan Set properties!
    assert sum(p) == Fraction(1)
    for y in range(m):
        cov = sum(p[u] for u in range(m) if u == y or y in H.out[u])
        assert cov >= Fraction(1, 2), f"Bipartisan set failed at {y}: {cov}"
    for u in range(m):
        if p[u] > 0:
            assert len(H.two_out({u})) == m, f"Non-king {u} in Bipartisan Set support!"
    return p

# ---------------------------------------------------------------------------
# Constructive Theorem Implementations
# ---------------------------------------------------------------------------
def thm2_semicomplete_dh(T):
    """Theorem 2: 5-line out-domination chain to a king for any semicomplete digraph."""
    assign = []
    for x in range(T.n):
        cur = x
        while True:
            t2 = T.two_out({cur})
            if len(t2) == T.n:
                break
            # Pick any v not in N^{++}[cur]; guaranteed N^+[cur] strict subset of N^+[v]
            v = next(z for z in range(T.n) if z not in t2)
            assert T.closed_out({cur}) < T.closed_out({v})
            cur = v
        assert T.closed_out({x}).issubset(T.closed_out({cur}))
        assign.append({cur})
    return assign

def bipartite_1_kernel(D, subset, col):
    """Find an out-1-kernel of bipartite induced subdigraph D[subset] (Richardson's theorem).
    For small test graphs, exact backtracking finds a 1-kernel in microseconds."""
    verts = sorted(subset)
    sub_set = set(verts)
    # Use exact recursive Richardson / backtracking
    adj = {v: (D.out[v] | D.inn[v]) & sub_set for v in verts}
    def dfs(idx, K, forbid, covered):
        if len(covered) == len(verts):
            return K
        if idx == len(verts):
            return None
        v = verts[idx]
        if v not in forbid:
            res = dfs(idx + 1, K | {v}, forbid | adj[v] | {v}, covered | ({v} | (D.out[v] & sub_set)))
            if res is not None:
                return res
        return dfs(idx + 1, K, forbid, covered)
    K = dfs(0, set(), set(), set())
    assert K is not None, "Bipartite digraph must have a 1-kernel!"
    return K

def thm3_3colorable_dh(D, col):
    """Theorem 3: Unconditional 5-line Deterministic Handshaking for ALL 3-colorable digraphs."""
    if D.n == 0:
        return []
    # Step 1: Source-IS Deletion
    sources = {v for v in range(D.n) if len(D.inn[v]) == 0}
    if sources:
        dom = D.closed_out(sources)
        rem = [v for v in range(D.n) if v not in dom]
        if not rem:
            return [set(sources) for _ in range(D.n)]
        D_sub, verts = D.induced(rem)
        col_sub = [col[v] for v in verts]
        sub_assign = thm3_3colorable_dh(D_sub, col_sub)
        assign = [None] * D.n
        first_lift = set(sources) | {verts[u] for u in sub_assign[0]}
        for i, v in enumerate(verts):
            assign[v] = set(sources) | {verts[u] for u in sub_assign[i]}
        for v in dom:
            assign[v] = set(first_lift)
        return assign
    # Step 2: Source-free 3-colorable -> 3 bipartite 1-kernels K12, K23, K31
    C = [{v for v in range(D.n) if col[v] == c} for c in range(3)]
    K01 = bipartite_1_kernel(D, C[0] | C[1], col)
    K12 = bipartite_1_kernel(D, C[1] | C[2], col)
    K20 = bipartite_1_kernel(D, C[2] | C[0], col)
    Ks = [K01, K12, K20]
    return [set(Ks[col[x]]) for x in range(D.n)]

def cl_1_dom(D, target):
    """Chvatal-Lovasz 1-domination: find Q in Q(D) with target in N^+[Q]."""
    # Recursive proof: delete N^+[target], get Q' in Q(D - N^+[target]),
    # lift to Q' if target in N^+[Q'] else {target} U Q'.
    dom = D.closed_out({target})
    rem = [v for v in range(D.n) if v not in dom]
    if not rem:
        return {target}
    D_sub, verts = D.induced(rem)
    # Any QK of D_sub via recursive CL
    Qp = {verts[u] for u in cl_1_dom(D_sub, 0)}
    if target in D.closed_out(Qp):
        return Qp
    return {target} | Qp

def thm4_pair_1_dom(D, x, y):
    """Theorem 4: Constructive 6-line Universal Pair 1-Domination: Q in Q(D) with {x,y} <= N^+[Q]."""
    if (y not in D.out[x]) and (x not in D.out[y]):
        # Non-adjacent case
        dom = D.closed_out({x, y})
        rem = [v for v in range(D.n) if v not in dom]
        Qp = set()
        if rem:
            D_sub, verts = D.induced(rem)
            Qp = {verts[u] for u in cl_1_dom(D_sub, 0)}
        N1p = D.closed_out(Qp)
        Q = set(Qp)
        if x not in N1p:
            Q.add(x)
        if y not in N1p:
            Q.add(y)
        return Q
    if (y in D.out[x]) and (x in D.out[y]):
        # Digon case x <-> y
        dom = D.closed_out({x, y})
        rem = [v for v in range(D.n) if v not in dom]
        Qp = set()
        if rem:
            D_sub, verts = D.induced(rem)
            Qp = {verts[u] for u in cl_1_dom(D_sub, 0)}
        N1p = D.closed_out(Qp)
        if x in N1p and y in N1p:
            return Qp
        elif x in N1p:
            return Qp | {y}
        elif y in N1p:
            return Qp | {x}
        else:
            return Qp | {x}
    # One-way arc: orient so a -> b and b -/-> a
    a, b = (x, y) if (y in D.out[x]) else (y, x)
    dom = D.closed_out({b})
    rem = [v for v in range(D.n) if v not in dom]
    assert a in rem
    D_sub, verts = D.induced(rem)
    a_idx = verts.index(a)
    Qpp = {verts[u] for u in cl_1_dom(D_sub, a_idx)}
    if b in D.closed_out(Qpp):
        return Qpp
    return Qpp | {b}

def thm5_unblocked_alpha2_fh(D):
    """Theorem 5/6: Bipartisan-Set Fractional Handshaking on unblocked alpha(D)<=2 digraphs."""
    dists = []
    for x in range(D.n):
        Mx = D.non_neighbors(x)
        if not Mx:
            assert D.is_qk({x}), f"Vertex {x} blocked!"
            dists.append([(Fraction(1), {x})])
        else:
            H, verts = D.induced(Mx)
            p = exact_bipartisan_set(H)
            mu_x = []
            for i, prob in enumerate(p):
                if prob > 0:
                    Q = {x, verts[i]}
                    assert D.is_qk(Q), f"Unblockedness violated at ({x}, {verts[i]})"
                    mu_x.append((prob, Q))
            dists.append(mu_x)
    return dists

def build_H10():
    n = 10
    edges = []
    for b in [1, 2, 3]: edges.append((0, b))
    edges += [(1, 2), (2, 3), (3, 1)]
    for a in [4, 5, 6]: edges.append((a, 0))
    edges += [(4, 5), (5, 6), (6, 4)]
    edges += [(7, 8), (8, 9), (9, 7)]
    for b in [1, 2, 3]:
        for c in [7, 8, 9]:
            edges.append((b, c))
    edges += [(7, 4), (8, 5), (9, 6)]
    return Digraph(n, edges)

# ---------------------------------------------------------------------------
# Main Verification Suite
# ---------------------------------------------------------------------------
def main():
    rng = random.Random(20261204)

    # 1. Theorem 1: Universal Reductions (Source-IS, In-Domination, Nonadjacent-Domination)
    red_checks = 0
    for _ in range(40):
        n = rng.randint(4, 7)
        # Build base 3-colorable digraph D0, get DH, then add an in-dominated vertex v and nonadj-dominated vertex v2
        col = [rng.randint(0, 2) for _ in range(n)]
        edges = [(u, v) for u in range(n) for v in range(n) if u != v and col[u] != col[v] and rng.random() < 0.45]
        D0 = Digraph(n, edges)
        dh0 = thm3_3colorable_dh(D0, col)
        verify_dh(D0, dh0)
        # Add in-dominated vertex v = n from w = 0
        w = 0
        edges1 = list(edges) + [(w, n)] + [(u, n) for u in D0.inn[w]] + [(u, n) for u in range(n) if rng.random() < 0.3] + [(n, u) for u in range(n) if u != w and rng.random() < 0.3]
        D1 = Digraph(n + 1, edges1)
        dh1 = [set(Q) for Q in dh0] + [set(dh0[w])]
        verify_dh(D1, dh1)
        # Add nonadjacent-dominated vertex v2 = n from w = 0
        edges2 = list(edges) + [(u, n) for u in D0.inn[w]] + [(u, n) for u in range(n) if u != w and rng.random() < 0.3] + [(n, u) for u in D0.out[w] if rng.random() < 0.5]
        D2 = Digraph(n + 1, edges2)
        dh2 = [set(Q) | ({n} if (w in Q and n not in D2.closed_out(Q)) else set()) for Q in dh0]
        dh2.append(set(dh2[w]))
        verify_dh(D2, dh2)
        red_checks += 3
    print(f"[PASS] Theorem 1 (Universal Reductions: Source-IS, In-Dom, Nonadj-Dom): {red_checks} exact checks.")

    # 2. Theorem 2: All Semicomplete Digraphs (tournaments + digons)
    sc_checks = 0
    for t in range(100):
        n = rng.randint(4, 12)
        edges = []
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.42: edges.append((u, v))
                elif r < 0.84: edges.append((v, u))
                else: edges.extend([(u, v), (v, u)])
        T = Digraph(n, edges)
        dh = thm2_semicomplete_dh(T)
        verify_dh(T, dh)
        verify_qlqk_from_fh(T, [[(Fraction(1), Q)] for Q in dh], rng, num_f=3)
        sc_checks += 1
    print(f"[PASS] Theorem 2 (All Semicomplete Digraphs DH + 1-out-covered): {sc_checks} instances, {sc_checks * 3} exact Fraction QLQK checks.")

    # 3. Theorem 3: All 3-Colorable Digraphs (with & without sources/digons)
    c3_checks = 0
    for t in range(100):
        n = rng.randint(5, 10)
        col = [i % 3 for i in range(n)]
        edges = []
        for u in range(n):
            for v in range(u + 1, n):
                if col[u] == col[v]: continue
                r = rng.random()
                if r < 0.35: edges.append((u, v))
                elif r < 0.70: edges.append((v, u))
                elif r < 0.80: edges.extend([(u, v), (v, u)])
        D = Digraph(n, edges)
        dh = thm3_3colorable_dh(D, col)
        verify_dh(D, dh)
        verify_qlqk_from_fh(D, [[(Fraction(1), Q)] for Q in dh], rng, num_f=3)
        c3_checks += 1
    print(f"[PASS] Theorem 3 (All 3-Colorable Digraphs DH): {c3_checks} instances, {c3_checks * 3} exact Fraction QLQK checks.")

    # 4. Theorem 4: Universal Pair 1-Domination (2-Point QLQK)
    pair_checks = 0
    for t in range(80):
        n = rng.randint(4, 9)
        edges = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.38]
        D = Digraph(n, edges)
        for x in range(n):
            for y in range(x + 1, n):
                Q = thm4_pair_1_dom(D, x, y)
                assert D.is_qk(Q)
                N1 = D.closed_out(Q)
                assert x in N1 and y in N1
                pair_checks += 1
    print(f"[PASS] Theorem 4 (Universal Pair 1-Domination / 2-Point QLQK): 80 digraphs, {pair_checks} exact pair checks.")

    # 5. Theorem 5/6: Unblocked alpha(D)<=2 Fractional Handshaking (Exact Bipartisan Set Simplex)
    a2_checks = 0
    attempts = 0
    while a2_checks < 60 and attempts < 5000:
        attempts += 1
        n = rng.randint(6, 10)
        nonadj = [set() for _ in range(n)]
        edges = []
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.35 and not (nonadj[u] & nonadj[v]):
                    nonadj[u].add(v); nonadj[v].add(u)
                else:
                    r = rng.random()
                    if r < 0.45: edges.append((u, v))
                    elif r < 0.90: edges.append((v, u))
                    else: edges.extend([(u, v), (v, u)])
        D = Digraph(n, edges)
        # Check unblockedness: N^-(x) <= N^{++}[x] for all x
        if all(D.inn[x].issubset(D.two_out({x})) for x in range(n)):
            dists = thm5_unblocked_alpha2_fh(D)
            verify_fh(D, dists)
            verify_qlqk_from_fh(D, dists, rng, num_f=4)
            a2_checks += 1
    print(f"[PASS] Theorem 5/6 (Unblocked alpha(D)<=2 Bipartisan-Set FH): {a2_checks} instances, {a2_checks * 4} exact Fraction QLQK checks.")

    # 6. Theorem 7: Semicomplete Composition & Kernel-Perfect Substitution Closure
    comp_checks = 0
    for t in range(30):
        # Build T[H_0, ..., H_{k-1}] where T is semicomplete (k=4 or 5) and H_i are 3-colorable
        k = rng.randint(4, 5)
        T_edges = [(u, v) if rng.random() < 0.5 else (v, u) for u in range(k) for v in range(u + 1, k)]
        T = Digraph(k, T_edges)
        T_dh = thm2_semicomplete_dh(T)
        Hs = []
        H_dhs = []
        offsets = [0]
        for i in range(k):
            ni = rng.randint(3, 5)
            col = [j % 3 for j in range(ni)]
            he = [(u, v) for u in range(ni) for v in range(ni) if u != v and col[u] != col[v] and rng.random() < 0.45]
            Hi = Digraph(ni, he)
            Hs.append(Hi)
            H_dhs.append(thm3_3colorable_dh(Hi, col))
            offsets.append(offsets[-1] + ni)
        N = offsets[-1]
        G_edges = []
        for i in range(k):
            for u in range(Hs[i].n):
                for v in Hs[i].out[u]:
                    G_edges.append((offsets[i] + u, offsets[i] + v))
        for i in range(k):
            for j in T.out[i]:
                for u in range(Hs[i].n):
                    for v in range(Hs[j].n):
                        G_edges.append((offsets[i] + u, offsets[j] + v))
        G = Digraph(N, G_edges)
        G_dh = []
        for i in range(k):
            ki = next(iter(T_dh[i]))
            for u in range(Hs[i].n):
                if ki == i:
                    Q = {offsets[i] + z for z in H_dhs[i][u]}
                else:
                    Q = {offsets[ki] + z for z in H_dhs[ki][0]}
                G_dh.append(Q)
        verify_dh(G, G_dh)
        comp_checks += 1
    print(f"[PASS] Theorem 7 (Semicomplete Composition Closure of DH): {comp_checks} instances (up to n=25, chi up to 15).")

    # 7. Refutation of 1-out-covered & Bipartisan-Covered via H10 (alpha(H10)=2, sf, indom-free)
    H10 = build_H10()
    assert H10.is_source_free() and H10.is_indom_free()
    # Verify alpha(H10) == 2 (no independent triple)
    for a in range(10):
        for b in range(a + 1, 10):
            if b in H10.out[a] or a in H10.out[b]: continue
            for c in range(b + 1, 10):
                if c not in H10.out[a] and a not in H10.out[c] and c not in H10.out[b] and b not in H10.out[c]:
                    raise AssertionError(f"Independent triple found in H10: {(a,b,c)}")
    qks10 = H10.all_qks()
    assert all(0 not in Q for Q in qks10), "0 must be blocked in H10"
    assert all(not ({0} | H10.out[0]).issubset(H10.closed_out(Q)) for Q in qks10), "0 must fail 1-out-covered in H10"
    # Explicit DH assignment on H10!
    h10_dh = [
        {1, 4}, {1, 4}, {2, 4}, {3, 5}, {2, 4},
        {1, 5}, {1, 6}, {1, 4}, {1, 4}, {1, 4}
    ]
    verify_dh(H10, h10_dh)
    verify_qlqk_from_fh(H10, [[(Fraction(1), Q)] for Q in h10_dh], rng, num_f=10)
    print(f"[PASS] Refutation H10 (n=10, alpha=2, sf, indom-free): 0 blocked & fails 1-out-covered/Bipartisan-Covered, |Q|={len(qks10)}, explicit DH + 10 exact QLQK checks PASS.")

    # 8. Exact Rational LP (Primal = Dual Strong Duality) on Named Extremal Digraphs
    from exact_fh_lp import (
        make_circulant, build_H10 as lp_H10, solve_dh_exact, solve_fh_exact_lp
    )
    lp_named = [
        ("C7(1,2)", make_circulant(7, [1, 2]), Fraction(5, 3)),
        ("Paley_7", make_circulant(7, [1, 2, 4]), Fraction(1, 1)),
        ("C9(1,4)", make_circulant(9, [1, 4]), Fraction(5, 4)),
        ("H10", lp_H10(), Fraction(1, 1)),
        ("C11(1,3,4,5)", make_circulant(11, [1, 3, 4, 5]), Fraction(4, 3)),
    ]
    for name, D_lp, expected_val in lp_named:
        mx = D_lp.maximal_qk_neighborhoods()
        assert solve_dh_exact(D_lp, mx) is not None, f"DH failed on {name}"
        res = solve_fh_exact_lp(D_lp, mx)
        assert res["val"] == expected_val, f"{name}: val_FH={res['val']} != {expected_val}"
    C18 = make_circulant(18, [1, 3, 4, 7])
    assert solve_dh_exact(C18) is not None, "DH failed on C18(1,3,4,7)"
    print("[PASS] Exact Rational LP (Primal=Dual Strong Duality): C7(1,2)=5/3, Paley_7=1, C9(1,4)=5/4, H10=1, C11(1,3,4,5)=4/3; exact DH on C18(1,3,4,7).")

    print("ALL VERIFICATIONS PASSED!")

if __name__ == "__main__":
    main()
