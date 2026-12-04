#!/usr/bin/env python3
"""
Exact Fraction verification suite for Lane: FSQK on Generalized Break,
3-Colorable Off-Coloring Families, and alpha(D) <= 2 Digraphs.
"""
import random
from fractions import Fraction

# ---------------------------------------------------------------------------
# Basic digraph utilities
# ---------------------------------------------------------------------------
def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert u != v
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    return n, out, inn

def is_source_free(n, out, inn):
    return all(inn[v] != 0 for v in range(n))

def closed_out(n, out, S):
    r = S
    for u in range(n):
        if (S >> u) & 1:
            r |= out[u]
    return r

def two_dom(n, out, S):
    return closed_out(n, out, closed_out(n, out, S))

def is_indep(n, out, S):
    for u in range(n):
        if ((S >> u) & 1) and (out[u] & S):
            return False
    return True

def is_qk(n, out, S):
    full = (1 << n) - 1
    return is_indep(n, out, S) and two_dom(n, out, S) == full

def filter_minimal(sets):
    uniq = sorted(set(sets), key=lambda x: (x.bit_count(), x))
    res = []
    for s in uniq:
        if not any((r & s) == r for r in res):
            res.append(s)
    return res

def enumerate_all_qks(n, out, inn):
    full = (1 << n) - 1
    reach2 = [two_dom(n, out, 1 << u) for u in range(n)]
    suf = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suf[i] = suf[i + 1] | reach2[i]
    res = []
    def dfs(idx, cur, forb, dom):
        if dom == full:
            res.append(cur)
        if idx == n:
            return
        if (dom | suf[idx]) != full:
            return
        if not ((forb >> idx) & 1):
            dfs(idx + 1, cur | (1 << idx), forb | out[idx] | inn[idx] | (1 << idx), dom | reach2[idx])
        dfs(idx + 1, cur, forb, dom)
    dfs(0, 0, 0, 0)
    return res

def enumerate_minimal_qks(n, out, inn):
    return filter_minimal(enumerate_all_qks(n, out, inn))

def enumerate_kernels_on(n, out, inn, sub):
    verts = [i for i in range(n) if (sub >> i) & 1]
    k = len(verts)
    reach1 = [(out[v] | (1 << v)) & sub for v in verts]
    suf = [0] * (k + 1)
    for i in range(k - 1, -1, -1):
        suf[i] = suf[i + 1] | reach1[i]
    res = []
    def dfs(idx, cur, forb, dom):
        if dom == sub:
            res.append(cur)
            return
        if idx == k:
            return
        if (dom | suf[idx]) != sub:
            return
        u = verts[idx]
        if not ((forb >> u) & 1):
            dfs(idx + 1, cur | (1 << u), forb | out[u] | inn[u] | (1 << u), dom | reach1[idx])
        dfs(idx + 1, cur, forb, dom)
    dfs(0, 0, 0, 0)
    return res

def lift_to_H_plus(n, out, fam_H):
    full = (1 << n) - 1
    lifted = []
    for S in fam_H:
        cov = closed_out(n, out, S)
        leaves = (~cov) & full
        lifted.append(S | (leaves << n))
    return filter_minimal(lifted)

def is_bipartite_sub(n, out, inn, sub):
    color = [-1] * n
    for s in range(n):
        if not ((sub >> s) & 1) or color[s] != -1:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            nbrs = (out[u] | inn[u]) & sub
            for v in range(n):
                if (nbrs >> v) & 1:
                    if color[v] == -1:
                        color[v] = color[u] ^ 1
                        stack.append(v)
                    elif color[v] == color[u]:
                        return False
    return True

def count_disjoint_pairs(fam):
    m = len(fam)
    return sum(1 for i in range(m) for j in range(i + 1, m) if (fam[i] & fam[j]) == 0)

# ---------------------------------------------------------------------------
# Exact Fraction Simplex for val_FSQK(n, fam)
# Solves: max sum_j y_j  s.t.  sum_j A_{i,j} y_j <= 1 (i=0..n-1), y_j >= 0
# Returns (val = 1 / opt, mu_dict, dual_w) with exact primal+dual verification!
# ---------------------------------------------------------------------------
def exact_val_fsqk(n, fam):
    assert len(fam) > 0
    m = len(fam)
    cols = m + n
    tab = [[Fraction(0) for _ in range(cols + 1)] for _ in range(n + 1)]
    for i in range(n):
        for j in range(m):
            if (fam[j] >> i) & 1:
                tab[i][j] = Fraction(1)
        tab[i][m + i] = Fraction(1)
        tab[i][cols] = Fraction(1)
    for j in range(m):
        tab[n][j] = Fraction(-1)

    basis = [m + i for i in range(n)]
    while True:
        # Bland's rule for guaranteed finite termination in exact arithmetic
        enter = -1
        for c in range(cols):
            if tab[n][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(n):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][cols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(n + 1):
            if r == leave:
                continue
            f = tab[r][enter]
            if f != 0:
                row_l = tab[leave]
                row_r = tab[r]
                for c in range(cols + 1):
                    row_r[c] -= f * row_l[c]
        basis[leave] = enter

    opt = tab[n][cols]
    val = Fraction(1) / opt
    # Extract primal mu and dual w and verify strong duality!
    y = [Fraction(0)] * m
    for r in range(n):
        if basis[r] < m:
            y[basis[r]] = tab[r][cols]
    mu = [yj * val for yj in y]
    assert sum(mu) == 1
    assert all(p >= 0 for p in mu)
    max_prob = max(sum(mu[j] for j in range(m) if (fam[j] >> i) & 1) for i in range(n))
    assert max_prob == val

    # Dual variables are the reduced costs of the slack variables tab[n][m + i]
    u_dual = [tab[n][m + i] for i in range(n)]
    assert sum(u_dual) == opt
    w_dual = [ui * val for ui in u_dual]
    assert sum(w_dual) == 1
    assert all(wi >= 0 for wi in w_dual)
    min_w = min(sum(w_dual[i] for i in range(n) if (fam[j] >> i) & 1) for j in range(m))
    assert min_w == val
    return val, mu, w_dual

# ---------------------------------------------------------------------------
# Exact Fraction Bipartisan Set on a source-free semicomplete digraph H[T]
# Returns pi in Delta(T) with pi[v] <= 1/2 and Pr[v in N^+[u]] >= 1/2 for all v in T.
# ---------------------------------------------------------------------------
def exact_bipartisan_set(nT, outT):
    # Check if any vertex v has no strict in-neighbor in T (must have a digon partner since T is source-free)
    for v in range(nT):
        strict_in = [u for u in range(nT) if u != v and ((outT[u] >> v) & 1) and not ((outT[v] >> u) & 1)]
        if not strict_in:
            # v has a digon partner u (since source-free)
            partners = [u for u in range(nT) if u != v and ((outT[u] >> v) & 1) and ((outT[v] >> u) & 1)]
            assert partners
            u = partners[0]
            pi = [Fraction(0)] * nT
            pi[v] = Fraction(1, 2)
            pi[u] = Fraction(1, 2)
            return pi

    # Solve skew-symmetric game: find pi >= 0, sum pi = 1, sum_x pi_x M_{x,y} >= 0 for all y,
    # where M_{x,y} = 1[x->y strict] - 1[y->x strict].
    # Equivalent LP with shifted matrix A_{x,y} = M_{x,y} + 2 >= 1:
    #   min sum_x z_x  s.t.  sum_x z_x A_{x,y} >= 1 (all y), z_x >= 0
    # Dual: max sum_y w_y  s.t.  sum_y A_{x,y} w_y <= 1 (all x), w_y >= 0.
    # By skew-symmetry of M, optimal value is 1/2 (since min_pi max_y pi^T (M+2) e_y = 2),
    # and the dual solution w normalized gives pi!
    A = [[Fraction(2) for _ in range(nT)] for _ in range(nT)]
    for x in range(nT):
        for y in range(nT):
            if x == y:
                continue
            xy = (outT[x] >> y) & 1
            yx = (outT[y] >> x) & 1
            if xy and not yx:
                A[x][y] = Fraction(3)
            elif yx and not xy:
                A[x][y] = Fraction(1)
    # Solve max sum_y w_y s.t. sum_y A[x][y] w_y <= 1, w_y >= 0
    cols = 2 * nT
    tab = [[Fraction(0) for _ in range(cols + 1)] for _ in range(nT + 1)]
    for x in range(nT):
        for y in range(nT):
            tab[x][y] = A[x][y]
        tab[x][nT + x] = Fraction(1)
        tab[x][cols] = Fraction(1)
    for y in range(nT):
        tab[nT][y] = Fraction(-1)
    basis = [nT + x for x in range(nT)]
    while True:
        enter = next((c for c in range(cols) if tab[nT][c] < 0), -1)
        if enter == -1:
            break
        leave = -1
        best_r = None
        for r in range(nT):
            a = tab[r][enter]
            if a > 0:
                rat = tab[r][cols] / a
                if best_r is None or rat < best_r or (rat == best_r and basis[r] < basis[leave]):
                    best_r = rat
                    leave = r
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(nT + 1):
            if r == leave:
                continue
            f = tab[r][enter]
            if f != 0:
                for c in range(cols + 1):
                    tab[r][c] -= f * tab[leave][c]
        basis[leave] = enter
    opt = tab[nT][cols]
    assert opt == Fraction(1, 2)
    # Dual slacks tab[nT][nT + x] sum to 1/2 and satisfy sum_x u_x A[x][y] >= 1!
    pi = [tab[nT][nT + x] * 2 for x in range(nT)]
    assert sum(pi) == 1
    assert all(p >= 0 and p <= Fraction(1, 2) for p in pi)
    for y in range(nT):
        cov = pi[y] + sum(pi[x] for x in range(nT) if (outT[x] >> y) & 1)
        assert cov >= Fraction(1, 2)
    return pi

# ---------------------------------------------------------------------------
# Constructive Exact Algorithm for Theorem B (No-Odd-Cycle Tail Closure)
# ---------------------------------------------------------------------------
def kosaraju_sccs_topo(verts, out):
    """Return SCCs of induced subdigraph on verts in topological order (source SCCs first)."""
    vset = set(verts)
    vis = set()
    order = []
    def dfs1(u):
        vis.add(u)
        for v in verts:
            if v not in vis and ((out[u] >> v) & 1):
                dfs1(v)
        order.append(u)
    for u in verts:
        if u not in vis:
            dfs1(u)
    vis.clear()
    sccs = []
    def dfs2(u, comp):
        vis.add(u)
        comp.append(u)
        for v in verts:
            if v not in vis and ((out[v] >> u) & 1):
                dfs2(v, comp)
    for u in reversed(order):
        if u not in vis:
            comp = []
            dfs2(u, comp)
            sccs.append(comp)
    return sccs

def theorem_B_construct(n, nT, out, inn):
    """
    Construct exact distribution mu in Delta(Q(H)) proving val_FSQK(H+) <= 1/2
    for source-free H = T u S with H[T] semicomplete, H[S] no odd directed cycle,
    and no arcs S -> T.
    """
    assert is_source_free(n, out, inn)
    # Start with Bipartisan Set on T (or empty distribution if nT == 0)
    if nT > 0:
        outT = [out[u] & ((1 << nT) - 1) for u in range(nT)]
        pi = exact_bipartisan_set(nT, outT)
        dist = {1 << u: pi[u] for u in range(nT) if pi[u] > 0}
    else:
        dist = {0: Fraction(1)}

    # SCC decomposition of H[S] in topological order
    S_verts = list(range(nT, n))
    sccs = kosaraju_sccs_topo(S_verts, out)
    for comp in sccs:
        if len(comp) == 1:
            s = comp[0]
            # Partition dist into D_s, B_s, F_s
            pD = Fraction(0)
            pB = Fraction(0)
            pF = Fraction(0)
            cat = {}
            for Q, prob in dist.items():
                d1 = closed_out(n, out, Q)
                if (d1 >> s) & 1:
                    cat[Q] = 'D'
                    pD += prob
                elif (closed_out(n, out, d1) >> s) & 1:
                    cat[Q] = 'B'
                    pB += prob
                else:
                    cat[Q] = 'F'
                    pF += prob
            assert pF <= Fraction(1, 2), f"pF={pF} > 1/2 at s={s}"
            q_s = max(Fraction(0), Fraction(1) - Fraction(1, 2) / pB) if pB > 0 else Fraction(0)
            new_dist = {}
            for Q, prob in dist.items():
                c = cat[Q]
                if c == 'D':
                    new_dist[Q] = new_dist.get(Q, Fraction(0)) + prob
                elif c == 'F':
                    Q2 = Q | (1 << s)
                    new_dist[Q2] = new_dist.get(Q2, Fraction(0)) + prob
                else:
                    if q_s > 0:
                        Q2 = Q | (1 << s)
                        new_dist[Q2] = new_dist.get(Q2, Fraction(0)) + prob * q_s
                    if q_s < 1:
                        new_dist[Q] = new_dist.get(Q, Fraction(0)) + prob * (1 - q_s)
            dist = new_dist
        else:
            # Strongly connected with no odd directed cycle => 2-color by directed distance parity
            color = {comp[0]: 0}
            queue = [comp[0]]
            comp_set = set(comp)
            while queue:
                u = queue.pop(0)
                for v in comp:
                    if (out[u] >> v) & 1:
                        if v not in color:
                            color[v] = color[u] ^ 1
                            queue.append(v)
                        else:
                            assert color[v] == (color[u] ^ 1), "Odd directed cycle found in S!"
            maskA = sum(1 << v for v in comp if color[v] == 0)
            maskB = sum(1 << v for v in comp if color[v] == 1)
            new_dist = {}
            for Q, prob in dist.items():
                d1 = closed_out(n, out, Q)
                QA = Q | (maskA & ~d1)
                QB = Q | (maskB & ~d1)
                new_dist[QA] = new_dist.get(QA, Fraction(0)) + prob * Fraction(1, 2)
                new_dist[QB] = new_dist.get(QB, Fraction(0)) + prob * Fraction(1, 2)
            dist = new_dist

    # Verify exact certificate
    assert sum(dist.values()) == 1
    for Q, prob in dist.items():
        assert prob > 0
        assert is_qk(n, out, Q), f"Not a QK: {bin(Q)}"
    for v in range(n):
        p_in = sum(prob for Q, prob in dist.items() if (Q >> v) & 1)
        p_cov = sum(prob for Q, prob in dist.items() if (closed_out(n, out, Q) >> v) & 1)
        assert p_in <= Fraction(1, 2), f"Pr[{v} in Q] = {p_in} > 1/2"
        assert p_cov >= Fraction(1, 2), f"Pr[{v} in N+[Q]] = {p_cov} < 1/2"
    return dist

def make_paley(p):
    qr = {(x * x) % p for x in range(1, p)}
    arcs = [(i, j) for i in range(p) for j in range(p) if i != j and (j - i) % p in qr]
    return make_digraph(p, arcs)

def main():
    print("=================================================================")
    print("1. VERIFYING THEOREM A: alpha(D) <= 2 Two Disjoint QKs & FSQK<=1/2")
    print("=================================================================")
    # Exhaustive n=4 oriented alpha=2
    cnt4 = 0
    edges4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for mask in range(3 ** len(edges4)):
        x = mask
        arcs = []
        for u, v in edges4:
            m = x % 3; x //= 3
            if m == 1: arcs.append((u, v))
            elif m == 2: arcs.append((v, u))
        n, out, inn = make_digraph(4, arcs)
        if not is_source_free(n, out, inn): continue
        # Check alpha == 2
        has3 = any(is_indep(n, out, (1<<a)|(1<<b)|(1<<c))
                   for a in range(4) for b in range(a+1,4) for c in range(b+1,4))
        has2 = any(is_indep(n, out, (1<<a)|(1<<b)) for a in range(4) for b in range(a+1,4))
        if has3 or not has2: continue
        cnt4 += 1
        minQ = enumerate_minimal_qks(n, out, inn)
        assert count_disjoint_pairs(minQ) >= 1
        # Verify No-Forced-Vertex Claim constructively for every x
        for vx in range(4):
            assert any(not ((q >> vx) & 1) for q in minQ)
    print(f"  [PASS] All {cnt4} oriented source-free alpha=2 digraphs on n=4 have >=1 disjoint QK pair & no forced vertex.")

    # Paley_7 - (0,1) and Paley_11 - (0,1)
    for p in (7, 11):
        n, out, inn = make_paley(p)
        out[0] &= ~(1 << 1)
        inn[1] &= ~(1 << 0)
        minQ = enumerate_minimal_qks(n, out, inn)
        allQ = enumerate_all_qks(n, out, inn)
        valD, _, _ = exact_val_fsqk(n, minQ)
        lhp = lift_to_H_plus(n, out, allQ)
        valHp, _, _ = exact_val_fsqk(2 * n, lhp)
        print(f"  [PASS] Paley_{p}-(0,1) (alpha=2): exact val(D)={valD}, disj(D)={count_disjoint_pairs(minQ)}, "
              f"exact val(H+)={valHp}, disj(H+)={count_disjoint_pairs(lhp)}")
        assert valD <= Fraction(1, 2) and valHp <= Fraction(1, 2)

    print("\n=================================================================")
    print("2. VERIFYING THEOREM B: No-Odd-Cycle Tail Closure (Exact Fraction)")
    print("=================================================================")
    rng = random.Random(20261204)
    # Test 60 random Semicomplete + No-Odd-Cycle Tail (both acyclic S and digon-tree/bipartite SCCs in S)
    # including 15 with T = Paley_7!
    for trial in range(60):
        if trial < 15:
            nT = 7
            _, outP, _ = make_paley(7)
            arcs = [(u, v) for u in range(7) for v in range(7) if (outP[u] >> v) & 1]
        elif trial < 25:
            nT = 0 # pure no-odd-cycle source-free digraph!
            arcs = []
        else:
            nT = rng.choice([2, 3, 4, 5])
            while True:
                arcs = []
                for i in range(nT):
                    for j in range(i + 1, nT):
                        r = rng.random()
                        if r < 0.15: arcs.extend([(i, j), (j, i)])
                        elif r < 0.575: arcs.append((i, j))
                        else: arcs.append((j, i))
                _, oT, iT = make_digraph(nT, arcs)
                if is_source_free(nT, oT, iT):
                    break
        # Build S as a sequence of 2..4 SCCs (either singleton or bipartite strongly connected)
        num_sccs = rng.randint(2, 4)
        cur = nT
        scc_list = []
        for idx in range(num_sccs):
            if idx == 0 and nT == 0:
                # First SCC must be nontrivial bipartite so digraph is source-free
                sz = rng.choice([2, 4])
            else:
                sz = rng.choice([1, 1, 2, 4])
            comp = list(range(cur, cur + sz))
            cur += sz
            scc_list.append(comp)
            if sz == 2:
                arcs.extend([(comp[0], comp[1]), (comp[1], comp[0])])
            elif sz == 4:
                # Directed 4-cycle (bipartite, strongly connected, no odd directed cycle)
                arcs.extend([(comp[0], comp[1]), (comp[1], comp[2]), (comp[2], comp[3]), (comp[3], comp[0])])
                if rng.random() < 0.5:
                    arcs.append((comp[1], comp[0]))
            # Add forward arcs from earlier vertices (T or earlier SCCs) into comp
            earlier = list(range(0, comp[0]))
            if sz == 1:
                # Must have at least 1 in-neighbor from earlier
                k = rng.randint(1, min(3, len(earlier)))
                for u in rng.sample(earlier, k):
                    arcs.append((u, comp[0]))
            else:
                for v in comp:
                    for u in earlier:
                        if rng.random() < 0.25:
                            arcs.append((u, v))
        n = cur
        n, out, inn = make_digraph(n, list(set(arcs)))
        dist = theorem_B_construct(n, nT, out, inn)
    print("  [PASS] All 60 exact rational Theorem B constructions (15 Paley_7+tail, 10 pure no-odd-cycle, 35 semicomplete+tail) verified!")

    print("\n=================================================================")
    print("3. EXACT FRACTION VERIFICATION OF ALL REFUTATION WITNESSES")
    print("=================================================================")
    # 3a. Break n=5 M1 fail
    n, out, inn = make_digraph(5, [(0,2),(1,0),(1,3),(2,1),(2,3),(3,0),(3,4)])
    nT = 3
    maskS = ((1 << n) - 1) ^ ((1 << nT) - 1)
    minQ = enumerate_minimal_qks(n, out, inn)
    spec_M1 = [q for q in minQ if (q & ~maskS) == 0]
    for v in range(nT):
        M1 = maskS & ~out[v] & ~inn[v]
        for Av in enumerate_kernels_on(n, out, inn, M1):
            if is_qk(n, out, (1 << v) | Av): spec_M1.append((1 << v) | Av)
    v_m1, _, _ = exact_val_fsqk(n, filter_minimal(spec_M1))
    v_full, _, _ = exact_val_fsqk(n, minQ)
    print(f"  [PASS] Break n=5 (T=3,S=2) M1-spec fail: exact val_M1={v_m1}, val_full={v_full}")
    assert v_m1 == Fraction(1) and v_full == Fraction(1, 3)

    # 3b. Break n=5 M2 fail
    n, out, inn = make_digraph(5, [(0,2),(0,3),(1,0),(2,1),(3,2),(3,4),(4,1)])
    minQ = enumerate_minimal_qks(n, out, inn)
    spec_M2 = [q for q in minQ if (q & ~maskS) == 0]
    for v in range(nT):
        M2 = maskS & ~two_dom(n, out, 1 << v) & ~inn[v]
        for Av in enumerate_kernels_on(n, out, inn, M2):
            if is_qk(n, out, (1 << v) | Av): spec_M2.append((1 << v) | Av)
    v_m2, _, _ = exact_val_fsqk(n, filter_minimal(spec_M2))
    v_full, _, _ = exact_val_fsqk(n, minQ)
    print(f"  [PASS] Break n=5 (T=3,S=2) M2-spec fail: exact val_M2={v_m2}, val_full={v_full}")
    assert v_m2 == Fraction(1) and v_full == Fraction(1, 2)

    # 3c. Break n=6 M1 u M2 fail on H+
    n, out, inn = make_digraph(6, [(0,4),(1,0),(1,3),(2,0),(2,1),(3,5),(5,2)])
    nT = 3
    maskS = ((1 << n) - 1) ^ ((1 << nT) - 1)
    allQ = enumerate_all_qks(n, out, inn)
    spec_M12 = [q for q in allQ if (q & ~maskS) == 0]
    for v in range(nT):
        for M in (maskS & ~out[v] & ~inn[v], maskS & ~two_dom(n, out, 1 << v) & ~inn[v]):
            for Av in enumerate_kernels_on(n, out, inn, M):
                if is_qk(n, out, (1 << v) | Av): spec_M12.append((1 << v) | Av)
    v_hp_m12, _, _ = exact_val_fsqk(2 * n, lift_to_H_plus(n, out, spec_M12))
    v_hp_full, _, _ = exact_val_fsqk(2 * n, lift_to_H_plus(n, out, allQ))
    print(f"  [PASS] Break n=6 (T=3,S=3) M1uM2(H+) fail: exact val_M12(H+)={v_hp_m12}, val_full(H+)={v_hp_full}")
    assert v_hp_m12 == Fraction(1) and v_hp_full == Fraction(1, 2)

    # 3d. 3-colorable n=7 maxbip fail
    n, out, inn = make_digraph(7, [(0,1),(1,2),(1,3),(1,5),(1,6),(4,3),(5,0),(5,4),(6,2),(6,5)])
    full = (1 << n) - 1
    max_bips = []
    for U in range(1, 1 << n):
        if is_bipartite_sub(n, out, inn, U):
            if not any(not ((U >> v) & 1) and is_bipartite_sub(n, out, inn, U | (1 << v)) for v in range(n)):
                max_bips.append(U)
    mb_qks = []
    for U in max_bips:
        for K in enumerate_kernels_on(n, out, inn, U):
            if is_qk(n, out, K): mb_qks.append(K)
    mb_qks = filter_minimal(mb_qks)
    v_mb = Fraction(1) if not mb_qks else exact_val_fsqk(n, mb_qks)[0]
    v_full, _, _ = exact_val_fsqk(n, enumerate_minimal_qks(n, out, inn))
    print(f"  [PASS] 3-col n=7 F_maxbip fail: |F_maxbip|={len(mb_qks)}, exact val_maxbip={v_mb}, val_full={v_full}")
    assert v_mb == Fraction(1) and v_full <= Fraction(1, 2)

    # Helper for 3-colorable allcol F1 and F12
    def get_allcol(n, out, inn, include_F2):
        full = (1 << n) - 1
        res = []
        for I in range(1, 1 << n):
            if is_indep(n, out, I) and is_bipartite_sub(n, out, inn, full ^ I):
                for K in enumerate_kernels_on(n, out, inn, full ^ I):
                    res.append(K)
                if include_F2:
                    sub = full & ~closed_out(n, out, I)
                    for K in enumerate_kernels_on(n, out, inn, sub):
                        Q = K | (I & ~closed_out(n, out, K))
                        if is_qk(n, out, Q): res.append(Q)
        return filter_minimal(res)

    # 3e. 3-colorable n=10 F1_allcol fail
    n, out, inn = make_digraph(10, [(0,1),(0,8),(1,6),(2,0),(2,4),(2,9),(3,1),(4,5),(4,9),(5,0),
                                    (6,8),(7,0),(7,2),(7,6),(8,1),(8,3),(8,4),(8,9),(9,5),(9,7)])
    F1_all = get_allcol(n, out, inn, False)
    F12_all = get_allcol(n, out, inn, True)
    minQ = enumerate_minimal_qks(n, out, inn)
    v1, _, _ = exact_val_fsqk(n, F1_all)
    v12, _, _ = exact_val_fsqk(n, F12_all)
    vf, _, _ = exact_val_fsqk(n, minQ)
    print(f"  [PASS] 3-col n=10 F1_allcol fail: disj(F1_all)={count_disjoint_pairs(F1_all)}, val(F1_all)={v1}, "
          f"disj(F12_all)={count_disjoint_pairs(F12_all)}, val(F12_all)={v12}, val(full)={vf}")
    assert count_disjoint_pairs(F1_all) == 0 and v1 == Fraction(2, 3) and v12 == Fraction(1, 2)

    # 3f. 3-colorable n=10 F12_fixed fail (repaired by F12_allcol!)
    n, out, inn = make_digraph(10, [(1,0),(1,5),(1,6),(2,0),(2,3),(2,4),(3,1),(3,7),(3,8),(4,0),
                                    (4,3),(5,3),(5,7),(5,9),(6,5),(6,8),(7,2),(7,6),(8,7),(9,8)])
    full = (1 << n) - 1
    C = [sum(1 << i for i in range(n) if i % 3 == c) for c in range(3)]
    F12_fix = []
    for Ci in C:
        F12_fix.extend(enumerate_kernels_on(n, out, inn, full ^ Ci))
        sub = full & ~closed_out(n, out, Ci)
        for K in enumerate_kernels_on(n, out, inn, sub):
            Q = K | (Ci & ~closed_out(n, out, K))
            if is_qk(n, out, Q): F12_fix.append(Q)
    F12_fix = filter_minimal(F12_fix)
    F12_all = get_allcol(n, out, inn, True)
    minQ = enumerate_minimal_qks(n, out, inn)
    vfix, _, _ = exact_val_fsqk(n, F12_fix)
    vall, _, _ = exact_val_fsqk(n, F12_all)
    vf, _, _ = exact_val_fsqk(n, minQ)
    print(f"  [PASS] 3-col n=10 F12_fixed fail: disj(fix)={count_disjoint_pairs(F12_fix)}, val(fix)={vfix} -> "
          f"disj(F12_all)={count_disjoint_pairs(F12_all)}, val(F12_all)={vall}, val(full)={vf}")
    assert count_disjoint_pairs(F12_fix) == 0 and vfix == Fraction(2, 3) and vall == Fraction(1, 2) and vf == Fraction(1, 3)

    # 3g. 3-colorable n=12 F_peel fail
    n, out, inn = make_digraph(12, [(0,1),(0,11),(1,2),(1,3),(1,6),(2,3),(2,4),(2,7),(3,11),(4,0),
                                    (5,3),(5,4),(5,6),(6,4),(6,11),(7,9),(8,0),(8,4),(8,7),(8,10),
                                    (9,2),(9,4),(9,8),(9,11),(10,2),(10,3),(10,5),(10,6),(10,9),
                                    (11,1),(11,4),(11,7),(11,10)])
    full = (1 << n) - 1
    minQ = enumerate_minimal_qks(n, out, inn)
    peel_cnt = sum(len(enumerate_kernels_on(n, out, inn, full ^ q)) for q in minQ)
    vf, _, _ = exact_val_fsqk(n, minQ)
    print(f"  [PASS] 3-col n=12 F_peel fail: peel_pairs={peel_cnt}, disj(full)={count_disjoint_pairs(minQ)}, val(full)={vf}")
    assert peel_cnt == 0 and count_disjoint_pairs(minQ) == 7 and vf <= Fraction(1, 2)

    print("\nALL EXACT FRACTION VERIFICATIONS PASSED!")

if __name__ == "__main__":
    main()
