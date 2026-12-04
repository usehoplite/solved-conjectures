#!/usr/bin/env python3
"""
Exact integer / Fraction verification suite for Lane 121:
  Suite 1: Sharp refutation of Heavy-Vertex Invariant HA (unreduced H9_HA at n=9,
           and B-covered-irreducible H19_HA_irred at n=19), plus exact Plain WLQK >= 1/2.
  Suite 2: Sharp refutation of Single-Step B(I*)-King Completion (H9_BIstar at n=9).
  Suite 3: Constructive exact-Fraction verification of Theorem 2 (One-Sided Hereditary
           Dominating-M Co-Bipartite Closure, arbitrary digons & sinks, including C3s
           in both K1 and K2, W7_sharp, and H9_HA).
  Suite 4: Exact-Fraction verification of Theorem 3 (Weighted Chvatal-Lovasz
           Heavy-Self-Weight Deletion on random arbitrary-alpha digraphs with digons).
"""

from fractions import Fraction
from itertools import combinations
import random


def exact_minmax_lp(A, n):
    """
    Exact Fraction simplex solver for:
      v* = min_{w in Delta(n)} max_{r in 0..R-1} (A w)_r
         = max_{p in Delta(R)} min_{c in 0..n-1} (p^T A)_c
    Assumes A[r][c] >= 0 and every column has at least one positive entry.
    Returns (v*, w*, p*) all in exact Fraction, verified by primal-dual equality!
    """
    R = len(A)
    assert R > 0
    for c in range(n):
        assert any(A[r][c] > 0 for r in range(R)), f"Column {c} is all zero"

    # Maximize sum_c y_c s.t. sum_c A[r][c] y_c <= 1, y >= 0
    m, cols = R, n
    T = [[Fraction(A[i][j]) for j in range(cols)] + [Fraction(1)] for i in range(m)]
    T.append([Fraction(-1)] * cols + [Fraction(0)])
    B = [cols + i for i in range(m)]
    N = list(range(cols))

    def pivot(r, c):
        inv = Fraction(1) / T[r][c]
        for i in range(m + 1):
            if i == r:
                continue
            factor = T[i][c] * inv
            if factor == 0:
                continue
            for j in range(cols + 1):
                if j != c:
                    T[i][j] -= factor * T[r][j]
            T[i][c] = -factor
        for j in range(cols + 1):
            if j != c:
                T[r][j] *= inv
        T[r][c] = inv
        B[r], N[c] = N[c], B[r]

    # Bland's rule for guaranteed finite termination in exact arithmetic
    for _ in range(10000):
        c = -1
        best_var = 10**9
        for j in range(cols):
            if T[m][j] < 0 and N[j] < best_var:
                best_var = N[j]
                c = j
        if c == -1:
            break
        r = -1
        min_ratio = None
        for i in range(m):
            if T[i][c] > 0:
                ratio = T[i][cols] / T[i][c]
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and B[i] < B[r]):
                    min_ratio = ratio
                    r = i
        assert r != -1, "Unbounded LP"
        pivot(r, c)

    y = [Fraction(0)] * n
    for i in range(m):
        if B[i] < n:
            y[B[i]] = T[i][cols]
    sumy = sum(y)
    assert sumy > 0
    w = [yi / sumy for yi in y]

    p_raw = [Fraction(0)] * R
    for j in range(cols):
        if N[j] >= cols:
            p_raw[N[j] - cols] = T[m][j]
    sump = sum(p_raw)
    assert sump == sumy, f"Strong duality mismatch: sump={sump}, sumy={sumy}"
    p = [pi / sump for pi in p_raw]

    # Verify exact primal-dual optimality
    val = Fraction(1) / sumy
    assert sum(w) == 1 and all(x >= 0 for x in w)
    assert sum(p) == 1 and all(x >= 0 for x in p)
    max_primal = max(sum(A[r][c] * w[c] for c in range(n)) for r in range(R))
    min_dual = min(sum(p[r] * A[r][c] for r in range(R)) for c in range(n))
    assert max_primal == val and min_dual == val, f"{max_primal} != {val} != {min_dual}"
    return val, w, p


def analyze_digraph(n, out_sets):
    in_sets = [set(u for u in range(n) if v in out_sets[u]) for v in range(n)]
    M = [set(range(n)) - out_sets[u] - in_sets[u] - {u} for u in range(n)]
    Npp = []
    B = []
    for u in range(n):
        s = {u} | out_sets[u]
        for x in out_sets[u]:
            s |= out_sets[x]
        Npp.append(s)
        B.append(set(range(n)) - s)
    qks = []
    for u in range(n):
        if not B[u]:
            qks.append((u,))
    for u in range(n):
        for v in sorted(M[u]):
            if u < v and not (B[u] & B[v]):
                qks.append((u, v))
    return in_sets, M, Npp, B, qks


def is_alpha_le_2(n, M):
    for u in range(n):
        for v in M[u]:
            if u < v and (M[u] & M[v]):
                return False
    return True


def is_strongly_connected(n, out_sets):
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in out_sets[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) < n:
            return False
    return True


def is_cobipartite(n, M):
    color = {}
    for s in range(n):
        if s not in color:
            color[s] = 0
            q = [s]
            while q:
                u = q.pop()
                for v in M[u]:
                    if v not in color:
                        color[v] = 1 - color[u]
                        q.append(v)
                    elif color[v] == color[u]:
                        return False, None, None
    K0 = [u for u in range(n) if color[u] == 0]
    K1 = [u for u in range(n) if color[u] == 1]
    return True, K0, K1


def b_covered_vertices(n, in_sets, M, B):
    res = []
    for u in range(n):
        for b in B[u]:
            if not (in_sets[b] & M[u]):
                res.append((u, b))
                break
    return res


def verify_suite_1():
    print("=== Suite 1: Sharp Refutation of Heavy-Vertex Invariant HA (H9_HA & H19_HA_irred) ===")

    # --- 1A: H9_HA (n=9, unreduced) ---
    adj9 = [
        [1, 4, 5, 6],
        [5],
        [0, 1, 3, 5],
        [0, 1, 5],
        [2, 6, 8],
        [4, 6, 7, 8],
        [7, 8],
        [0, 2, 3, 4],
        [0, 2, 3, 7],
    ]
    n9 = len(adj9)
    out9 = [set(a) for a in adj9]
    in9, M9, Npp9, B9, qks9 = analyze_digraph(n9, out9)
    assert all(u not in out9[v] for u in range(n9) for v in out9[u]), "H9_HA must be oriented"
    assert is_alpha_le_2(n9, M9)
    assert is_strongly_connected(n9, out9)
    cb9, K0_9, K1_9 = is_cobipartite(n9, M9)
    assert cb9

    w9_num = [18, 0, 8, 0, 16, 25, 22, 20, 16]
    w9 = [Fraction(x, 125) for x in w9_num]
    assert sum(w9) == 1

    heavy9 = []
    for u in range(n9):
        fu = sum(w9[v] for v in ({u} | out9[u])) + Fraction(1, 2) * sum(w9[v] for v in M9[u])
        my_qks = [q for q in qks9 if u in q]
        phi = max((sum(w9[v] for v in set().union(*({x} | out9[x] for x in q))) for q in my_qks), default=Fraction(0))
        if fu >= Fraction(1, 2):
            heavy9.append((u, fu, phi))
        else:
            assert fu == Fraction(62, 125), f"Unexpected f({u})={fu}"
    assert [x[0] for x in heavy9] == [0, 5]
    assert heavy9[0][1] == Fraction(81, 125) and heavy9[0][2] == 0
    assert heavy9[1][1] == Fraction(99, 125) and heavy9[1][2] == 0

    # Exact lambda(H9_HA, {0, 5}) and exact Plain WLQK(H9_HA)
    A_ha9 = []
    for u in range(n9):
        if u not in (0, 5):
            A_ha9.append([Fraction(1) if v in ({u} | out9[u]) else (Fraction(1, 2) if v in M9[u] else Fraction(0)) for v in range(n9)])
    lam9, _, _ = exact_minmax_lp(A_ha9, n9)
    assert lam9 == Fraction(62, 125)

    A_wlqk9 = []
    for q in qks9:
        cov = set().union(*({x} | out9[x] for x in q))
        A_wlqk9.append([Fraction(1) if v in cov else Fraction(0) for v in range(n9)])
    wlqk9, _, _ = exact_minmax_lp(A_wlqk9, n9)
    assert wlqk9 >= Fraction(1, 2)
    print(f"  [PASS] H9_HA (n=9, oriented, SC, co-bip): exact lambda(D,{{0,5}})={lam9} < 1/2, "
          f"max_{{f>=1/2}} Phi=0, full Plain WLQK={wlqk9} >= 1/2")

    # --- 1B: H19_HA_irred (n=19, B-covered-irreducible!) ---
    verts = ['0', '2', '4', '5', '6', '7', '8',
             '3a', '3b', '3c', 'a0', 'a1', 'a2',
             '1a', '1b', '1c', 'b0', 'b1', 'b2']
    idx = {v: i for i, v in enumerate(verts)}
    n19 = len(verts)
    base_adj = {
        '0': ['1', '4', '5', '6'],
        '1': ['5'],
        '2': ['0', '1', '3', '5'],
        '3': ['0', '1', '5'],
        '4': ['2', '6', '8'],
        '5': ['4', '6', '7', '8'],
        '6': ['7', '8'],
        '7': ['0', '2', '3', '4'],
        '8': ['0', '2', '3', '7'],
    }
    base_w = {'0': 18, '1': 0, '2': 8, '3': 0, '4': 16, '5': 25, '6': 22, '7': 20, '8': 16}
    def base_name(v):
        if v.startswith('3'): return '3'
        if v.startswith('1'): return '1'
        return v

    out19 = [set() for _ in range(n19)]
    def add19(u, v):
        out19[idx[u]].add(idx[v])

    orig = ['0', '2', '4', '5', '6', '7', '8', '3a', '3b', '3c', '1a', '1b', '1c']
    for u in orig:
        for v in orig:
            if u == v: continue
            bu, bv = base_name(u), base_name(v)
            if bu != bv and bv in base_adj[bu]:
                add19(u, v)
    A_v = ['a0', 'a1', 'a2']
    T3 = ['3a', '3b', '3c']
    B_v = ['b0', 'b1', 'b2']
    T1 = ['1a', '1b', '1c']
    for cyc in [T3, T1, A_v, B_v]:
        for i in range(3):
            add19(cyc[i], cyc[(i + 1) % 3])
    for i in range(3):
        add19(A_v[i], T3[(i + 1) % 3])
        add19(T3[i], A_v[i]); add19(T3[i], A_v[(i + 1) % 3])
        add19(B_v[i], T1[(i + 1) % 3])
        add19(T1[i], B_v[i]); add19(T1[i], B_v[(i + 1) % 3])
    for a in A_v:
        for x in ['4', '6'] + B_v: add19(a, x)
        for x in ['5', '7', '8'] + T1: add19(x, a)
    for b in B_v:
        for x in ['4', '6']: add19(b, x)
        for x in ['0', '7', '8'] + T3: add19(x, b)

    in19, M19, Npp19, B19, qks19 = analyze_digraph(n19, out19)
    assert all(u not in out19[v] for u in range(n19) for v in out19[u]), "H19 must be oriented"
    assert is_alpha_le_2(n19, M19)
    assert is_strongly_connected(n19, out19)
    cb19, K0_19, K1_19 = is_cobipartite(n19, M19)
    assert cb19
    bcov19 = b_covered_vertices(n19, in19, M19, B19)
    assert len(bcov19) == 0, f"H19 must be B-covered-irreducible, got {bcov19}"

    w19 = [Fraction(base_w.get(base_name(v), 0), 125) for v in verts]
    assert sum(w19) == 1
    heavy19 = []
    max_other_f = Fraction(0)
    for u in range(n19):
        fu = sum(w19[v] for v in ({u} | out19[u])) + Fraction(1, 2) * sum(w19[v] for v in M19[u])
        my_qks = [q for q in qks19 if u in q]
        phi = max((sum(w19[v] for v in set().union(*({x} | out19[x] for x in q))) for q in my_qks), default=Fraction(0))
        if fu >= Fraction(1, 2):
            heavy19.append((verts[u], fu, phi))
        else:
            max_other_f = max(max_other_f, fu)
    assert [x[0] for x in heavy19] == ['0', '5']
    assert heavy19[0][1] == Fraction(81, 125) and heavy19[0][2] == 0
    assert heavy19[1][1] == Fraction(99, 125) and heavy19[1][2] == 0
    assert max_other_f == Fraction(62, 125) < Fraction(1, 2)

    # Check a QK covering >= 1/2 of w19 (e.g. (2, 6))
    q26 = (idx['2'], idx['6'])
    assert q26 in qks19
    cov26 = sum(w19[v] for v in ({q26[0]} | out19[q26[0]] | {q26[1]} | out19[q26[1]]))
    assert cov26 == Fraction(109, 125) >= Fraction(1, 2)
    print(f"  [PASS] H19_HA_irred (n=19, oriented, SC, co-bip, 0 B-covered): "
          f"max_{{u not in {{0,5}}}} f(u)={max_other_f} < 1/2, Phi(0)=Phi(5)=0, QK (2,6) covers {cov26}")


def verify_suite_2():
    print("=== Suite 2: Sharp Refutation of Single-Step B(I*)-King Completion (H9_BIstar) ===")
    adj = [
        [1, 2, 4, 7, 8],
        [2, 3],
        [5, 7, 8],
        [0, 2, 5],
        [1],
        [8],
        [4, 5],
        [1, 3, 4, 6, 8],
        [1, 3, 6],
    ]
    n = len(adj)
    out = [set(a) for a in adj]
    in_, M, Npp, B, qks = analyze_digraph(n, out)
    assert all(u not in out[v] for u in range(n) for v in out[u])
    assert is_alpha_le_2(n, M)
    assert is_strongly_connected(n, out)

    # Find the IS I* with N+[I*] = {1, 2, 3, 5, 8} (mask 302) and B(I*) = {4}
    cov_target = {1, 2, 3, 5, 8}
    w = [Fraction(1, 5) if v in cov_target else Fraction(0) for v in range(n)]
    # Verify I* = (1, 5) is an IS with N+[I*] = cov_target and maximizes (w(N+[I]), |N+[I]|)
    assert 5 in M[1]
    cov15 = {1} | out[1] | {5} | out[5]
    assert cov15 == cov_target
    assert (B[1] & B[5]) == {4}

    # Check no other IS strictly beats (w(N+[I]), |N+[I]|) = (1, 5)
    all_is = [(u,) for u in range(n)] + [(u, v) for u in range(n) for v in M[u] if u < v]
    for I in all_is:
        c = set().union(*({x} | out[x] for x in I))
        wc = sum(w[x] for x in c)
        assert (wc, len(c)) <= (Fraction(1), 5), f"IS {I} beats I* with {(wc, len(c))}"

    # Verify vertex 4 (unique element of B(I*)) lies in NO QK!
    assert all(4 not in q for q in qks)
    # Meanwhile global king 0 covers 3/5 >= 1/2
    assert (0,) in qks
    assert sum(w[x] for x in ({0} | out[0])) == Fraction(3, 5)
    print("  [PASS] H9_BIstar (n=9, oriented, SC, alpha<=2): I*={1,5} maximizes (w(N+[I]),|N+[I]|)=(1,5), "
          "B(I*)={4} <= S_0(D) => max_{k in B(I*)} Phi(k)=0, while king {0} covers 3/5")


def dom_vertex(out_sets, S):
    for u in S:
        if S <= ({u} | out_sets[u]):
            return u
    return None


def is_hered_dom(out_sets, S):
    rem = set(S)
    while rem:
        v = dom_vertex(out_sets, rem)
        if v is None:
            return False
        rem.remove(v)
    return True


def verify_theorem_2_instance(n, out_sets, K1, K2, label=""):
    # Exhaustive B-covered deletion
    verts = list(range(n))
    is_k2 = {u: (u in K2) for u in verts}
    cur_out = {u: set(out_sets[u]) for u in verts}

    while True:
        V = set(cur_out.keys())
        cur_in = {v: {u for u in V if v in cur_out[u]} for v in V}
        cur_M = {u: V - cur_out[u] - cur_in[u] - {u} for u in V}
        del_v = None
        for u in sorted(V):
            npp = {u} | cur_out[u]
            for x in cur_out[u]:
                npp |= cur_out[x]
            Bu = V - npp
            for b in Bu:
                if not (cur_in[b] & cur_M[u]):
                    del_v = u
                    break
            if del_v is not None:
                break
        if del_v is None:
            break
        del cur_out[del_v]
        for u in cur_out:
            cur_out[u].discard(del_v)

    # Reindex 0..m-1
    rem = sorted(cur_out.keys())
    m = len(rem)
    if m <= 1:
        return Fraction(1)
    mp = {v: i for i, v in enumerate(rem)}
    out = [{mp[x] for x in cur_out[v]} for v in rem]
    k2_set = {mp[v] for v in rem if is_k2[v]}
    k1_set = set(range(m)) - k2_set
    in_, M, Npp, B, qks = analyze_digraph(m, out)
    qks_set = set(qks)

    # Build U = K1 u K_glob and canonical Q_u
    U = []
    Q_cov = []
    for u in range(m):
        if u in k1_set:
            U.append(u)
            if not M[u]:
                assert not B[u]
                assert (u,) in qks_set
                Q_cov.append({u} | out[u])
            else:
                z = dom_vertex(out, M[u])
                assert z is not None
                q = (min(u, z), max(u, z))
                assert q in qks_set
                Q_cov.append({u} | out[u] | {z} | out[z])
        elif not B[u]:
            U.append(u)
            assert (u,) in qks_set
            Q_cov.append({u} | out[u])

    ku = len(U)
    # Verify C[i,j] + C[j,i] >= 1 on U x U
    for i in range(ku):
        for j in range(ku):
            assert (U[j] in Q_cov[i]) or (U[i] in Q_cov[j])

    # Verify blocker domination for every z in K2 \ K_glob
    for z in k2_set:
        if z in U:
            continue
        assert any(all((b in Q_cov[i]) <= (z in Q_cov[i]) for i in range(ku)) for b in U)

    # Solve exact Fraction minimax on U x U
    C = [[Fraction(1) if U[j] in Q_cov[i] else Fraction(0) for j in range(ku)] for i in range(ku)]
    val, _, p = exact_minmax_lp(C, ku)
    assert val >= Fraction(1, 2)
    # Verify exact coverage >= 1/2 on ALL vertices of reduced D!
    min_v_cov = min(sum(p[i] for i in range(ku) if v in Q_cov[i]) for v in range(m))
    assert min_v_cov >= Fraction(1, 2)
    return min_v_cov


def verify_suite_3():
    print("=== Suite 3: Exact-Fraction Verification of Theorem 2 (One-Sided Hereditary Dominating-M Co-Bipartite) ===")
    # 3A: W7_sharp (almost-semicomplete, |K2|=1)
    w7_out = [set(), {2, 5}, {3, 6}, {1, 4}, {0, 1, 2, 5}, {0, 2, 3, 6}, {0, 3, 1, 4}]
    c_w7 = verify_theorem_2_instance(7, w7_out, {1, 2, 3, 4, 5, 6}, {0}, "W7_sharp")
    print(f"  [PASS] W7_sharp (|K2|=1): exact Theorem 2 distribution covers >= {c_w7} >= 1/2")

    # 3B: H9_HA (K1={4,6,7,8}, K2={0,1,2,3,5}, every u in K1 has acyclic M(u))
    adj9 = [[1,4,5,6],[5],[0,1,3,5],[0,1,5],[2,6,8],[4,6,7,8],[7,8],[0,2,3,4],[0,2,3,7]]
    c_h9 = verify_theorem_2_instance(9, [set(a) for a in adj9], {4, 6, 7, 8}, {0, 1, 2, 3, 5}, "H9_HA")
    print(f"  [PASS] H9_HA (one-sided acyclic M(u)): exact Theorem 2 distribution covers >= {c_h9} >= 1/2")

    # 3C: 120 random instances with digons, sinks, and C3s in BOTH K1 and K2
    rng = random.Random(20261204121)
    both_c3 = 0
    min_cov = Fraction(1)
    for trial in range(120):
        n = rng.randint(6, 11)
        k2 = rng.randint(3, n - 3)
        k1 = n - k2
        K1 = set(range(k1))
        K2 = set(range(k1, n))
        out = [set() for _ in range(n)]
        p_dig = 0.25 if trial % 2 == 0 else 0.0
        for i in range(k1):
            for j in range(i + 1, k1):
                if rng.random() < p_dig:
                    out[i].add(j); out[j].add(i)
                elif rng.random() < 0.5:
                    out[i].add(j)
                else:
                    out[j].add(i)
        for i in range(k1, n):
            for j in range(i + 1, n):
                if rng.random() < p_dig:
                    out[i].add(j); out[j].add(i)
                elif rng.random() < 0.5:
                    out[i].add(j)
                else:
                    out[j].add(i)
        for i in range(k1):
            Mi = set()
            for j in range(k1, n):
                if rng.random() < 0.4 and is_hered_dom(out, Mi | {j}):
                    Mi.add(j)
                else:
                    if rng.random() < p_dig:
                        out[i].add(j); out[j].add(i)
                    elif rng.random() < 0.5:
                        out[i].add(j)
                    else:
                        out[j].add(i)
        if (not is_hered_dom(out, K1)) and (not is_hered_dom(out, K2)):
            both_c3 += 1
        c = verify_theorem_2_instance(n, out, K1, K2)
        min_cov = min(min_cov, c)
    print(f"  [PASS] 120 random digon/sink Theorem 2 instances (both K1,K2 non-hered-dom: {both_c3}): "
          f"0 failures, exact min_cov={min_cov} >= 1/2")


def verify_suite_4():
    print("=== Suite 4: Exact-Fraction Verification of Theorem 3 (Weighted Chvatal-Lovasz Heavy-Self-Weight Deletion) ===")
    rng = random.Random(121999)
    checked = 0
    for trial in range(150):
        n = rng.randint(5, 9)
        out = [set() for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    out[i].add(j)
        # Pick pivot v=0, construct exact rational weight with w(0) >= w(N+(0))
        w_int = [rng.randint(0, 5) for _ in range(n)]
        w_out0 = sum(w_int[x] for x in out[0])
        w_int[0] = max(w_int[0], w_out0 + rng.randint(0, 3))
        if sum(w_int) == 0:
            w_int[0] = 1
        S_tot = sum(w_int)
        w = [Fraction(x, S_tot) for x in w_int]
        assert w[0] >= sum(w[x] for x in out[0])

        H = set(range(n)) - ({0} | out[0])
        if not H:
            assert sum(w[x] for x in ({0} | out[0])) == 1
            continue
        wH = sum(w[x] for x in H)
        # Enumerate all QKs of D[H]
        H_list = sorted(H)
        h_qks = []
        for r in range(1, len(H_list) + 1):
            for comb in combinations(H_list, r):
                cs = set(comb)
                # IS?
                if any(y in out[x] for x in cs for y in cs):
                    continue
                # N++_H[cs] == H?
                np_h = set(cs)
                for x in cs:
                    np_h |= (out[x] & H)
                npp_h = set(np_h)
                for x in np_h:
                    npp_h |= (out[x] & H)
                if npp_h == H:
                    h_qks.append(cs)
        for qp in h_qks:
            np_h = set(qp) | set().union(*(out[x] & H for x in qp))
            if sum(w[x] for x in np_h) >= Fraction(1, 2) * wH:
                # Chvatal-Lovasz lift
                in0 = {u for u in range(n) if 0 in out[u]}
                Q = qp if (qp & in0) else (qp | {0})
                # Verify Q is QK of D and w(N+_D[Q]) >= 1/2
                assert not any(y in out[x] for x in Q for y in Q)
                np_D = set(Q) | set().union(*(out[x] for x in Q))
                npp_D = set(np_D) | set().union(*(out[x] for x in np_D))
                assert npp_D == set(range(n))
                assert sum(w[x] for x in np_D) >= Fraction(1, 2)
                checked += 1
    print(f"  [PASS] Verified {checked} exact-Fraction Chvatal-Lovasz lifts across 150 random arbitrary-alpha digon digraphs")


if __name__ == "__main__":
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    verify_suite_4()
    print("\nALL 4 EXACT-FRACTION VERIFICATION SUITES PASSED!")
