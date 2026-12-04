#!/usr/bin/env python3
"""Exact integer verifier for scratch/sqk-lane-whis-cograph-hd3/."""

import random
from collections import deque

# ---------------------------------------------------------------------------
# Exact Dinic Max-Flow (pure integer) & Exact Subset Enumeration
# ---------------------------------------------------------------------------

def max_flow_dinic(n_nodes, edges, s, t):
    g = [[] for _ in range(n_nodes)]
    for u, v, cap in edges:
        g[u].append([v, len(g[v]), cap])
        g[v].append([u, len(g[u]) - 1, 0])
    flow = 0
    while True:
        level = [-1] * n_nodes
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, rev, cap in g[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        ptr = [0] * n_nodes
        def dfs(u, pushed):
            if pushed == 0 or u == t:
                return pushed
            while ptr[u] < len(g[u]):
                e = g[u][ptr[u]]
                if e[2] > 0 and level[e[0]] == level[u] + 1:
                    tr = dfs(e[0], min(pushed, e[2]))
                    if tr > 0:
                        e[2] -= tr
                        g[e[0]][e[1]][2] += tr
                        return tr
                ptr[u] += 1
            return 0
        while True:
            p = dfs(s, 10**18)
            if p == 0:
                break
            flow += p
    # Residual reachability from s
    vis = [False] * n_nodes
    vis[s] = True
    q = deque([s])
    while q:
        u = q.popleft()
        for v, rev, cap in g[u]:
            if cap > 0 and not vis[v]:
                vis[v] = True
                q.append(v)
    return flow, vis

def check_weighted_hall_exact_subsets(n, adjU, m, C):
    """Exhaustive subset enumeration of all A subseteq V \\ C."""
    U = [u for u in range(n) if u not in C]
    k = len(U)
    assert k <= 14, "Use flow for large U"
    for mask in range(1, 1 << k):
        A = [U[i] for i in range(k) if (mask >> i) & 1]
        mA = sum(m[u] for u in A)
        nbrs = set()
        for u in A:
            nbrs |= (adjU[u] & C)
        mN = sum(m[v] for v in nbrs)
        if mA > mN:
            return False, A, nbrs, mA - mN
    return True, None, None, 0

def check_1vertex_peel_exact(n, out, inn, adjU, m):
    for v in range(n):
        Np = out[v] | {v}
        R = inn[v] - Np
        if not R:
            return True, v
        # Exact subset check on R -> Np
        R_list = sorted(R)
        ok = True
        for mask in range(1, 1 << len(R_list)):
            A = [R_list[i] for i in range(len(R_list)) if (mask >> i) & 1]
            mA = sum(m[u] for u in A)
            nbrs = set()
            for u in A:
                nbrs |= (adjU[u] & Np)
            if mA > sum(m[w] for w in nbrs):
                ok = False
                break
        if ok:
            return True, v
    return False, None

def dag_out_kernel(verts, out, inn):
    rem = set(verts)
    K = set()
    while rem:
        sources = [u for u in rem if not (inn[u] & rem)]
        assert sources, "Subgraph is not a DAG!"
        s = sources[0]
        K.add(s)
        rem -= (out[s] | {s})
    return K

# ---------------------------------------------------------------------------
# Suite 1: Theorem 1.1 (2-KP Weighted-Hall-IS) & Prop 1.2 (1-Vertex Peel Refutation)
# ---------------------------------------------------------------------------

def suite1_2kp_whis_and_peel():
    rng = random.Random(20261204)
    # 1A. Constructive 6-line Dulmage-Mendelsohn proof of Weighted-Hall-IS on 100 2-acyclic (2-KP) digraphs (incl. digons & sources)
    for it in range(100):
        n = 6 + (it % 7)  # 6..12
        n1 = n // 2
        A1 = set(range(n1))
        A2 = set(range(n1, n))
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        adjU = [set() for _ in range(n)]
        def add(u, v):
            out[u].add(v); inn[v].add(u); adjU[u].add(v); adjU[v].add(u)
        # DAGs inside A1 and A2 (both OKP)
        for u in range(n1):
            for v in range(u + 1, n1):
                if rng.random() < 0.4: add(u, v)
        for u in range(n1, n):
            for v in range(u + 1, n):
                if rng.random() < 0.4: add(u, v)
        # Arbitrary cross arcs (with 20% digons)
        for u in range(n1):
            for v in range(n1, n):
                r = rng.random()
                if r < 0.25: add(u, v)
                elif r < 0.50: add(v, u)
                elif r < 0.65: add(u, v); add(v, u)
        m = [rng.choice([0, 1, 3, 10, 100, 1000]) for _ in range(n)]

        # Dulmage-Mendelsohn Max-Flow on (A1, A2; E_U(A1, A2))
        S_node, T_node = n, n + 1
        INF = 10**15
        edges = []
        for u in A1:
            if m[u] > 0:
                edges.append((S_node, u, m[u]))
            for v in (adjU[u] & A2):
                edges.append((u, v, INF))
        for v in A2:
            if m[v] > 0:
                edges.append((v, T_node, m[v]))
        _, vis = max_flow_dinic(n + 2, edges, S_node, T_node)
        S_set = {u for u in A1 if vis[u]}
        T_set = {v for v in A2 if vis[v]}
        # Assert ZERO undirected edges between S_set and A2 \ T_set
        for u in S_set:
            assert not (adjU[u] & (A2 - T_set)), "DM invariant violated!"
        C = S_set | (A2 - T_set)
        K1 = dag_out_kernel(S_set, out, inn)
        K2 = dag_out_kernel(A2 - T_set, out, inn)
        K = K1 | K2
        # Verify K is an independent set of H and C subseteq N^+[K]
        for u in K:
            assert not (adjU[u] & K), "K is not independent!"
        cov = set(K)
        for u in K:
            cov |= out[u]
        assert C.issubset(cov), "C not covered by N^+[K]!"
        ok, _, _, _ = check_weighted_hall_exact_subsets(n, adjU, m, cov)
        assert ok, f"2-KP WH-IS failed on trial {it}!"

    # 1B. Prop 1.2: Verify exact 1-vertex peel refutations: K_{4,4} (n=8, m=1) and K_{3,3} (n=6, m=(10,10,10,6,6,6))
    # K_{4,4} 2-regular orientation
    n = 8
    out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]; adjU = [set() for _ in range(n)]
    for i in range(4):
        for j in range(4):
            u, v = i, 4 + j
            if j in (i, (i + 1) % 4):
                out[u].add(v); inn[v].add(u)
            else:
                out[v].add(u); inn[u].add(v)
            adjU[u].add(v); adjU[v].add(u)
    ok_peel, _ = check_1vertex_peel_exact(n, out, inn, adjU, [1] * 8)
    assert not ok_peel, "K_{4,4} should fail 1-vertex peel!"
    # K_{3,3} with m = (10,10,10,6,6,6): A={0,1,2} each has 1 out-arc to B, 2 in-arcs from B
    n = 6
    out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]; adjU = [set() for _ in range(n)]
    for i in range(3):
        for j in range(3):
            u, v = i, 3 + j
            if j == i:
                out[u].add(v); inn[v].add(u)
            else:
                out[v].add(u); inn[u].add(v)
            adjU[u].add(v); adjU[v].add(u)
    ok_peel6, _ = check_1vertex_peel_exact(n, out, inn, adjU, [10, 10, 10, 6, 6, 6])
    assert not ok_peel6, "K_{3,3} should fail 1-vertex peel!"
    # Verify WH-IS still passes on K_{3,3} via S = {0, 1, 2}
    ok_wh6, _, _, _ = check_weighted_hall_exact_subsets(n, adjU, [10, 10, 10, 6, 6, 6], {0, 1, 2, 3, 4, 5})
    assert ok_wh6
    print("[Suite 1 PASS] Thm 1.1 (2-KP Weighted-Hall-IS constructive DM proof, 100 exact subset-enum checks) & Prop 1.2 (1-vertex peel refuted at K_{3,3} n=6 & K_{4,4} n=8).")

# ---------------------------------------------------------------------------
# Suite 2: Prop 1.3 (Cograph H'_6 Max-Coverage Obstruction & Source Reduction)
# ---------------------------------------------------------------------------

def build_H6_prime():
    # 0=q, 1=x, 2=y0, 3=y1, 4=y2, 5=a; U(H'_6) = K_2 bowtie (K_3 u K_1) (a cograph!)
    n = 6
    arcs = [
        (0, 1),
        (0, 2), (0, 3), (0, 4),
        (2, 3), (3, 4), (4, 2),
        (2, 1), (3, 1), (4, 1),
        (5, 0),
        (1, 5),
    ]
    return n, arcs

def is_p4_free(n, adjU):
    # Exact check that U(H) has no induced P_4 (characterization of cographs!)
    for a in range(n):
        for b in adjU[a]:
            for c in adjU[b]:
                if c == a or c in adjU[a]:
                    continue
                for d in adjU[c]:
                    if d != a and d != b and d not in adjU[a] and d not in adjU[b]:
                        return False
    return True

def suite2_cograph_obstruction():
    n, arcs = build_H6_prime()
    out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]; adjU = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v); inn[v].add(u); adjU[u].add(v); adjU[v].add(u)
    assert is_p4_free(n, adjU), "H'_6 must be P_4-free (a cograph)!"
    assert all(len(out[u] & inn[u]) == 0 for u in range(n)), "H'_6 must be oriented!"
    assert all(len(inn[u]) >= 1 for u in range(n)), "H'_6 must be source-free!"

    m = [1, 1, 1000, 1000, 1000, 10]
    qks = []
    for mask in range(1, 1 << n):
        Q = {i for i in range(n) if (mask >> i) & 1}
        if any(v in adjU[u] for u in Q for v in Q):
            continue
        c1 = set(Q)
        for u in Q: c1 |= out[u]
        c2 = set(c1)
        for u in c1: c2 |= out[u]
        if len(c2) == n:
            qks.append((Q, c1, sum(m[u] for u in c1)))
    qks.sort(key=lambda x: -x[2])
    # Unique max-coverage QK is {0} with coverage 3002
    assert qks[0][0] == {0} and qks[0][2] == 3002 and qks[1][2] == 2012
    ok0, A0, N0, def0 = check_weighted_hall_exact_subsets(n, adjU, m, qks[0][1])
    assert not ok0 and A0 == [5] and N0 == {0, 1} and def0 == 8
    # While {2, 5} (coverage 2012) passes Weighted-Hall-WLQK!
    q25 = [x for x in qks if x[0] == {2, 5}][0]
    ok25, _, _, _ = check_weighted_hall_exact_subsets(n, adjU, m, q25[1])
    assert ok25
    print("[Suite 2 PASS] Prop 1.3 (6v oriented sf 2-acyclic cograph H'_6: unique max-cov QK {0} fails WH-WLQK with exact deficit 10-2=8, while {2,5} passes).")

# ---------------------------------------------------------------------------
# Suite 3: Theorem 2.1 (Sharp Refutation of Hd3_allmin & Hd3_anymin on 2-KP & 1-Step Unblocked)
# ---------------------------------------------------------------------------

def max_bip_matching(L, R, adjL):
    matchR = [-1] * R
    def dfs(u, vis):
        for v in adjL[u]:
            if vis[v]: continue
            vis[v] = True
            if matchR[v] == -1 or dfs(matchR[v], vis):
                matchR[v] = u
                return True
        return False
    return sum(1 for u in range(L) if dfs(u, [False] * R))

def verify_sink_bag_witness(name, weights, expect_min_qk, expect_num_min, expect_allmin, expect_anymin):
    n_h, arcs_h = build_H6_prime()
    n = n_h + sum(weights)
    arcs = list(arcs_h)
    bags = [[] for _ in range(n_h)]
    cur = n_h
    for u in range(n_h):
        for _ in range(weights[u]):
            arcs.append((u, cur))
            bags[u].append(cur)
            cur += 1
    out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]; adjU = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v); inn[v].add(u); adjU[u].add(v); adjU[v].add(u)
    # 1. Oriented & Source-free
    assert all(len(out[u] & inn[u]) == 0 for u in range(n))
    assert all(len(inn[u]) >= 1 for u in range(n))
    # 2. 1-step local-in-king-covered (hence unblocked!)
    for v in range(n):
        assert any(inn[v].issubset(out[u] | {u}) for u in inn[v]), f"{name}: vertex {v} lacks 1-step local in-king!"
    # 3. 2-acyclic (hence 2-KP!)
    A1 = {0, 1, 2, 3} | set(bags[4]) | set(bags[5])
    A2 = set(range(n)) - A1
    for S in (A1, A2):
        indeg = {u: len(inn[u] & S) for u in S}
        q = [u for u in S if indeg[u] == 0]
        cnt = 0
        while q:
            u = q.pop(); cnt += 1
            for v in (out[u] & S):
                indeg[v] -= 1
                if indeg[v] == 0: q.append(v)
        assert cnt == len(S), f"{name}: not 2-acyclic!"

    # 4. Exact analysis of ALL QKs of D (since every leaf w in bags[u] has N^-(w)={u} and N^+(w)=empty:
    #    for any QK Q of D, Q_H = Q cap V(H'_6) is a QK of H'_6? Wait: if w in Q cap bags[u], then u not in Q,
    #    and w does NOT 2-dominate any vertex of H'_6, so Q_H = Q cap V(H'_6) MUST STILL 2-dominate V(H'_6),
    #    hence Q_H in Q(H'_6)! Moreover, for every u not in N^+_H[Q_H], bags[u] MUST be a subset of Q (since no path
    #    of length <=2 from Q reaches bags[u]). Adding any extra leaf from bags[u] with u in N^+_H(Q_H) only STRICTLY
    #    increases |Q|. Therefore EVERY minimum-size QK of D is of the form Q_H U union_{u not in N^+_H[Q_H]} bags[u]!)
    out_h = [set() for _ in range(n_h)]; adj_h = [set() for _ in range(n_h)]
    for u, v in arcs_h:
        out_h[u].add(v); adj_h[u].add(v); adj_h[v].add(u)
    d3 = [set() for _ in range(n)]
    for i in range(n):
        cur_s = {i}
        for _ in range(3):
            nxt = set(cur_s)
            for u in cur_s: nxt |= adjU[u]
            cur_s = nxt
        d3[i] = cur_s

    qks_d = []
    for mask in range(1, 1 << n_h):
        Q_h = {i for i in range(n_h) if (mask >> i) & 1}
        if any(v in adj_h[u] for u in Q_h for v in Q_h):
            continue
        c1 = set(Q_h)
        for u in Q_h: c1 |= out_h[u]
        c2 = set(c1)
        for u in c1: c2 |= out_h[u]
        if len(c2) != n_h:
            continue
        Q_d = set(Q_h)
        for u in range(n_h):
            if u not in c1:
                Q_d |= set(bags[u])
        qv = sorted(Q_d); rv = sorted(set(range(n)) - Q_d)
        adjL = [[j for j, v in enumerate(rv) if v in d3[u]] for u in qv]
        mm = max_bip_matching(len(qv), len(rv), adjL)
        qks_d.append((len(qv), mm, sorted(Q_h), Q_d))

    min_sz = min(x[0] for x in qks_d)
    min_qks = [x for x in qks_d if x[0] == min_sz]
    assert min_sz == expect_min_qk and len(min_qks) == expect_num_min
    allmin = all(x[1] == x[0] for x in min_qks)
    anymin = any(x[1] == x[0] for x in min_qks)
    any_ok = any(x[1] == x[0] for x in qks_d)
    assert allmin == expect_allmin and anymin == expect_anymin and any_ok
    # Explicit Hall obstruction check on Q* = {0} U bags[5]:
    q_star = [x for x in min_qks if x[2] == [0]][0][3]
    X = set(bags[5])
    B3_X = set()
    for u in X: B3_X |= d3[u]
    B3_X -= q_star
    assert len(X) == 6 and B3_X == {1, 2, 3, 4, 5} and len(B3_X) == 5 < 6

def suite3_hd3_allmin_refutation():
    verify_sink_bag_witness("D_27", [0, 0, 5, 5, 5, 6], 7, 4, False, True)
    verify_sink_bag_witness("D_30", [0, 0, 6, 6, 6, 6], 7, 1, False, False)
    print("[Suite 3 PASS] Thm 2.1 (D_27 n=27 refutes Hd3_allmin & D_30 n=30 refutes BOTH Hd3_allmin and Hd3_anymin on oriented sf 2-acyclic 2-KP + 1-step unblocked digraphs; exact |L_a|=6 > 5=|B_3(L_a)\\Q*|; Hd3_any=True).")

# ---------------------------------------------------------------------------
# Suite 4: Hall-Violator Swap & No-Uncovered-S Lemma
# ---------------------------------------------------------------------------

def lane56_is(n, out, inn, adjU, m, mask_set):
    rem = set(mask_set)
    S = set()
    while rem:
        best_v = max(rem, key=lambda v: sum(m[u] for u in ((out[v] | {v}) & rem)) - sum(m[u] for u in ((inn[v] - (out[v] | {v})) & rem)))
        S.add(best_v)
        rem -= (adjU[best_v] | {best_v})
    return S

def suite4_hall_swap():
    rng = random.Random(31415)
    max_steps = 0
    for it in range(100):
        n = 5 + (it % 6)  # 5..10
        out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]; adjU = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.45:
                    r = rng.random()
                    if r < 0.4: out[u].add(v); inn[v].add(u)
                    elif r < 0.8: out[v].add(u); inn[u].add(v)
                    else: out[u].add(v); inn[v].add(u); out[v].add(u); inn[u].add(v)
                    adjU[u].add(v); adjU[v].add(u)
        m = [rng.choice([1, 3, 10, 100, 1000]) for _ in range(n)]
        S = lane56_is(n, out, inn, adjU, m, set(range(n)))
        steps = 0
        while True:
            C = set(S)
            for u in S: C |= out[u]
            ok, A, B, _ = check_weighted_hall_exact_subsets(n, adjU, m, C)
            if ok:
                break
            I_A = lane56_is(n, out, inn, adjU, m, set(A))
            # Verify No-Uncovered-S Lemma: every x in S cap N_U(I_A) lies in N^+(I_A)
            N_IA = set()
            for a in I_A: N_IA |= adjU[a]
            dropped = S & N_IA
            cov_IA = set(I_A)
            for a in I_A: cov_IA |= out[a]
            assert dropped.issubset(cov_IA), "No-Uncovered-S Lemma violated!"
            S = (S - B) | I_A
            assert all(v not in adjU[u] for u in S for v in S)
            steps += 1
            assert steps <= 10
        max_steps = max(max_steps, steps)
    print(f"[Suite 4 PASS] Hall-Violator Swap & No-Uncovered-S Lemma verified on 100 weighted digraphs (incl. digons) by exact subset enumeration (max_steps={max_steps}).")

if __name__ == "__main__":
    suite1_2kp_whis_and_peel()
    suite2_cograph_obstruction()
    suite3_hd3_allmin_refutation()
    suite4_hall_swap()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
