#!/usr/bin/env python3
"""Exact verification of H'_6 (cograph max-coverage obstruction) and D_27 / D_30 (2-KP + 1-step unblocked Hd3_allmin/Hd3_anymin refutation)."""

def build_H6_prime():
    # Vertices: 0=q, 1=x, 2=y0, 3=y1, 4=y2, 5=a
    # Cograph K_2 bowtie (C_3 u K_1)
    n = 6
    arcs = [
        (0, 1),                      # q -> x
        (0, 2), (0, 3), (0, 4),      # q -> y0, y1, y2
        (2, 3), (3, 4), (4, 2),      # directed C_3 on y0, y1, y2
        (2, 1), (3, 1), (4, 1),      # y_i -> x
        (5, 0),                      # a -> q
        (1, 5),                      # x -> a
    ]
    return n, arcs

def check_cograph_and_2kp_and_lik(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v
        out[u].add(v); inn[v].add(u)
        adj[u].add(v); adj[v].add(u)
    # Oriented?
    oriented = all(len(out[u] & inn[u]) == 0 for u in range(n))
    # Source-free?
    sf = all(len(inn[u]) >= 1 for u in range(n))
    # 1-step local-in-king-covered?
    lik1 = True
    for v in range(n):
        ok = False
        for u in inn[v]:
            if inn[v].issubset(out[u] | {u}):
                ok = True; break
        if not ok:
            lik1 = False; break
    return oriented, sf, lik1, out, inn, adj

def build_sink_bag_extension(n_h, arcs_h, weights):
    # Replace each vertex u with u plus weights[u] sink leaves u -> leaf
    n = n_h + sum(weights)
    arcs = list(arcs_h)
    bags = [[] for _ in range(n_h)]
    cur = n_h
    for u in range(n_h):
        for _ in range(weights[u]):
            arcs.append((u, cur))
            bags[u].append(cur)
            cur += 1
    return n, arcs, bags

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
    res = 0
    for u in range(L):
        if dfs(u, [False] * R):
            res += 1
    return res

def analyze_extension(name, weights):
    n_h, arcs_h = build_H6_prime()
    n, arcs, bags = build_sink_bag_extension(n_h, arcs_h, weights)
    oriented, sf, lik1, out, inn, adj = check_cograph_and_2kp_and_lik(n, arcs)
    assert oriented and sf and lik1, f"{name}: failed basic props: ori={oriented}, sf={sf}, lik1={lik1}"

    # Verify 2-acyclic (hence 2-KP): A1 = {0, 1, 2, 3} U all leaves of {4, 5}, A2 = {4, 5} U all leaves of {0, 1, 2, 3}
    A1 = {0, 1, 2, 3} | set(bags[4]) | set(bags[5])
    A2 = {4, 5} | set(bags[0]) | set(bags[1]) | set(bags[2]) | set(bags[3])
    assert A1 | A2 == set(range(n)) and not (A1 & A2)
    def is_dag(S):
        indeg = {u: 0 for u in S}
        for u in S:
            for v in out[u]:
                if v in S: indeg[v] += 1
        q = [u for u in S if indeg[u] == 0]
        cnt = 0
        while q:
            u = q.pop(); cnt += 1
            for v in out[u]:
                if v in S:
                    indeg[v] -= 1
                    if indeg[v] == 0: q.append(v)
        return cnt == len(S)
    assert is_dag(A1) and is_dag(A2), f"{name}: not 2-acyclic!"

    # Enumerate ALL QKs of H'_6; in sink-bag extension, every QK Q has Q_H = Q cap V(H) a QK of H,
    # and for each u in V(H), Q cap bags[u] is bags[u] if u not in N^+[Q_H], else empty!
    # Let's ALSO verify directly on D (since n <= 30, QK of D is determined by Q_H subset V(H)):
    # wait: could a leaf w in bags[u] be in Q while u IS in N^+(Q_H)? No, w is 2-dominated by Q_H,
    # and if w is in Q, u cannot be in Q, and u's in-neighbor can still be in Q — wait: a leaf w CAN be added to Q
    # whenever u not in Q, giving a LARGER (non-minimum) QK! For minimum QKs, never add redundant leaves.
    # Let's enumerate ALL minimal-leaf QKs (one per Q_H in Q(H'_6)):
    out_h = [set() for _ in range(n_h)]
    adj_h = [set() for _ in range(n_h)]
    for u, v in arcs_h:
        out_h[u].add(v); adj_h[u].add(v); adj_h[v].add(u)
    qks_h = []
    for mask in range(1, 1 << n_h):
        Q = [i for i in range(n_h) if (mask >> i) & 1]
        if any(v in adj_h[u] for u in Q for v in Q): continue
        cov1 = set(Q)
        for u in Q: cov1 |= out_h[u]
        cov2 = set(cov1)
        for u in cov1: cov2 |= out_h[u]
        if len(cov2) == n_h:
            qks_h.append((Q, cov1))

    # Precompute dist <= 3 in U(D)
    d3 = [set() for _ in range(n)]
    for i in range(n):
        cur = {i}
        for _ in range(3):
            nxt = set(cur)
            for u in cur: nxt |= adj[u]
            cur = nxt
        d3[i] = cur

    # Evaluate every Q_H
    results = []
    for Q_h, cov1 in qks_h:
        Q_d = set(Q_h)
        for u in range(n_h):
            if u not in cov1:
                Q_d |= set(bags[u])
        # Verify Q_d is a valid QK of D
        assert all(v not in adj[u] for u in Q_d for v in Q_d)
        c1 = set(Q_d)
        for u in Q_d: c1 |= out[u]
        c2 = set(c1)
        for u in c1: c2 |= out[u]
        assert len(c2) == n
        # Hd3 matching
        qv = sorted(Q_d)
        rv = sorted(set(range(n)) - Q_d)
        adjL = [[j for j, v in enumerate(rv) if v in d3[u]] for u in qv]
        mm = max_bip_matching(len(qv), len(rv), adjL)
        results.append((len(qv), mm, Q_h))

    min_sz = min(r[0] for r in results)
    min_qks = [r for r in results if r[0] == min_sz]
    any_pass = any(r[1] == r[0] for r in results)
    all_min_pass = all(r[1] == r[0] for r in min_qks)
    any_min_pass = any(r[1] == r[0] for r in min_qks)
    print(f"[{name}] n={n}, 2-acyclic(2-KP)=True, 1-step-LIK(unblocked)=True, min_qk={min_sz}, #min_qks={len(min_qks)}")
    for sz, mm, qh in sorted(results):
        tag = "MIN" if sz == min_sz else "   "
        print(f"  {tag} Q_H={qh} |Q|={sz} Hd3_match={mm} ({'PASS' if mm == sz else 'FAIL'})")
    print(f"  => Hd3_allmin={all_min_pass}, Hd3_anymin={any_min_pass}, Hd3_any={any_pass}")

if __name__ == "__main__":
    analyze_extension("D_27 (Hd3_allmin refutation)", [0, 0, 5, 5, 5, 6])
    analyze_extension("D_30 (Hd3_anymin refutation)", [0, 0, 6, 6, 6, 6])
