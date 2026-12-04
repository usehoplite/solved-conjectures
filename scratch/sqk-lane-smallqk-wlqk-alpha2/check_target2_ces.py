from fractions import Fraction

def npp(n, out, u):
    r = {u} | out[u]
    for x in out[u]:
        r |= out[x]
    return r

def enum_qks(n, out):
    in_n = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            in_n[v].add(u)
    npps = [npp(n, out, u) for u in range(n)]
    adj = [out[u] | in_n[u] | {u} for u in range(n)]
    qks = []
    all_v = set(range(n))
    def dfs(idx, cur, cov, avail):
        if cov == all_v:
            qks.append(frozenset(cur))
        if idx == n:
            return
        if idx in avail:
            dfs(idx + 1, cur | {idx}, cov | npps[idx], avail - adj[idx])
        dfs(idx + 1, cur, cov, avail - {idx})
    dfs(0, set(), set(), all_v)
    return qks

def check_ce(name, n, arcs, w_num, w_den, sim_dist):
    out = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v)
        in_n[v].add(u)
    sf = all(len(in_n[u]) > 0 for u in range(n))
    sinkf = all(len(out[u]) > 0 for u in range(n))
    oriented = all(not (v in out[u] and u in out[v]) for u in range(n) for v in range(n))
    max_indeg = max(len(in_n[u]) for u in range(n))
    def reach(s):
        vis = {s}
        st = [s]
        while st:
            x = st.pop()
            for y in out[x]:
                if y not in vis:
                    vis.add(y); st.append(y)
        return len(vis) == n
    sc = all(reach(u) for u in range(n))
    qks = enum_qks(n, out)
    qk_set = set(qks)
    half = n // 2
    small_qks = [q for q in qks if len(q) <= half]
    w = [Fraction(x, w_den) for x in w_num]
    assert sum(w) == 1
    max_cov = Fraction(0)
    for q in small_qks:
        cov = set(q)
        for u in q:
            cov |= out[u]
        val = sum(w[v] for v in cov)
        if val > max_cov:
            max_cov = val
    # Verify Sim(D) witness
    assert sum(p for _, p in sim_dist) == 1
    exp_sz = Fraction(0)
    cov_prob = [Fraction(0) for _ in range(n)]
    for q, p in sim_dist:
        qf = frozenset(q)
        assert qf in qk_set, f"{q} is not a QK!"
        exp_sz += p * len(qf)
        cov = set(qf)
        for u in qf:
            cov |= out[u]
        for v in cov:
            cov_prob[v] += p
    min_sim_cov = min(cov_prob)
    print(f"=== {name} (n={n}) ===")
    print(f"  oriented={oriented}, sf={sf}, sinkf={sinkf}, SC={sc}, Delta^-={max_indeg}")
    print(f"  |Q(D)|={len(qks)}, |Q_small(D)| (size<={half})={len(small_qks)}")
    print(f"  Exact dual upper bound max_{{Q small}} w(N^+[Q]) = {max_cov} (< 1/2? {max_cov < Fraction(1,2)})")
    print(f"  Exact Sim(D) witness: E[|Q|] = {exp_sz} (<= {Fraction(n,2)}? {exp_sz <= Fraction(n,2)}), min_v Pr[cov] = {min_sim_cov}")

# 1. D9_sink: oriented, source-free, sink-bearing, Delta^-=3, n=9
arcs_d9s = [(1,2),(2,3),(3,1), (1,0),(2,0),(3,0), (0,4),(4,1),(4,2),(4,3)] + [(0,z) for z in range(5,9)]
check_ce("D9_sink", 9, arcs_d9s, [0,1,1,1,2,0,0,0,0], 5,
         [({0}, Fraction(1,2)), ({4,5,6,7,8}, Fraction(1,2))])

# 2. D9_digon: digons, SC, source-free, sink-free, n=9
arcs_d9d = arcs_d9s + [(z,0) for z in range(5,9)]
check_ce("D9_digon", 9, arcs_d9d, [0,1,1,1,2,0,0,0,0], 5,
         [({0}, Fraction(1,2)), ({4,5,6,7,8}, Fraction(1,2))])

# 3. D11_ori_sc: oriented, SC, source-free, sink-free, n=11
arcs_d11 = [(1,2),(2,3),(3,1), (1,0),(2,0),(3,0), (0,4),(4,1),(4,2),(4,3), (5,0),(4,5)] + [(0,z) for z in range(6,11)] + [(z,5) for z in range(6,11)]
check_ce("D11_ori_sc", 11, arcs_d11, [0,1,1,1,2,0,0,0,0,0,0], 5,
         [({0}, Fraction(1,2)), ({4,6,7,8,9,10}, Fraction(1,2))])
