from probe_all_t2 import all_qks, v1d_qks, get_in, reach1_set, reach2_set

def test_em_v_d4(m):
    # Vertices 0,1,2,3 = D4_V1D_Out: out = [6, 8, 2, 1]
    #   0 -> 1, 2
    #   1 -> 3
    #   2 -> 1
    #   3 -> 0
    # Vertices 4 .. 4+m-1 = E_m
    #   1 -> u for all u in E_m
    #   u -> {0, 2, 3} for all u in E_m
    n = 4 + m
    out = [0] * n
    out[0] = (1 << 1) | (1 << 2)
    out[1] = (1 << 3)
    out[2] = (1 << 1)
    out[3] = (1 << 0)
    for u in range(4, n):
        out[1] |= (1 << u)
        out[u] = (1 << 0) | (1 << 2) | (1 << 3)

    in_m = get_in(n, out)
    # 1. Check oriented (0 digons)
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                assert not ((out[v] >> u) & 1), f"digon {u}-{v}"
    # 2. Check strongly connected
    def bfs(adj_list, s):
        vis = {s}; q = [s]
        while q:
            u = q.pop()
            for v in range(n):
                if ((adj_list[u] >> v) & 1) and v not in vis:
                    vis.add(v); q.append(v)
        return len(vis) == n
    assert bfs(out, 0) and bfs(in_m, 0), "not SC!"

    # 3. Check P4-free (cograph!)
    adj = [out[u] | in_m[u] for u in range(n)]
    for a in range(n):
        for b in range(n):
            if b == a or not ((adj[a] >> b) & 1): continue
            for c in range(n):
                if c in (a,b) or not ((adj[b] >> c) & 1) or ((adj[a] >> c) & 1): continue
                for d in range(n):
                    if d in (a,b,c) or not ((adj[c] >> d) & 1) or ((adj[a] >> d) & 1) or ((adj[b] >> d) & 1): continue
                    assert False, f"found P4 {a}-{b}-{c}-{d}!"

    # 4. Check 4-colorable: {0}, {1}, {2, 3}, {4..n-1}
    cols = [0, 1, 2, 2] + [3] * m
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                assert cols[u] != cols[v], f"bad coloring {u}-{v}"

    # 5. Enumerate ALL QKs and ALL V1D-QKs at t = 4!
    qks = all_qks(n, out)
    vq = v1d_qks(n, out, 4, qks)
    min_sz = min(q.bit_count() for q in vq)
    print(f"E_{m} v D4_V1D_Out: n={n}, floor(n/2)={n//2}, SC=True, oriented=True, cograph=True, 4-col=True, |QKs|={len(qks)}, |V1D-QKs(t=4)|={len(vq)}, min_v1d={min_sz} (CE={min_sz > n//2})")
    if len(vq) <= 5:
        print("  ALL V1D-QKs at t=4:", [[v for v in range(n) if (q>>v)&1] for q in vq])
        print("  ALL QKs of D:", [[v for v in range(n) if (q>>v)&1] for q in qks])

for m in [4, 5, 6, 7]:
    test_em_v_d4(m)
