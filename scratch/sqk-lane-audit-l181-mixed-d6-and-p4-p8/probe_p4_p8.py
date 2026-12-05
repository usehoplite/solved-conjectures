def check_digraph(name, n, edges):
    out_m = [0] * n
    in_m = [0] * n
    for u, v in edges:
        if u != v:
            out_m[u] |= (1 << v)
            in_m[v] |= (1 << u)
    all_m = (1 << n) - 1
    # Check SC
    def reach(adj):
        vis = 1
        q = 1
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        return vis == all_m
    sc = reach(out_m) and reach(in_m)
    if not sc:
        print(f"{name}: NOT SC!")
        return
    # Check oriented
    digons = sum(1 for i in range(n) for j in range(i+1, n) if ((out_m[i] >> j) & 1) and ((out_m[j] >> i) & 1))
    # Find all in-QKs and out-QKs (works well up to n <= 20 if sparse/structured)
    sym = [out_m[i] | in_m[i] | (1 << i) for i in range(n)]
    def n_out(S):
        r = 0
        while S:
            b = S & -S
            r |= out_m[b.bit_length() - 1]
            S ^= b
        return r
    def n_in(S):
        r = 0
        while S:
            b = S & -S
            r |= in_m[b.bit_length() - 1]
            S ^= b
        return r

    in_qks = []
    out_qks = []
    # Only enumerate maximal? No, all IS that are QKs!
    # To be fast for n up to 24, collapse exact twins!
    # Wait: for small n <= 18 just brute force IS
    def dfs(cur, allowed):
        if cur:
            d1 = n_out(cur)
            if (cur | d1 | n_out(d1)) == all_m:
                out_qks.append(cur)
            r1 = n_in(cur)
            if (cur | r1 | n_in(r1)) == all_m:
                in_qks.append(cur)
        m = allowed
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            dfs(cur | b, m & ~sym[u])
    dfs(0, all_m)
    best_p4 = max((n_out(R).bit_count() - R.bit_count()) for R in in_qks)
    min_ov_w = min((Q & R).bit_count() for Q in out_qks for R in in_qks)
    half = n // 2
    sq = [Q for Q in out_qks if Q.bit_count() <= half]
    sr = [R for R in in_qks if R.bit_count() <= half]
    min_ov_s = min((Q & R).bit_count() for Q in sq for R in sr) if (sq and sr) else 999
    print(f"{name}: n={n} digons={digons} #outQK={len(out_qks)} #inQK={len(in_qks)} best_p4={best_p4} min_ov_w={min_ov_w} min_ov_s={min_ov_s}")
    if best_p4 <= 0:
        for R in in_qks:
            ex = n_out(R).bit_count() - R.bit_count()
            if ex >= best_p4:
                verts = [i for i in range(n) if (R >> i) & 1]
                print(f"  top in-QK R={verts} |R|={len(verts)} |N+(R)|={n_out(R).bit_count()} ex={ex}")

# Test 1: B(3) + C(3) + A(3*k) with C3 on B and C3 on C
for k in [2, 3]:
    # 0,1,2 = B; 3,4,5 = C; 6..6+3k-1 = A0, A1, A2
    edges = []
    for i in range(3):
        edges.append((i, (i+1)%3))          # b_i -> b_{i+1}
        edges.append((3+i, 3+(i+1)%3))      # c_i -> c_{i+1}
        edges.append(((i+1)%3, 3+i))        # b_{i+1} -> c_i
        edges.append((3+i, i))              # c_i -> b_i
        for j in range(k):
            a = 6 + i*k + j
            edges.append((3+i, a))          # c_i -> A_i
            edges.append((a, i))            # A_i -> b_i
    check_digraph(f"BCA_k={k}", 6 + 3*k, edges)

# Test 2: What if c_i -> c_{i-1} instead of c_i -> c_{i+1}?
for k in [2, 3]:
    edges = []
    for i in range(3):
        edges.append((i, (i+1)%3))
        edges.append((3+i, 3+(i-1)%3))
        edges.append(((i+1)%3, 3+i))
        edges.append((3+i, i))
        for j in range(k):
            a = 6 + i*k + j
            edges.append((3+i, a))
            edges.append((a, i))
    check_digraph(f"BCA_revC_k={k}", 6 + 3*k, edges)

# Test 3: Blow-up of P_7 (Paley tournament on 7 vertices) — recall P_7 has NO 2 disjoint out-QKs!
# Wait: P_7 is self-converse, check P_7 itself and blow-ups of P_7!
p7_edges = [(i, (i + d) % 7) for i in range(7) for d in [1, 2, 4]]
check_digraph("P_7", 7, p7_edges)

# Test 4: Wait! What about P_7 where each vertex i has a "sink-like" leaf cluster A_i of size k?
# i.e. b -> A_i -> i for some b? Wait: in P_7, every vertex has out-degree 3 and in-degree 3.
# Try attaching k vertices A_i with A_i -> i and N-(i) -> A_i? No, we want small N+(A_i) = {i}.
for k in [1]:
    edges = list(p7_edges)
    for i in range(7):
        a = 7 + i
        edges.append((a, i))
        edges.append(((i + 3) % 7, a)) # 3 is a non-residue, so (i+3) -> a -> i while i -> (i+3)? No, 3 is non-res so i+3 -> i!
    check_digraph("P7_plus_leaves", 14, edges)
