from audit_lane157 import ok_acyclic, Np_set, is_qk, is_source_free, two_set_2okp, peel_sf

def build_G3_ori_sf(m):
    """
    3-way cyclically symmetric, sink-free, strictly oriented 3-acyclic digraph of order n = 3m + 12 (or 3m + 15)
    designed to refute 3-permutation 2-Redundant K3-Pruning (even with prune_all=True) to 2/3 n!
    For each color c in {0, 1, 2}:
      k[c] in A[c]
      y[c] in A[c+2]  (Wait: to stop y[c] from being in OK(A[c+2]), add arc k[c+2] -> y[c] inside A[c+2]!)
      b[c] in A[c]    (to stop b[c] from being in OK(A[c]), add arc k[c] -> b[c]? No, b[c] needs to be in R when c-1 is peeled!)
      Wait: when A[2] is peeled, K3 = OK(A[2]).
      Vertices in A[2]: k[2], y[0], b[2], p[1], U[2].
      If inside A[2] we have k[2] -> y[0], k[2] -> b[2], k[2] -> p[1] (and NO arcs to/from U[2]!),
      then OK(A[2]) = {k[2]} u U[2] (EXACTLY!!).
      Check! When A[2] is peeled:
        K3 = {k[2]} u U[2].
        N^+[K3] deletes:
          - k[2], y[0], b[2], p[1], U[2] (inside A[2])
          - y[2] (since k[2] -> y[2])
          - p[2] (since U[2] -> p[2])
        What remains in R = D - N^+[K3]?
          - From c=0: k[0], b[0], p[0], U[0] (note y[0] was deleted by k[2]->y[0]!)
          - From c=1: k[1], y[1], b[1], U[1] (note p[1] was deleted by k[2]->p[1]!)
        WAIT: U[1] had U[1] -> p[1], and p[1] was deleted! So U[1] has no out-neighbors in R,
        and U[1] has in-neighbor y[0], which WAS deleted! So U[1] becomes isolated sources in R!
        Wait: y[0] was in N^+(k[2]), so U[1] IS 2-reached by k[2] — AND when k[2] is dropped by b[0] -> k[2],
        BOTH U[0] AND U[1] become unreached!! Wait: if BOTH U[0] and U[1] are added AND U[2] is kept,
        that would be 3m/3m -> wait, k[2] -> y[0] -> U[1] is dist 2 from k[2], AND k[2] -> y[2] -> U[0] is dist 2 from k[2]!
        EVEN BETTER: we only need U[0] (size m) + U[2] (size m) = 2m out of 3m + 12!!
        Let's check if ANY vertex of U[0] or U[2] is 2-redundant!
    """
    idx = 0
    k = [0]*3; y = [0]*3; b = [0]*3; p = [0]*3; U = [[] for _ in range(3)]
    for c in range(3):
        k[c] = idx; idx += 1
        y[c] = idx; idx += 1
        b[c] = idx; idx += 1
        p[c] = idx; idx += 1
        U[c] = list(range(idx, idx + m)); idx += m
    n = idx
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)

    A = [0, 0, 0]
    for c in range(3):
        A[c] |= (1 << k[c]) | (1 << b[c]) | (1 << y[(c+1)%3]) | (1 << p[(c+2)%3])
        for u in U[c]:
            A[c] |= (1 << u)

    for c in range(3):
        cp1 = (c + 1) % 3
        cp2 = (c + 2) % 3
        # Inside A[c]: k[c] -> b[c], k[c] -> p[c+2], b[c] -> y[c+1]? No: if b[c]->y[c+1] then b[0]->y[1]->U[2] is dist 2!
        # Instead: k[c] -> b[c] -> p[c+2] -> y[c+1] (NO: p[c+2] is in A[c], y[c+1] is in A[c]!)
        # Wait: k[c] -> p[c+2] -> y[c+1] inside A[c] is acyclic, AND OK(A[c]) = {k[c]} u U[c] (since k[c]->b[c], k[c]->p[c+2], and y[c+1] has k[c]->y[c+1]?)
        # Wait: if k[c]->p[c+2] and p[c+2]->y[c+1], then in OK(A[c]), deleting k[c] and p[c+2] leaves y[c+1] as a source of A[c]!
        # To prevent y[c+1] from being in OK(A[c]), just add ONE vertex d[c] in A[c] with k[c] -> d[c] -> y[c+1]? No, k[c]->y[c+1] directly makes y[c+1] deleted by k[c]!
        # Wait: why did k[0] get picked into I_R earlier? ONLY because p[0]->k[0] and b[0]->p[0] made k[0] a source of R!
        # Just add b[0] -> k[0]? No, b[0] and k[0] are in A[0], and k[0]->b[0] is already there!
        # Instead: don't put p[0]->k[0]! Put p[0] -> k[1] (so k[0] has in-neighbor b[1], wait b[1] is in R_sf? No, put p[0] -> b[1]!)
        # Let's just put: inside A[c]: k[c] -> y[c+1], k[c] -> b[c], k[c] -> p[c+2], AND b[c+2] -> k[c]? Already have b[c] -> k[c+2] and b[c] -> k[c+1]!
        # Wait: we want k[0] to NOT be in I_R when A[2] is peeled!
        # Why was k[0] in I_R? Because k[0]'s ONLY in-neighbors were p[0] (deleted by b[0]->p[0]), b[2] (deleted by k[2]->b[2]), b[1] (still in R)!
        # WAIT: b[1] WAS STILL IN R! Why wasn't b[1] blocking k[0]?! Because b[1] was deleted or picked AFTER k[0]!
        # If we put k[2] -> k[0] (cross arc A[2]->A[0]!), then k[0] IS DELETED BY K3 = {k[2]} u U[2]!!
        add(k[c], y[cp1])
        add(k[c], b[c])
        add(k[c], p[cp2])
        add(k[c], k[cp1])
        # Cross arcs:
        # k[c] -> y[c] (y[c] is in A[c+2])
        add(k[c], y[c])
        # y[c] -> U[c+1] and y[c] -> b[c+1]
        add(y[c], b[cp1])
        for u in U[cp1]:
            add(y[c], u)
        # b[c] -> p[c], b[c] -> k[c+2] (hits k[c+2] in K3!), b[c] -> k[c+1]
        add(b[c], p[c])
        add(b[c], k[cp2])
        add(b[c], k[cp1])
        # U[c] -> p[c]
        for u in U[c]:
            add(u, p[c])
        # p[c] -> k[c] (sink-free! p[c] is in A[c+1], k[c] is in A[c])
        add(p[c], k[c])

    return n, out, A

def pruned_k3_perm(n, out, A, p1, p2, p3, prune_all):
    allV = (1 << n) - 1
    K3 = ok_acyclic(n, out, A[p3])
    R = allV & ~(K3 | Np_set(out, K3, allV))
    I, P, S_iso, R_sf = peel_sf(n, out, R)
    in_R = 0
    for u in range(n):
        if (R >> u) & 1: in_R |= (out[u] & R)
    U = S_iso & (R & ~in_R)
    Q1, Q2 = two_set_2okp(n, out, R_sf, A[p1], A[p2])
    best = n
    for Qbase in (I | Q1, I | Q2):
        C = K3; Q = Qbase
        while True:
            hit = C & Np_set(out, Q, allV)
            newC = C & ~hit
            cur = Q | newC
            r1 = cur | Np_set(out, cur, allV)
            r2 = r1 | Np_set(out, r1, allV)
            addU = U & ~r2
            if newC == C and addU == 0:
                break
            C = newC; Q |= addU
        fullQ = Q | C
        assert is_qk(n, out, fullQ, allV)
        cand = fullQ if prune_all else C
        changed = True
        while changed:
            changed = False
            t = cand & fullQ
            while t:
                v = (t & -t).bit_length() - 1
                t &= t - 1
                testQ = fullQ & ~(1 << v)
                if is_qk(n, out, testQ, allV):
                    fullQ = testQ
                    changed = True
                    break
        best = min(best, fullQ.bit_count())
    return best

for m in [4, 5, 6, 7, 8, 9, 10]:
    n, out, A = build_G3_ori_sf(m)
    allV = (1 << n) - 1
    assert is_source_free(n, out, allV)
    for u in range(n):
        assert out[u] != 0, f"sink {u}"
        for v in range(u+1, n):
            assert not (((out[u] >> v) & 1) and ((out[v] >> u) & 1)), f"digon {u}-{v}"
    for c in range(3):
        ok_acyclic(n, out, A[c])
    rk3 = [pruned_k3_perm(n, out, A, 0, 1, 2, False),
           pruned_k3_perm(n, out, A, 1, 2, 0, False),
           pruned_k3_perm(n, out, A, 2, 0, 1, False)]
    rall = [pruned_k3_perm(n, out, A, 0, 1, 2, True),
            pruned_k3_perm(n, out, A, 1, 2, 0, True),
            pruned_k3_perm(n, out, A, 2, 0, 1, True)]
    print(f"G3_ori_sf(m={m}) n={n} (half={n//2}): prune_K3={rk3}, prune_ALL={rall}")
