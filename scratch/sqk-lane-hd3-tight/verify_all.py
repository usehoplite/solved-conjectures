#!/usr/bin/env python3
"""Independent exact verifier for scratch/sqk-lane-hd3-tight."""

def from_arcs(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= 1 << v
        inn[v] |= 1 << u
    return n, out, inn

def from_masks(out_masks):
    n = len(out_masks)
    out = list(out_masks)
    inn = [0] * n
    for u in range(n):
        assert ((out[u] >> u) & 1) == 0
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= 1 << u
    return n, out, inn

def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))

def is_sink_free(n, out):
    return all(out[i] != 0 for i in range(n))

def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))

def is_strongly_connected(n, out, inn):
    all_m = (1 << n) - 1
    for adj in (out, inn):
        vis = 1; q = 1
        while q:
            u = (q & -q).bit_length() - 1; q &= q - 1
            nxt = adj[u] & ~vis; vis |= nxt; q |= nxt
        if vis != all_m:
            return False
    return True

def enumerate_all_qks(n, out, inn):
    r2 = [0] * n
    adj = [0] * n
    for i in range(n):
        r = (1 << i) | out[i]
        o = out[i]
        while o:
            j = (o & -o).bit_length() - 1; o &= o - 1
            r |= out[j]
        r2[i] = r
        adj[i] = (1 << i) | out[i] | inn[i]
    all_m = (1 << n) - 1
    qks = []
    def dfs(v, cur, cov, avail):
        rem = avail & (~((1 << v) - 1))
        if not rem:
            if cov == all_m:
                qks.append(cur)
            return
        if cov != all_m:
            mc = cov; t = rem
            while t:
                u = (t & -t).bit_length() - 1; t &= t - 1
                mc |= r2[u]
            if mc != all_m:
                return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur | (1 << u), cov | r2[u], avail & ~adj[u])
        dfs(u + 1, cur, cov, avail & ~(1 << u))
    dfs(0, 0, 0, all_m)
    # Independent cross-check of uniqueness and QK validity
    assert len(qks) == len(set(qks)), "Duplicate QK enumerated"
    for q in qks:
        t = q; cov = 0
        while t:
            u = (t & -t).bit_length() - 1; t &= t - 1
            assert (out[u] & q) == 0, "Not independent"
            cov |= r2[u]
        assert cov == all_m, "Does not 2-dominate V"
    return qks

def build_neighborhoods(n, out, inn):
    undir = [out[i] | inn[i] for i in range(n)]
    d3 = [0] * n
    d4 = [0] * n
    b1f2 = [0] * n
    for i in range(n):
        s1 = undir[i]
        s2 = s1; t = s1
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; s2 |= undir[j]
        s3 = s2; t = s2
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; s3 |= undir[j]
        s4 = s3; t = s3
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; s4 |= undir[j]
        d3[i] = s3 & ~(1 << i)
        d4[i] = s4 & ~(1 << i)

        f1 = inn[i]
        f2 = 0; t = f1
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; f2 |= out[j]
        f3 = 0; t = f2
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; f3 |= out[j]
        b1f2[i] = (inn[i] | out[i] | f2 | f3) & ~(1 << i)
    return {"H1": list(inn), "H2": undir, "b1f2": b1f2, "Hd3": d3, "Hd4": d4}

def max_matching(n, q_mask, nb):
    mr = [-1] * n
    vmq = ((1 << n) - 1) & ~q_mask
    def aug(u, vis):
        cand = nb[u] & vmq & ~vis[0]
        while cand:
            v = (cand & -cand).bit_length() - 1; cand &= cand - 1
            vis[0] |= 1 << v
            if mr[v] == -1 or aug(mr[v], vis):
                mr[v] = u; return True
        return False
    cnt = 0; qm = q_mask
    while qm:
        u = (qm & -qm).bit_length() - 1; qm &= qm - 1
        if aug(u, [0]): cnt += 1
    return cnt

def make_Petal_Hd3(m=4, r=5):
    n = 5 + 2 * r + m + (m + 1)
    arcs = [(0, 1), (1, 2), (2, 0), (1, 3), (3, 4)]
    cur = 5
    for _ in range(r):
        yi, zi = cur, cur + 1; cur += 2
        arcs += [(4, yi), (yi, zi), (zi, 4)]
    for _ in range(m):
        arcs.append((0, cur)); cur += 1
    for _ in range(m + 1):
        arcs.append((3, cur)); cur += 1
    return from_arcs(n, arcs)

def make_SC_Petal_Hd3(m=7, r=8):
    n = 7 + 2 * r + m + (m + 1)
    arcs = [(0, 1), (1, 2), (2, 0), (1, 3), (3, 4), (1, 5), (5, 6), (6, 2)]
    cur = 7
    z0 = None
    for i in range(r):
        yi, zi = cur, cur + 1; cur += 2
        if i == 0: z0 = zi
        arcs += [(4, yi), (yi, zi), (zi, 4)]
    arcs.append((z0, 6))
    for _ in range(m):
        arcs += [(0, cur), (cur, 5)]; cur += 1
    for _ in range(m + 1):
        arcs += [(3, cur), (cur, z0)]; cur += 1
    return from_arcs(n, arcs)

def make_C3_depth2_back(k2=5):
    n = 6 + 3 * k2
    arcs = [(0, 1), (1, 2), (2, 0)]
    for i in range(3):
        b = 3 + i
        arcs += [(i, b), (b, (i + 2) % 3)]
        for l in range(k2):
            arcs.append((b, 6 + i * k2 + l))
    return from_arcs(n, arcs)

def verify_case(name, n, out, inn, expect):
    assert is_source_free(n, inn), f"{name}: not source-free"
    if "sink_free" in expect:
        assert is_sink_free(n, out) == expect["sink_free"]
    if "oriented" in expect:
        assert is_oriented(n, out, inn) == expect["oriented"]
    if "sc" in expect:
        assert is_strongly_connected(n, out, inn) == expect["sc"]
    qks = enumerate_all_qks(n, out, inn)
    min_sz = min(bin(q).count("1") for q in qks)
    min_qks = [q for q in qks if bin(q).count("1") == min_sz]
    assert min_sz == expect["min_qk"], f"{name}: min_qk={min_sz}"
    if "num_min_qks" in expect:
        assert len(min_qks) == expect["num_min_qks"], f"{name}: #min={len(min_qks)}"
    nbs = build_neighborhoods(n, out, inn)
    for key in ["H1", "H2", "b1f2", "Hd3", "Hd4"]:
        if key + "_anymin_best_def" in expect:
            val = min(min_sz - max_matching(n, q, nbs[key]) for q in min_qks)
            assert val == expect[key + "_anymin_best_def"], f"{name}: {key}_anymin={val}"
        if key + "_allmin_max_def" in expect:
            val = max(min_sz - max_matching(n, q, nbs[key]) for q in min_qks)
            assert val == expect[key + "_allmin_max_def"], f"{name}: {key}_allmin={val}"
        if key + "_any_best_def" in expect:
            val = min(bin(q).count("1") - max_matching(n, q, nbs[key]) for q in qks)
            assert val == expect[key + "_any_best_def"], f"{name}: {key}_any={val}"
        if key + "_ok_count" in expect:
            cnt = sum(1 for q in qks if max_matching(n, q, nbs[key]) == bin(q).count("1"))
            assert cnt == expect[key + "_ok_count"], f"{name}: {key}_ok={cnt}"
    print(f"[PASS] {name} (n={n}, min_qk={min_sz}, #min_qks={len(min_qks)}, #qks={len(qks)})")

def verify_indep_1dom_lemma():
    # Verify Theorem 1 constructively on all independent sets of C5, T2, and a digon+source graph
    cases = [
        ("C5", *from_arcs(5, [(i, (i + 1) % 5) for i in range(5)])),
        ("T2", *from_arcs(9, [(0,1),(1,2),(2,0),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8)])),
        ("Digon+Source", *from_arcs(5, [(0,1),(1,0),(0,2),(2,3),(3,4),(4,2)])),
    ]
    for name, n, out, inn in cases:
        qks = enumerate_all_qks(n, out, inn)
        dom1s = []
        for q in qks:
            d1 = q; t = q
            while t:
                u = (t & -t).bit_length() - 1; t &= t - 1
                d1 |= out[u]
            dom1s.append(d1)
        for S in range(1, 1 << n):
            # Check if S is independent
            indep = True
            t = S
            while t:
                u = (t & -t).bit_length() - 1; t &= t - 1
                if out[u] & S:
                    indep = False; break
            if not indep:
                continue
            assert any((d1 & S) == S for d1 in dom1s), f"Lemma failed on {name} S={S}"
    print("[PASS] Independent-Set 1-Domination Lemma verified on all independent sets of C5, T2, Digon+Source")

def main():
    verify_indep_1dom_lemma()

    verify_case(
        "Petal_Hd3(m=4,r=5) [Refutes Hd3_anymin/allmin & b1f2_anymin/allmin]",
        *make_Petal_Hd3(4, 5),
        {"oriented": True, "sink_free": False, "sc": False,
         "min_qk": 6, "num_min_qks": 1,
         "Hd3_anymin_best_def": 1, "b1f2_anymin_best_def": 2,
         "Hd4_anymin_best_def": 0, "Hd3_any_best_def": 0},
    )

    verify_case(
        "SC_Petal_Hd3(m=7,r=8) [Strongly connected oriented refutation of Hd3_anymin & b1f2_anymin]",
        *make_SC_Petal_Hd3(7, 8),
        {"oriented": True, "sink_free": True, "sc": True,
         "min_qk": 9, "num_min_qks": 1,
         "Hd3_anymin_best_def": 1, "b1f2_anymin_best_def": 4,
         "Hd4_anymin_best_def": 0, "Hd3_any_best_def": 0},
    )

    verify_case(
        "C3_depth2_back(k2=5) [Sharp dichotomy: ONLY the unique min-QK satisfies Hd3, 1/131]",
        *make_C3_depth2_back(5),
        {"oriented": True, "sink_free": False, "sc": False,
         "min_qk": 3, "num_min_qks": 1,
         "Hd3_anymin_best_def": 0, "Hd3_ok_count": 1},
    )

    verify_case(
        "Tight_n7_H1_allmin_fail [Connected oriented tight n=7: H1_allmin fails, H2_allmin & H1_any hold]",
        *from_masks([32, 16, 0, 3, 4, 64, 8]),
        {"oriented": True, "sink_free": False, "sc": False,
         "min_qk": 3,
         "H1_allmin_max_def": 1, "H2_allmin_max_def": 0, "H1_any_best_def": 0},
    )

    print("\nALL 5 EXACT VERIFICATION SUITES PASSED!")

if __name__ == "__main__":
    main()
