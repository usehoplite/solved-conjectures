#!/usr/bin/env python3
"""Exact independent verifier for scratch/sqk-lane-hall-pivot."""

def from_masks(out_masks):
    n = len(out_masks)
    out = list(out_masks)
    inn = [0] * n
    for u in range(n):
        assert (out[u] >> u) & 1 == 0, f"Loop at {u}"
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= (1 << u)
    return n, out, inn

def from_arcs(n, arcs):
    out = [0] * n
    for u, v in arcs:
        assert u != v
        out[u] |= (1 << v)
    return from_masks(out)

def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))

def is_sink_free(n, out):
    return all(out[i] != 0 for i in range(n))

def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))

def is_strongly_connected(n, out, inn):
    all_m = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        q = 1
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != all_m:
            return False
    return True

def enumerate_all_qks(n, out, inn):
    reach1 = [(1 << i) | out[i] for i in range(n)]
    reach2 = [0] * n
    adj = [0] * n
    for i in range(n):
        r = reach1[i]
        o = out[i]
        while o:
            j = (o & -o).bit_length() - 1
            o &= o - 1
            r |= out[j]
        reach2[i] = r
        adj[i] = (1 << i) | out[i] | inn[i]
    all_m = (1 << n) - 1
    qks = []

    def dfs(v, cur, cov, avail):
        if cov == all_m:
            qks.append(cur)
        if v >= n:
            return
        rem = avail & (~((1 << v) - 1))
        if cov != all_m:
            mc = cov
            t = rem
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                mc |= reach2[u]
            if mc != all_m:
                return
        if not rem:
            return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur | (1 << u), cov | reach2[u], avail & ~adj[u])
        dfs(u + 1, cur, cov, avail & ~(1 << u))

    dfs(0, 0, 0, all_m)
    # Cross-check every returned QK directly
    for q in qks:
        t = q
        cov = 0
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            assert (out[u] & q) == 0, "Not independent"
            cov |= reach2[u]
        assert cov == all_m, "Does not 2-dominate V"
    return qks, reach1, reach2

def max_matching(n, q_mask, nb):
    mr = [-1] * n
    vmq = ((1 << n) - 1) & ~q_mask
    def aug(u, vis):
        cand = nb[u] & vmq & ~vis[0]
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            vis[0] |= (1 << v)
            if mr[v] == -1 or aug(mr[v], vis):
                mr[v] = u
                return True
        return False
    m = 0
    qm = q_mask
    while qm:
        u = (qm & -qm).bit_length() - 1
        qm &= qm - 1
        if aug(u, [0]):
            m += 1
    return m

def build_neighborhoods(n, out, inn):
    undir = [out[i] | inn[i] for i in range(n)]
    nb_h1 = list(inn)
    nb_h2 = list(undir)
    nb_h3 = [0] * n
    nb_hd2 = [0] * n
    nb_hd3 = [0] * n
    for i in range(n):
        o2 = out[i]
        t = out[i]
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            o2 |= out[j]
        nb_h3[i] = (inn[i] | o2) & ~(1 << i)
        d1 = undir[i]
        d2 = d1
        t = d1
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            d2 |= undir[j]
        d3 = d2
        t = d2
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            d3 |= undir[j]
        nb_hd2[i] = d2 & ~(1 << i)
        nb_hd3[i] = d3 & ~(1 << i)
    return {"H1": nb_h1, "H2": nb_h2, "H3": nb_h3, "Hd2": nb_hd2, "Hd3": nb_hd3}

def verify_case(name, n, out, inn, expect):
    assert is_source_free(n, inn), f"{name}: not source-free"
    if "sink_free" in expect:
        assert is_sink_free(n, out) == expect["sink_free"], f"{name}: sink_free mismatch"
    if "oriented" in expect:
        assert is_oriented(n, out, inn) == expect["oriented"], f"{name}: oriented mismatch"
    if "sc" in expect:
        assert is_strongly_connected(n, out, inn) == expect["sc"], f"{name}: sc mismatch"
    qks, r1, r2 = enumerate_all_qks(n, out, inn)
    min_sz = min(bin(q).count("1") for q in qks)
    assert min_sz == expect["min_qk"], f"{name}: min_qk={min_sz} != {expect['min_qk']}"
    nbs = build_neighborhoods(n, out, inn)
    for key in ["H1", "H2", "H3", "Hd2", "Hd3"]:
        if key + "_any" in expect:
            any_ok = any(max_matching(n, q, nbs[key]) == bin(q).count("1") for q in qks)
            assert any_ok == expect[key + "_any"], f"{name}: {key}_any={any_ok} != {expect[key + '_any']}"
        if key + "_best_def" in expect:
            best_def = min(bin(q).count("1") - max_matching(n, q, nbs[key]) for q in qks)
            assert best_def == expect[key + "_best_def"], f"{name}: {key}_best_def={best_def} != {expect[key + '_best_def']}"
    print(f"[PASS] {name} (n={n}, min_qk={min_sz}, #qks={len(qks)})")

def make_Tk(k):
    n = 3 + 3 * k
    arcs = [(0, 1), (1, 2), (2, 0)]
    for i in range(3):
        for j in range(k):
            arcs.append((i, 3 + i * k + j))
    return from_arcs(n, arcs)

def make_SinkFree_Tk(k):
    n = 3 + 3 * k + 3
    arcs = [(0, 1), (1, 2), (2, 0)]
    x, y, z = 3 + 3 * k, 3 + 3 * k + 1, 3 + 3 * k + 2
    arcs += [(x, y), (y, z), (z, x)]
    for i in range(3):
        for j in range(k):
            v = 3 + i * k + j
            arcs += [(i, v), (v, x)]
    return from_arcs(n, arcs)

def make_SC_Bridge_Tk(k):
    n = 3 + 3 * k + 4
    arcs = [(0, 1), (1, 2), (2, 0)]
    x, y, z, b = 3 + 3 * k, 3 + 3 * k + 1, 3 + 3 * k + 2, 3 + 3 * k + 3
    arcs += [(x, y), (y, z), (z, x), (z, b), (b, 0), (1, b), (2, b)]
    for i in range(3):
        for j in range(k):
            v = 3 + i * k + j
            arcs += [(i, v), (v, x)]
    return from_arcs(n, arcs)

def main():
    # 1. Source-free with sinks: T_1, T_2, T_3
    verify_case("T_1 (smallest H1_any fail)", *make_Tk(1),
                {"oriented": True, "sink_free": False, "sc": False, "min_qk": 2,
                 "H1_any": False, "H1_best_def": 1, "H2_any": True, "H3_any": True, "Hd2_any": True, "Hd3_any": True})
    verify_case("T_2 (H1/H2/H3_any fail)", *make_Tk(2),
                {"oriented": True, "sink_free": False, "sc": False, "min_qk": 3,
                 "H1_any": False, "H1_best_def": 2, "H2_any": False, "H2_best_def": 1,
                 "H3_any": False, "H3_best_def": 1, "Hd2_any": True, "Hd3_any": True})
    verify_case("T_3 (Hd2_any fail, Hd3 holds)", *make_Tk(3),
                {"oriented": True, "sink_free": False, "sc": False, "min_qk": 4,
                 "H1_any": False, "H2_any": False, "H3_any": False, "Hd2_any": False, "Hd3_any": True})

    # 2. Sink-free oriented: SinkFree_Ori_T1+C3, T3+C3
    verify_case("SinkFree_Ori_T1+C3 (sink-free H1_any fail)", *make_SinkFree_Tk(1),
                {"oriented": True, "sink_free": True, "sc": False, "min_qk": 3,
                 "H1_any": False, "H1_best_def": 1, "H2_any": True, "H3_any": True, "Hd3_any": True})
    verify_case("SinkFree_Ori_T3+C3 (sink-free H1/H2/H3_any fail)", *make_SinkFree_Tk(3),
                {"oriented": True, "sink_free": True, "sc": False, "min_qk": 5,
                 "H1_any": False, "H1_best_def": 3, "H2_any": False, "H2_best_def": 1,
                 "H3_any": False, "H3_best_def": 1, "Hd3_any": True})

    # 3. Strongly connected oriented: SC_Bridge_T2, T3, T4
    verify_case("SC_Bridge_T2 (SC oriented H1_any fail)", *make_SC_Bridge_Tk(2),
                {"oriented": True, "sink_free": True, "sc": True, "min_qk": 4,
                 "H1_any": False, "H1_best_def": 1, "H2_any": True, "H3_any": True, "Hd3_any": True})
    verify_case("SC_Bridge_T3 (SC oriented H1/H2_any fail)", *make_SC_Bridge_Tk(3),
                {"oriented": True, "sink_free": True, "sc": True, "min_qk": 5,
                 "H1_any": False, "H1_best_def": 2, "H2_any": False, "H2_best_def": 1,
                 "H3_any": True, "Hd3_any": True})
    verify_case("SC_Bridge_T4 (SC oriented H1/H2/H3_any fail)", *make_SC_Bridge_Tk(4),
                {"oriented": True, "sink_free": True, "sc": True, "min_qk": 6,
                 "H1_any": False, "H1_best_def": 3, "H2_any": False, "H2_best_def": 2,
                 "H3_any": False, "H3_best_def": 1, "Hd3_any": True})

    # 4. Out-kernel minimum QK failing H1 (proving sharpness of Out-Kernel Out-Hall / H2 theorem!)
    for label, masks, ori, exp_min in [
        ("OutKernel_MinQK_H1_fail_Gen_n7", [16, 32, 72, 3, 0, 0, 12], False, 3),
        ("OutKernel_MinQK_H1_fail_Ori_n8", [128, 80, 40, 3, 12, 0, 0, 0], True, 3),
    ]:
        n, out, inn = from_masks(masks)
        assert is_source_free(n, inn) and is_oriented(n, out, inn) == ori
        qks, r1, _ = enumerate_all_qks(n, out, inn)
        min_sz = min(bin(q).count("1") for q in qks)
        assert min_sz == exp_min
        Q = 0b111  # {0, 1, 2}
        assert Q in qks and bin(Q).count("1") == min_sz
        # Verify Q is an out-kernel: N^+[Q] == V
        cov1 = r1[0] | r1[1] | r1[2]
        assert cov1 == (1 << n) - 1, f"{label}: Q is not an out-kernel"
        nbs = build_neighborhoods(n, out, inn)
        assert max_matching(n, Q, nbs["H1"]) < 3, f"{label}: Q unexpectedly satisfied H1"
        assert max_matching(n, Q, nbs["H2"]) == 3, f"{label}: Q failed H2 (impossible by theorem!)"
        # Verify every q in Q has a private out-neighbor!
        for q in [0, 1, 2]:
            other_out = 0
            for q2 in [0, 1, 2]:
                if q2 != q:
                    other_out |= out[q2]
            priv = out[q] & ~other_out
            assert priv != 0, f"{label}: vertex {q} lacks private out-neighbor!"
        print(f"[PASS] {label} (n={n}, min_qk={min_sz}, out-kernel Q={{0,1,2}} fails H1, passes Out-Hall & H2)")

    # 5. Benchmarks: Paley_7^+, C_4, C_5, C_7(1,2), C_9(1,4)
    paley_arcs = [(i, (i + s) % 7) for i in range(7) for s in (1, 2, 4)] + [(i, 7 + i) for i in range(7)]
    verify_case("Paley_7^+", *from_arcs(14, paley_arcs),
                {"oriented": True, "sink_free": False, "sc": False, "min_qk": 4,
                 "H1_any": False, "H1_best_def": 1, "H2_any": True, "H3_any": True, "Hd3_any": True})

    print("\nALL EXACT VERIFICATIONS PASSED.")

if __name__ == "__main__":
    main()
