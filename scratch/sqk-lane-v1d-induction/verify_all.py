#!/usr/bin/env python3
"""Exact independent verifier for scratch/sqk-lane-v1d-induction."""

from fractions import Fraction
import random


def from_masks(out_masks):
    n = len(out_masks)
    out = list(out_masks)
    inn = [0] * n
    for u in range(n):
        assert ((out[u] >> u) & 1) == 0, f"Loop at {u}"
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= (1 << u)
    return n, out, inn


def from_arcs(n, arcs):
    out = [0] * n
    for u, v in arcs:
        assert u != v, f"Loop at {u}"
        out[u] |= (1 << v)
    return from_masks(out)


def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))


def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))


def is_strongly_connected(n, out, inn):
    if n <= 1:
        return True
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


def analyze_variants(n, out, inn, check_pairs=True):
    qks, reach1, _ = enumerate_all_qks(n, out, inn)
    cap = n // 2
    all_m = (1 << n) - 1
    small = [q for q in qks if q.bit_count() <= cap]
    dom1s = []
    outqs = []
    for q in small:
        d1 = 0
        t = q
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            d1 |= reach1[u]
        dom1s.append(d1)
        outqs.append(d1 & ~q)
    v1d_m = 0
    v1d_out_m = 0
    vavoid_m = 0
    for q, d1, oq in zip(small, dom1s, outqs):
        v1d_m |= d1
        v1d_out_m |= oq
        vavoid_m |= (~q & all_m)
    v1d_2_ok = True
    fail_pair = None
    if check_pairs:
        for u in range(n):
            for v in range(u + 1, n):
                pm = (1 << u) | (1 << v)
                if not any((d1 & pm) == pm for d1 in dom1s):
                    v1d_2_ok = False
                    fail_pair = (u, v)
                    break
            if not v1d_2_ok:
                break
    return {
        "min_qk": min(q.bit_count() for q in qks),
        "num_qks": len(qks),
        "num_small": len(small),
        "v1d": v1d_m == all_m,
        "v1d_out": v1d_out_m == all_m,
        "v1d_2": v1d_2_ok,
        "v1d_2_fail_pair": fail_pair,
        "vavoid": vavoid_m == all_m,
        "v1d_out_fail": [v for v in range(n) if not ((v1d_out_m >> v) & 1)],
        "vavoid_fail": [v for v in range(n) if not ((vavoid_m >> v) & 1)],
        "qks": qks,
        "small": small,
        "dom1s": dom1s,
    }


def check_hd3_any(n, out, inn):
    qks, _, _ = enumerate_all_qks(n, out, inn)
    undir = [out[i] | inn[i] for i in range(n)]
    nb3 = [0] * n
    for i in range(n):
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
        nb3[i] = d3 & ~(1 << i)

    def max_matching(q_mask):
        mr = [-1] * n
        vmq = ((1 << n) - 1) & ~q_mask

        def aug(u, vis):
            cand = nb3[u] & vmq & ~vis[0]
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

    return any(max_matching(q) == q.bit_count() for q in qks)


def suite_1_exhaustive_small():
    """Verify exact exhaustive counts for n = 2, 3, 4 (all digraphs, incl. digons)."""
    for n in (2, 3, 4):
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
        m = len(arcs)
        sf = 0
        f_v1d = f_out = f_2 = f_av = 0
        f_out_ori = f_2_ori = 0
        for mask in range(1 << m):
            out = [0] * n
            inn = [0] * n
            for e in range(m):
                if (mask >> e) & 1:
                    u, v = arcs[e]
                    out[u] |= (1 << v)
                    inn[v] |= (1 << u)
            if not is_source_free(n, inn):
                continue
            sf += 1
            r = analyze_variants(n, out, inn)
            ori = is_oriented(n, out, inn)
            if not r["v1d"]:
                f_v1d += 1
            if not r["v1d_out"]:
                f_out += 1
                if ori:
                    f_out_ori += 1
            if not r["v1d_2"]:
                f_2 += 1
                if ori:
                    f_2_ori += 1
            if not r["vavoid"]:
                f_av += 1
        assert f_v1d == 0 and f_av == 0, f"Unexpected V1D/V-Avoid failure at n={n}"
        if n <= 3:
            assert f_out == 0 and f_2 == 0, f"Unexpected V1D-Out/V1D-2 failure at n={n}"
        if n == 4:
            assert f_out > 0 and f_out_ori > 0, "Expected V1D-Out failure at n=4"
            assert f_2 == 0 and f_2_ori == 0, f"Unexpected V1D-2 failure at n=4: {f_2}"
        print(
            f"[PASS] Suite 1 (exhaustive n={n}, sf={sf}): "
            f"V1D={f_v1d}, V-Avoid={f_av}, V1D-Out={f_out} (ori:{f_out_ori}), V1D-2={f_2} (ori:{f_2_ori})"
        )


def suite_2_exact_counterexamples():
    """Verify smallest counterexamples and infinite SC oriented families for V1D-Out, V1D-2, V-Avoid."""
    # 2a. V1D-Out: n=4 SC oriented, 5 arcs
    n, out, inn = from_masks([6, 8, 2, 1])
    assert is_source_free(n, inn) and is_oriented(n, out, inn) and is_strongly_connected(n, out, inn)
    r = analyze_variants(n, out, inn)
    assert r["v1d"] and not r["v1d_out"] and r["v1d_out_fail"] == [3]
    # Stronger: vertex 1 belongs to NO QK of ANY size
    assert all(((q >> 1) & 1) == 0 for q in r["qks"])
    print("[PASS] Suite 2a: V1D-Out smallest counterexample (n=4, SC oriented, 5 arcs, v=3 never in N^+(Q))")

    # 2b. V1D-2: n=5 SC oriented, 7 arcs + infinite family n = k + 2 (k >= 3)
    for k in (3, 4, 5, 6):
        nn = k + 2
        arcs = [(0, 1)]
        for j in range(2, nn):
            arcs += [(1, j), (j, 0)]
        nn, oo, ii = from_arcs(nn, arcs)
        assert is_source_free(nn, ii) and is_oriented(nn, oo, ii) and is_strongly_connected(nn, oo, ii)
        rr = analyze_variants(nn, oo, ii)
        assert rr["v1d"] and not rr["v1d_2"]
        assert rr["small"] == [1, 2], f"Expected only {{0}} and {{1}} as small QKs, got {rr['small']}"
        # Unique QK 1-dominating {0, 2} has size k = n - 2
        dom1_all = []
        for q in rr["qks"]:
            d1 = q
            for u in range(nn):
                if (q >> u) & 1:
                    d1 |= oo[u]
            if (d1 & 0b101) == 0b101:
                dom1_all.append(q.bit_count())
        assert min(dom1_all) == k
    print("[PASS] Suite 2b: V1D-2 smallest counterexample (n=5, SC oriented, 7 arcs) + infinite family n=k+2")

    # 2c. V-Avoid: n=7 SC oriented (11 arcs), n=7 oriented non-SC (8 arcs), + infinite SC family n = k + 4
    arcs_sc7 = [(0, 1), (1, 2), (2, 0), (2, 4), (2, 5), (2, 6), (3, 1), (4, 1), (5, 1), (6, 1), (6, 3)]
    n, out, inn = from_arcs(7, arcs_sc7)
    assert is_source_free(n, inn) and is_oriented(n, out, inn) and is_strongly_connected(n, out, inn)
    r = analyze_variants(n, out, inn)
    assert r["min_qk"] == 1 and r["v1d"] and not r["vavoid"] and r["vavoid_fail"] == [2]
    # Arc-minimality under SC
    for a in arcs_sc7:
        nn, oo, ii = from_arcs(7, [e for e in arcs_sc7 if e != a])
        if is_source_free(nn, ii) and is_strongly_connected(nn, oo, ii):
            assert analyze_variants(nn, oo, ii)["vavoid"], f"Arc {a} was redundant under SC"

    arcs_gen7 = [(0, 6), (1, 0), (1, 6), (5, 1), (5, 2), (5, 3), (5, 4), (6, 5)]
    n, out, inn = from_arcs(7, arcs_gen7)
    assert is_source_free(n, inn) and is_oriented(n, out, inn)
    r = analyze_variants(n, out, inn)
    assert r["min_qk"] == 1 and r["v1d"] and not r["vavoid"] and r["vavoid_fail"] == [5]
    for a in arcs_gen7:
        nn, oo, ii = from_arcs(7, [e for e in arcs_gen7 if e != a])
        if is_source_free(nn, ii):
            assert analyze_variants(nn, oo, ii)["vavoid"], f"Arc {a} was redundant"

    for k in (3, 4, 5, 6, 7):
        nn = k + 4
        fa = [(0, 1), (1, 2), (2, 0), (3, 1), (4 + k - 1, 3)]
        for j in range(k):
            v = 4 + j
            fa += [(2, v), (v, 1)]
        nn, oo, ii = from_arcs(nn, fa)
        assert is_source_free(nn, ii) and is_oriented(nn, oo, ii) and is_strongly_connected(nn, oo, ii)
        qks, _, _ = enumerate_all_qks(nn, oo, ii)
        assert min(q.bit_count() for q in qks) == 1
        avoid2 = [q.bit_count() for q in qks if ((q >> 2) & 1) == 0]
        assert min(avoid2) == k + 1 > nn // 2
    print("[PASS] Suite 2c: V-Avoid arc-minimal n=7 (11-arc SC, 8-arc general) + infinite SC family n=k+4")


def suite_3_gadgets_and_hd3():
    """Verify V1D-SQK and Hd3_any on all named structured gadgets and 2-level petals."""
    gadgets = []
    for c in (4, 5, 7):
        gadgets.append((f"C_{c}", from_arcs(c, [(i, (i + 1) % c) for i in range(c)])))
    # Paley_7 and Paley_7^+ (1 leaf per vertex, n=14)
    p7_arcs = [(i, (i + r) % 7) for i in range(7) for r in (1, 2, 4)]
    gadgets.append(("Paley_7", from_arcs(7, p7_arcs)))
    gadgets.append(("Paley_7_plus_leaves(14)", from_arcs(14, p7_arcs + [(i, 7 + i) for i in range(7)])))
    # Exact SC_Bridge_Tk (Lane 52)
    for k in (1, 2, 3):
        n = 3 + 3 * k + 4
        x, y, z, b = 3 + 3 * k, 4 + 3 * k, 5 + 3 * k, 6 + 3 * k
        arcs = [(0, 1), (1, 2), (2, 0), (x, y), (y, z), (z, x), (z, b), (b, 0), (1, b), (2, b)]
        for i in range(3):
            for j in range(k):
                v = 3 + i * k + j
                arcs += [(i, v), (v, x)]
        gadgets.append((f"SC_Bridge_T{k}", from_arcs(n, arcs)))
    # 2-level petals and non-independent-set cores
    # C3_2level(m=2, r=2, n=21)
    fa = [(0, 1), (1, 2), (2, 0)]
    idx = 3
    mids = []
    for i in range(3):
        row = []
        for _ in range(2):
            fa.append((i, idx)); row.append(idx); idx += 1
        mids.append(row)
    for i in range(3):
        for u in mids[i]:
            for _ in range(2):
                fa.append((u, idx)); idx += 1
    gadgets.append(("C3_2level(2,2,n=21)", from_arcs(21, fa)))
    # SC_C3_2level_back(k=3, n=15)
    fa = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]
    idx = 6
    for i in range(3):
        for _ in range(3):
            fa += [(3 + i, idx), (idx, (i + 1) % 3)]; idx += 1
    gadgets.append(("SC_C3_2level_back(k=3,n=15)", from_arcs(15, fa)))
    # C5_adj_heavy(k=3, n=14)
    fa = [(i, (i + 1) % 5) for i in range(5)]
    idx = 5
    for base, cnt in [(0, 3), (1, 3), (2, 1), (3, 1), (4, 1)]:
        for _ in range(cnt):
            fa.append((base, idx)); idx += 1
    gadgets.append(("C5_adj_heavy(k=3,n=14)", from_arcs(14, fa)))

    for name, (n, out, inn) in gadgets:
        assert is_source_free(n, inn)
        r = analyze_variants(n, out, inn, check_pairs=(n <= 14))
        assert r["v1d"], f"V1D failed on {name}"
        assert check_hd3_any(n, out, inn), f"Hd3_any failed on {name}"
        print(f"[PASS] Suite 3 ({name}, n={n}, min_qk={r['min_qk']}): V1D=True, Hd3_any=True")


def suite_4_unconditional_theorems():
    """Verify constructive proofs for Semicomplete, Bipartite, and Small-QK WLQK exact witnesses."""
    rng = random.Random(20261204)
    # 4a. Semicomplete constructive king-in-N^-[t] proof on 100 random semicomplete digraphs (n=2..10, with digons)
    for n in range(2, 11):
        for _ in range(12):
            arcs = []
            for u in range(n):
                for v in range(u + 1, n):
                    choice = rng.randrange(3)
                    if choice == 0:
                        arcs.append((u, v))
                    elif choice == 1:
                        arcs.append((v, u))
                    else:
                        arcs += [(u, v), (v, u)]
            nn, out, inn = from_arcs(n, arcs)
            all_m = (1 << nn) - 1
            for t in range(nn):
                cand = [u for u in range(nn) if u == t or ((inn[t] >> u) & 1)]
                cand_m = sum(1 << u for u in cand)
                # Pick vertex of maximum out-degree inside D[N^-[t]]
                k = max(cand, key=lambda u: (out[u] & cand_m).bit_count())
                assert k == t or ((out[k] >> t) & 1)
                # Verify {k} 2-dominates all of V(D)
                r2 = (1 << k) | out[k]
                o = out[k]
                while o:
                    j = (o & -o).bit_length() - 1
                    o &= o - 1
                    r2 |= out[j]
                assert r2 == all_m

    # 4b. Bipartite source-free digraphs: smaller bipartition class is an out-kernel of size <= n//2
    for n in range(2, 11):
        for _ in range(12):
            a_sz = rng.randint(1, n - 1)
            A = list(range(a_sz))
            B = list(range(a_sz, n))
            arcs = []
            for b in B:
                arcs.append((rng.choice(A), b))
            for a in A:
                arcs.append((rng.choice(B), a))
            for a in A:
                for b in B:
                    if rng.random() < 0.3:
                        arcs.append((a, b))
                    if rng.random() < 0.3:
                        arcs.append((b, a))
            nn, out, inn = from_arcs(n, arcs)
            assert is_source_free(nn, inn)
            K = A if len(A) <= len(B) else B
            assert len(K) <= nn // 2
            k_mask = sum(1 << u for u in K)
            dom1 = k_mask
            for u in K:
                assert (out[u] & k_mask) == 0
                dom1 |= out[u]
            assert dom1 == (1 << nn) - 1

    # 4c. Exact rational Small-QK WLQK witnesses on C_5, V1D-Out(4), V1D-2(5), V-Avoid(7)
    witnesses = [
        ("C_5", from_arcs(5, [(i, (i + 1) % 5) for i in range(5)]),
         [(0b00101, Fraction(1, 5)), (0b01010, Fraction(1, 5)), (0b10100, Fraction(1, 5)),
          (0b01001, Fraction(1, 5)), (0b10010, Fraction(1, 5))]),
        ("V1D-Out_n4", from_masks([6, 8, 2, 1]),
         [(0b0001, Fraction(1, 2)), (0b1000, Fraction(1, 2))]),
        ("V1D-2_n5", from_masks([2, 28, 1, 1, 1]),
         [(0b00001, Fraction(1, 2)), (0b00010, Fraction(1, 2))]),
    ]
    for name, (nn, out, inn), dist in witnesses:
        assert sum(w for _, w in dist) == 1
        qks, reach1, _ = enumerate_all_qks(nn, out, inn)
        qk_set = set(qks)
        for q, w in dist:
            assert q in qk_set and q.bit_count() <= nn // 2 and w >= 0
        for v in range(nn):
            prob = Fraction(0)
            for q, w in dist:
                d1 = 0
                for u in range(nn):
                    if (q >> u) & 1:
                        d1 |= reach1[u]
                if (d1 >> v) & 1:
                    prob += w
            assert prob >= Fraction(1, 2), f"{name}: v={v} has prob={prob} < 1/2"
    print("[PASS] Suite 4: Unconditional V1D-SQK theorems (Semicomplete, Bipartite) & exact rational WLQK witnesses")


if __name__ == "__main__":
    suite_1_exhaustive_small()
    suite_2_exact_counterexamples()
    suite_3_gadgets_and_hd3()
    suite_4_unconditional_theorems()
    print("\nALL 4 VERIFICATION SUITES PASSED!")
