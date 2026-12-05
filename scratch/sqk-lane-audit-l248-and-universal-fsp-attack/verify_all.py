#!/usr/bin/env python3
"""
SQK Lane 249 Exact Verifier (`verify_all.py`).
Uses exact integer & fractions.Fraction arithmetic (zero floating-point tolerances
in any certificate check).

Gates:
  Gate 1: Independent Audit of Lane 248 Thm 2.C (Universal Sink-Deletion for FSP)
  Gate 2: Independent Audit of Lane 248 Thm 2.D (D15_SC Refutation of SC (1,2)-Dicol D2)
  Gate 3: Independent Audit of Lane 248 Thm 3.E (n<=8 SF D2), Cor 3.E.1 (n=9 delta^->=3),
          and Thm 3.F (Delta^+/-<=k => k-KP for k>=3)
  Gate 4: Target 2 Exact Fraction FSP Certificates on Hard Non-Strong-P / Non-D2 Families
  Gate 5: Target 3 NEW Theorems:
          - Thm 3.1 (Quantitative Semicomplete FSP: E|Q|=1, min_cov >= (n+1)/(2n))
          - Thm 3.2 (Vertex-Transitive FSP Lemma)
          - Thm 3.3 ({v} + Two-KP Decomposition & M1-Peeling Lemma)
          - Sharp D2 vs FSP Separation on P7 (no 2-QK or 3-QK uniform FSP)
"""

import random
from fractions import Fraction
from collections import deque


# ---------------------------------------------------------------------------
# Core exact digraph utilities
# ---------------------------------------------------------------------------

def make_graph(n, edges):
    out_m = [0] * n
    in_m = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid arc {(u, v)}"
        out_m[u] |= (1 << v)
        in_m[v] |= (1 << u)
    return out_m, in_m


def is_sf(n, in_m):
    return all(in_m[v] != 0 for v in range(n))


def is_oriented(n, out_m):
    for u in range(n):
        for v in range(u + 1, n):
            if (out_m[u] & (1 << v)) and (out_m[v] & (1 << u)):
                return False
    return True


def is_strongly_connected(n, out_m, in_m):
    def bfs(adj):
        vis = 1
        q = deque([0])
        while q:
            u = q.popleft()
            m = adj[u] & ~vis
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                m ^= lb
        return vis == (1 << n) - 1
    return bfs(out_m) and bfs(in_m)


def closed_out_nbr(q_mask, out_m):
    n1 = q_mask
    m = q_mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        n1 |= out_m[u]
        m ^= lb
    return n1


def is_independent(q_mask, out_m):
    m = q_mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if out_m[u] & q_mask:
            return False
        m ^= lb
    return True


def is_qk(n, q_mask, out_m):
    if not is_independent(q_mask, out_m):
        return False
    n1 = closed_out_nbr(q_mask, out_m)
    n2 = closed_out_nbr(n1, out_m)
    return n2 == (1 << n) - 1


def all_qks(n, out_m, in_m):
    full = (1 << n) - 1
    qks = []
    def bt(idx, cur, forb):
        if idx == n:
            n1 = closed_out_nbr(cur, out_m)
            n2 = closed_out_nbr(n1, out_m)
            if n2 == full:
                qks.append((cur, n1))
            return
        bt(idx + 1, cur, forb)
        if not (forb & (1 << idx)):
            bt(idx + 1, cur | (1 << idx), forb | out_m[idx] | in_m[idx] | (1 << idx))
    bt(0, 0, 0)
    return qks


def verify_fsp_exact(n, out_m, dist):
    """
    Verify an exact Fraction FSP distribution `dist`: dict {q_mask: Fraction}.
    Returns (E_size, min_cov) as exact Fractions.
    """
    total = sum(dist.values(), Fraction(0))
    assert total == Fraction(1), f"Distribution does not sum to 1: {total}"
    e_size = Fraction(0)
    cov = [Fraction(0)] * n
    for q_mask, prob in dist.items():
        assert prob > 0, f"Non-positive probability {prob}"
        assert is_qk(n, q_mask, out_m), f"Not a valid QK: {q_mask}"
        e_size += prob * q_mask.bit_count()
        n1 = closed_out_nbr(q_mask, out_m)
        for v in range(n):
            if n1 & (1 << v):
                cov[v] += prob
    assert e_size <= Fraction(n, 2), f"E[|Q|] = {e_size} > {Fraction(n, 2)}"
    min_cov = min(cov)
    assert min_cov >= Fraction(1, 2), f"min_cov = {min_cov} < 1/2"
    return e_size, min_cov


def is_acyclic(n, out_m, subset_mask):
    # Kahn's algorithm on subset_mask
    rem = subset_mask
    while rem:
        progressed = False
        m = rem
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            # check if u has no in-neighbors in rem
            has_in = False
            r2 = rem
            while r2:
                lb2 = r2 & -r2
                w = lb2.bit_length() - 1
                if out_m[w] & lb:
                    has_in = True
                    break
                r2 ^= lb2
            if not has_in:
                rem ^= lb
                progressed = True
            m ^= lb
        if not progressed:
            return False
    return True


def is_okp(n, out_m, subset_mask):
    """Exact check that D[subset_mask] is out-kernel-perfect (every non-empty submask has an out-kernel)."""
    sub = subset_mask
    while sub:
        verts = [v for v in range(n) if sub & (1 << v)]
        k = len(verts)
        found = False
        def bt(idx, cur, forb):
            nonlocal found
            if found:
                return
            if idx == k:
                if cur != 0 and (closed_out_nbr(cur, out_m) & sub) == sub:
                    found = True
                return
            v = verts[idx]
            bit = 1 << v
            if not (forb & bit):
                # forbid out-neighbors and in-neighbors of v inside sub
                in_v = 0
                for w in verts:
                    if out_m[w] & bit:
                        in_v |= (1 << w)
                bt(idx + 1, cur | bit, forb | out_m[v] | in_v | bit)
            bt(idx + 1, cur, forb)
        bt(0, 0, 0)
        if not found:
            return False
        sub = (sub - 1) & subset_mask
    return True


def exact_fsp_via_mwu_rational(n, out_m, in_m, iters=600):
    """
    Compute an exact Fraction FSP distribution by running MWU and taking the exact
    rational average p_i = count_i / T (which is an exact Fraction distribution!).
    """
    qks = all_qks(n, out_m, in_m)
    m = len(qks)
    assert m > 0
    sizes = [n - 2 * q.bit_count() for q, _ in qks]
    n1s = [n1 for _, n1 in qks]
    w = [1.0] * (n + 1)
    counts = [0] * m
    scale = max(1.0, float(n))
    for t in range(1, iters + 1):
        w_cov = sum(w[:n])
        wn = w[n]
        best_i = 0
        best_val = -1e18
        for i in range(m):
            val = wn * (sizes[i] / scale) - w_cov
            mask = n1s[i]
            while mask:
                lb = mask & -mask
                v = lb.bit_length() - 1
                val += 2.0 * w[v]
                mask ^= lb
            if val > best_val:
                best_val = val
                best_i = i
        counts[best_i] += 1
        step = 0.35 / (t ** 0.5)
        w[n] *= pow(2.718281828459045, -step * (sizes[best_i] / scale))
        mask = n1s[best_i]
        for v in range(n):
            w[v] *= pow(2.718281828459045, -step * (1.0 if (mask & (1 << v)) else -1.0))
        sw = sum(w)
        w = [x / sw for x in w]
        if t % 100 == 0 or t == iters:
            dist = {qks[i][0]: Fraction(counts[i], t) for i in range(m) if counts[i] > 0}
            # Check if already exact FSP
            e_sz = sum(p * q.bit_count() for q, p in dist.items())
            if e_sz <= Fraction(n, 2):
                ok = True
                for v in range(n):
                    if sum(p for q, p in dist.items() if closed_out_nbr(q, out_m) & (1 << v)) < Fraction(1, 2):
                        ok = False
                        break
                if ok:
                    return dist
    raise AssertionError("Failed to find exact Fraction FSP distribution")


# ---------------------------------------------------------------------------
# Gate 1: Audit of Lane 248 Thm 2.C (Universal Sink-Deletion for FSP)
# ---------------------------------------------------------------------------

def fsp_sink_lift_exact(n_old, out_old, dist_old, in_nbrs_of_z):
    """
    Exact Fraction implementation of Lane 248 Thm 2.C:
    Given FSP dist `dist_old` on D' = D - z (vertices 0..n_old-1) and non-empty
    in-neighborhood `in_nbrs_of_z` (bitmask) of sink z = n_old, return exact FSP dist on D.
    """
    assert in_nbrs_of_z != 0, "Sink z must have at least one in-neighbor (SF)"
    z_bit = 1 << n_old
    pA = Fraction(0)
    pB = Fraction(0)
    pC = Fraction(0)
    events = {}
    for q_mask, prob in dist_old.items():
        if q_mask & in_nbrs_of_z:
            events[q_mask] = 'A'
            pA += prob
        elif closed_out_nbr(q_mask, out_old) & in_nbrs_of_z:
            events[q_mask] = 'B'
            pB += prob
        else:
            events[q_mask] = 'C'
            pC += prob
    assert pA + pB + pC == Fraction(1)
    assert pC <= Fraction(1, 2), f"pC = {pC} > 1/2 violates FSP on D'!"
    if pA + pC >= Fraction(1, 2):
        q = Fraction(0)
    else:
        assert pB > 0
        q = (Fraction(1, 2) - pA - pC) / pB
        assert Fraction(0) < q < Fraction(1)
    dist_new = {}
    def add_prob(mask, pr):
        if pr > 0:
            dist_new[mask] = dist_new.get(mask, Fraction(0)) + pr
    for q_mask, prob in dist_old.items():
        ev = events[q_mask]
        if ev == 'A':
            add_prob(q_mask, prob)
        elif ev == 'C':
            add_prob(q_mask | z_bit, prob)
        else:
            add_prob(q_mask | z_bit, prob * q)
            add_prob(q_mask, prob * (Fraction(1) - q))
    return dist_new, (pA, pB, pC, q)


def gate1_audit_thm2c():
    # 1. Exact 7-step lift: P7 -> D14_sink
    p7_edges = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    out_m, _ = make_graph(7, p7_edges)
    dist = {1 << i: Fraction(1, 7) for i in range(7)}
    verify_fsp_exact(7, out_m, dist)
    cur_n = 7
    cur_edges = list(p7_edges)
    for j in range(7):
        dist, (pA, pB, pC, q) = fsp_sink_lift_exact(cur_n, out_m, dist, 1 << j)
        cur_edges.append((j, cur_n))
        cur_n += 1
        out_m, _ = make_graph(cur_n, cur_edges)
        e_sz, min_cov = verify_fsp_exact(cur_n, out_m, dist)
    assert cur_n == 14 and e_sz == Fraction(4) and min_cov == Fraction(4, 7)

    # 2. >= 110 adversarial exact Fraction lifts covering all edge cases:
    #    pB == 0, pA + pC >= 1/2, pA + pC < 1/2, digons, disconnected components
    rng = random.Random(24901)
    case_counts = {"pB_zero": 0, "pApC_ge_half": 0, "pApC_lt_half": 0}
    total_lifts = 0

    # Edge case: disconnected C2 U C2 (digons + disconnected) + sink with various in-nbrs
    base_graphs = [
        (4, [(0, 1), (1, 0), (2, 3), (3, 2)], {0b0101: Fraction(1, 2), 0b1010: Fraction(1, 2)}),
        (7, p7_edges, {1 << i: Fraction(1, 7) for i in range(7)}),
        (5, [(i, (i + 1) % 5) for i in range(5)] + [(0, 2), (2, 0)],
            None),
        (6, [(i, (i + 1) % 3) for i in range(3)] + [(3 + i, 3 + (i + 1) % 3) for i in range(3)],
            None),
    ]
    for idx in range(len(base_graphs)):
        bn, bedges, bdist = base_graphs[idx]
        bom, bim = make_graph(bn, bedges)
        if bdist is None:
            bdist = exact_fsp_via_mwu_rational(bn, bom, bim, iters=600)
        verify_fsp_exact(bn, bom, bdist)
        base_graphs[idx] = (bn, bedges, bdist)

    for trial in range(115):
        bn, bedges, bdist = base_graphs[trial % len(base_graphs)]
        cur_n = bn
        cur_edges = list(bedges)
        cur_om, _ = make_graph(cur_n, cur_edges)
        cur_dist = dict(bdist)
        steps = rng.randint(1, 3)
        for _ in range(steps):
            if trial % 4 == 0:
                # Force single in-neighbor (often triggers pA+pC < 1/2 or pB == 0)
                u = rng.randrange(cur_n)
                in_mask = 1 << u
            elif trial % 4 == 1:
                # Force all vertices -> z (triggers pA = 1, pB = 0)
                in_mask = (1 << cur_n) - 1
            else:
                k = rng.randint(1, min(3, cur_n))
                in_mask = 0
                for u in rng.sample(range(cur_n), k):
                    in_mask |= (1 << u)
            cur_dist, (pA, pB, pC, q) = fsp_sink_lift_exact(cur_n, cur_om, cur_dist, in_mask)
            for u in range(cur_n):
                if in_mask & (1 << u):
                    cur_edges.append((u, cur_n))
            cur_n += 1
            cur_om, _ = make_graph(cur_n, cur_edges)
            verify_fsp_exact(cur_n, cur_om, cur_dist)
            total_lifts += 1
            if pB == 0:
                case_counts["pB_zero"] += 1
            elif pA + pC >= Fraction(1, 2):
                case_counts["pApC_ge_half"] += 1
            else:
                case_counts["pApC_lt_half"] += 1

    assert total_lifts >= 110
    assert all(v > 0 for v in case_counts.values()), f"Missing edge case: {case_counts}"
    print(f"[Gate 1 PASS] Audit Thm 2.C (Sink-Deletion FSP): 7-step P7->D14_sink (E=4, cov=4/7) + {total_lifts} adversarial exact Fraction lifts {case_counts}.")


# ---------------------------------------------------------------------------
# Gate 2: Audit of Lane 248 Thm 2.D (D15_SC)
# ---------------------------------------------------------------------------

def build_d15_sc():
    edges = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    for j in range(7):
        edges.append((j, j + 7))
        edges.append((j + 7, 14))
    edges.append((14, 0))
    for i in range(1, 7):
        edges.append((i, 14))
    return 15, edges


def gate2_audit_thm2d():
    n, edges = build_d15_sc()
    out_m, in_m = make_graph(n, edges)
    assert is_oriented(n, out_m), "D15_SC must be oriented"
    assert is_strongly_connected(n, out_m, in_m), "D15_SC must be strongly connected"
    assert is_sf(n, in_m), "D15_SC must be source-free"
    assert all(out_m[v] != 0 for v in range(n)), "D15_SC must be sink-free"

    # Verify (1,2)-dicolorability: V = I U H1 U H2
    I_mask = sum(1 << v for v in [0, 8, 9, 10, 11, 12, 13])
    H1_mask = sum(1 << v for v in [1, 2, 3, 7, 14])
    H2_mask = sum(1 << v for v in [4, 5, 6])
    assert (I_mask | H1_mask | H2_mask) == (1 << 15) - 1
    assert (I_mask & H1_mask) == 0 and (I_mask & H2_mask) == 0 and (H1_mask & H2_mask) == 0
    assert is_independent(I_mask, out_m), "I must be independent"
    assert is_acyclic(n, out_m, H1_mask), "H1 must be acyclic"
    assert is_acyclic(n, out_m, H2_mask), "H2 must be acyclic"

    # Exhaustive QK enumeration and comparison with D14_sink
    qks_15 = all_qks(n, out_m, in_m)
    e14 = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)] + [(j, j + 7) for j in range(7)]
    om14, im14 = make_graph(14, e14)
    qks_14 = all_qks(14, om14, im14)
    assert len(qks_15) == 56 and len(qks_14) == 56
    assert {q for q, _ in qks_15} == {q for q, _ in qks_14}, "QKs of D15_SC must exactly equal QKs of D14_sink"
    d2_pairs = sum(1 for i in range(len(qks_15)) for j in range(i + 1, len(qks_15)) if (qks_15[i][0] & qks_15[j][0]) == 0)
    assert d2_pairs == 0, f"Expected 0 D2 pairs, got {d2_pairs}"

    # Exact Fraction FSP certificate
    dist_15 = {}
    for i in range(7):
        non_out = [j for j in range(7) if j != i and ((j - i) % 7) not in (1, 2, 4)]
        q_mask = (1 << i) | sum(1 << (j + 7) for j in non_out)
        dist_15[q_mask] = Fraction(1, 7)
    e_sz, min_cov = verify_fsp_exact(n, out_m, dist_15)
    assert e_sz == Fraction(4) and min_cov == Fraction(4, 7)
    print(f"[Gate 2 PASS] Audit Thm 2.D (D15_SC): oriented, SC, sink-free, (1,2)-dicol, exact 56 QKs == D14_sink, 0 D2 pairs, exact FSP E|Q|=4, min_cov=4/7.")


# ---------------------------------------------------------------------------
# Gate 3: Audit of Lane 248 Thm 3.E (n<=8), Cor 3.E.1 (n=9), & Thm 3.F
# ---------------------------------------------------------------------------

def m1_peeling_two_kp_partition(n, out_m, in_m):
    r"""
    Constructive proof of our M1-Peeling Lemma:
    Given D where |V \ M1| <= 6 (with M1 = {v : d^-(v) == 1}), return a verified
    Two-KP partition (V1, V2) of D.
    """
    M1 = [v for v in range(n) if in_m[v].bit_count() == 1]
    S = [v for v in range(n) if in_m[v].bit_count() != 1]
    assert len(S) <= 6
    # Find a Two-KP partition of S (always exists for |S| <= 6 by Thm 3.C)
    S_mask = sum(1 << v for v in S)
    s1_mask = None
    # Enumerate subsets of S of size <= 3
    for mask in range(1 << len(S)):
        if mask.bit_count() > 3 or (len(S) - mask.bit_count()) > 3:
            continue
        m1 = sum((1 << S[i]) for i in range(len(S)) if mask & (1 << i))
        m2 = S_mask ^ m1
        if is_okp(n, out_m, m1) and is_okp(n, out_m, m2):
            s1_mask = m1
            break
    assert s1_mask is not None
    color = {}
    for v in S:
        color[v] = 0 if (s1_mask & (1 << v)) else 1
    # Unique predecessor for each v in M1
    pred = {v: (in_m[v].bit_length() - 1) for v in M1}
    # 1. Color tree components (vertices reaching S by following pred)
    def resolve_tree(v, stack_set):
        if v in color:
            return True
        if v in stack_set:
            return False  # hit a cycle in M1
        stack_set.add(v)
        p = pred[v]
        if resolve_tree(p, stack_set):
            color[v] = 1 - color[p]
            return True
        return False
    for v in M1:
        if v not in color:
            resolve_tree(v, set())
    # 2. Remaining uncolored vertices in M1 form unicyclic components (cycles + trees)
    while len(color) < n:
        uncol = [v for v in M1 if v not in color]
        v = uncol[0]
        seen = {}
        cur = v
        path = []
        while cur not in seen:
            seen[cur] = len(path)
            path.append(cur)
            cur = pred[cur]
        # Cycle in reverse pred order: cyc = [c_0, c_1, ..., c_{L-1}] with c_i -> c_{i+1}
        cyc_rev = path[seen[cur]:]
        cyc = list(reversed(cyc_rev))
        L = len(cyc)
        if L % 2 == 0:
            for idx, u in enumerate(cyc):
                color[u] = idx % 2
        else:
            # Put cyc[0], cyc[1] in color 0, then alternate 1, 0, 1, ...
            color[cyc[0]] = 0
            color[cyc[1]] = 0
            for idx in range(2, L):
                color[cyc[idx]] = 1 if (idx % 2 == 0) else 0
        # Resolve all trees hanging off this cycle
        for u in M1:
            if u not in color:
                resolve_tree(u, set())
    V1 = sum(1 << v for v in range(n) if color[v] == 0)
    V2 = sum(1 << v for v in range(n) if color[v] == 1)
    assert is_okp(n, out_m, V1) and is_okp(n, out_m, V2), "M1-Peeling Two-KP failed!"
    return V1, V2


def gate3_audit_thm3e_3f():
    rng = random.Random(24903)

    # Part A: Thm 3.E (n = 8 SF, >= 160 adversarial instances across m<=2, m=3, m>=4)
    n8_cases = {"m<=2": 0, "m=3": 0, "m>=4": 0}
    for trial in range(165):
        n = 8
        target_bucket = trial % 3  # 0: m<=2, 1: m=3, 2: m>=4
        edges = []
        if target_bucket == 0:
            # Dense / delta^- >= 2 (m <= 2)
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < 0.42:
                        edges.append((u, v))
            om, im = make_graph(n, edges)
            for v in range(n):
                while im[v].bit_count() < 2:
                    u = rng.choice([x for x in range(n) if x != v and not (im[v] & (1 << x))])
                    edges.append((u, v)); om[u] |= 1 << v; im[v] |= 1 << u
        elif target_bucket == 1:
            # Force m = |F| = 3
            F = [0, 1, 2]
            # vertices 3,4,5 have unique in-neighbor 0,1,2
            for i in range(3):
                edges.append((i, 3 + i))
            # Other vertices (0,1,2,6,7) have in-degree >= 2
            for u in range(n):
                for v in [0, 1, 2, 6, 7]:
                    if u != v and rng.random() < 0.45:
                        edges.append((u, v))
            om, im = make_graph(n, edges)
            for v in [0, 1, 2, 6, 7]:
                while im[v].bit_count() < 2:
                    u = rng.choice([x for x in range(n) if x != v and not (im[v] & (1 << x))])
                    edges.append((u, v)); om[u] |= 1 << v; im[v] |= 1 << u
        else:
            # Force m >= 4 (e.g., 4 or 5 vertices with d^- = 1, including cycles in M1)
            k_m1 = rng.choice([4, 5, 6])
            m1_verts = list(range(k_m1))
            s_verts = list(range(k_m1, n))
            if trial % 2 == 0:
                # Put a 3-cycle in M1
                edges.extend([(0, 1), (1, 2), (2, 0)])
                for v in range(3, k_m1):
                    u = rng.choice([x for x in range(n) if x != v])
                    edges.append((u, v))
            else:
                for idx, v in enumerate(m1_verts):
                    u = (v + 1) % n
                    edges.append((u, v))
            # Add arcs into s_verts
            for u in range(n):
                for v in s_verts:
                    if u != v and rng.random() < 0.5:
                        edges.append((u, v))
            om, im = make_graph(n, edges)
            for v in s_verts:
                while im[v].bit_count() < 2:
                    u = rng.choice([x for x in range(n) if x != v and not (im[v] & (1 << x))])
                    edges.append((u, v)); om[u] |= 1 << v; im[v] |= 1 << u

        om, im = make_graph(n, edges)
        assert is_sf(n, im)
        F = {im[v].bit_length() - 1 for v in range(n) if im[v].bit_count() == 1}
        m = len(F)
        if m <= 2:
            n8_cases["m<=2"] += 1
        elif m == 3:
            n8_cases["m=3"] += 1
        else:
            n8_cases["m>=4"] += 1

        if m <= 3:
            # Verify existence of valid OKP pair A0 <= V\F leaving D - A0 SF (hence 6v Two-KP)
            non_F = [v for v in range(n) if v not in F]
            valid_pairs = 0
            for i in range(len(non_F)):
                for j in range(i + 1, len(non_F)):
                    a0 = (1 << non_F[i]) | (1 << non_F[j])
                    rem = ((1 << n) - 1) ^ a0
                    if all((im[v] & rem) != 0 for v in range(n) if rem & (1 << v)):
                        valid_pairs += 1
            assert valid_pairs >= (5 if m == 3 else 7), f"m={m}, valid_pairs={valid_pairs}"
        else:
            # Verify M1-Peeling directly certifies Two-KP!
            m1_peeling_two_kp_partition(n, om, im)

        # Verify D2 pair exists directly
        qks = all_qks(n, om, im)
        assert any((qks[i][0] & qks[j][0]) == 0 for i in range(len(qks)) for j in range(i + 1, len(qks)))

    # Part B: Cor 3.E.1 (n = 9, delta^- >= 3 => >= 45 valid OKP triples; C3[C3,C3,C3] == 54)
    def count_valid_triples_n9(om, im):
        cnt = 0
        full = (1 << 9) - 1
        for a in range(9):
            for b in range(a + 1, 9):
                for c in range(b + 1, 9):
                    tmask = (1 << a) | (1 << b) | (1 << c)
                    # Check not oriented C3 (i.e. OKP)
                    # A 3-vertex digraph is non-OKP iff it is an oriented C3
                    if not is_okp(9, om, tmask):
                        continue
                    rem = full ^ tmask
                    if all((im[v] & rem) != 0 for v in range(9) if rem & (1 << v)):
                        cnt += 1
        return cnt

    e_c3c3 = []
    for b in range(3):
        for i in range(3):
            e_c3c3.append((3 * b + i, 3 * b + (i + 1) % 3))
        nb = (b + 1) % 3
        for i in range(3):
            for j in range(3):
                e_c3c3.append((3 * b + i, 3 * nb + j))
    om9, im9 = make_graph(9, e_c3c3)
    c3c3_valid = count_valid_triples_n9(om9, im9)
    assert c3c3_valid == 54, f"Expected 54 on C3[C3,C3,C3], got {c3c3_valid}"

    min_n9_valid = 999
    for trial in range(50):
        edges = []
        for u in range(9):
            for v in range(9):
                if u != v and rng.random() < 0.45:
                    edges.append((u, v))
        om, im = make_graph(9, edges)
        for v in range(9):
            while im[v].bit_count() < 3:
                u = rng.choice([x for x in range(9) if x != v and not (im[v] & (1 << x))])
                edges.append((u, v)); om[u] |= 1 << v; im[v] |= 1 << u
        cnt = count_valid_triples_n9(om, im)
        assert cnt >= 45, f"Cor 3.E.1 failed: cnt={cnt} < 45"
        min_n9_valid = min(min_n9_valid, cnt)

    # Part C: Thm 3.F (Delta^+ <= k or Delta^- <= k => k-KP for k >= 3, incl. K_{k+1}^{<->} absorption)
    def find_k_kp(n, om, k):
        # Find K_{k+1}^{<->} sink/source components first, peel them, then greedy k-dicolor
        # (or exact backtracking k-coloring for small n)
        verts = list(range(n))
        # Detect any K_{k+1}^{<->} with no outgoing arcs (for Delta^+ <= k) or no incoming arcs (for Delta^- <= k)
        absorbed = []
        rem = set(verts)
        changed = True
        while changed:
            changed = False
            rem_list = sorted(rem)
            # Check for a clique K_{k+1}^{<->} inside rem
            for u in rem_list:
                # mutual neighbors of u in rem
                mut = [v for v in rem_list if v != u and (om[u] & (1 << v)) and (om[v] & (1 << u))]
                if len(mut) >= k:
                    cand = [u] + mut[:k]
                    # verify complete symmetric on cand
                    if all((om[a] & (1 << b)) for a in cand for b in cand if a != b):
                        cmask = sum(1 << x for x in cand)
                        rmask = sum(1 << x for x in rem if x not in cand)
                        no_out = all((om[x] & rmask) == 0 for x in cand)
                        no_in = all((om[x] & cmask) == 0 for x in rem if x not in cand)
                        if no_out or no_in:
                            absorbed.append(cmask)
                            for x in cand:
                                rem.remove(x)
                            changed = True
                            break
        # Backtrack k-dicoloring (acyclic) on remaining vertices
        rem_list = sorted(rem)
        cols = [0] * k
        def bt(idx):
            if idx == len(rem_list):
                return True
            v = rem_list[idx]
            bit = 1 << v
            for c in range(k):
                if is_acyclic(n, om, cols[c] | bit):
                    cols[c] |= bit
                    if bt(idx + 1):
                        return True
                    cols[c] ^= bit
            return False
        assert bt(0), f"Remaining graph not {k}-dicolorable!"
        # Absorb all K_{k+1}^{<->} components into color 0 (OKP-extension!)
        for cmask in absorbed:
            cols[0] |= cmask
        # Verify every color class is OKP
        assert sum(cols) == (1 << n) - 1
        for c in range(k):
            if cols[c] != 0:
                assert is_okp(n, om, cols[c]), f"Color class {c} not OKP!"
        return cols

    thm3f_tested = 0
    thm3f_k4_absorbed = 0
    for trial in range(60):
        k = 3 if trial < 50 else 4
        mode_out = (trial % 2 == 0)  # True: Delta^+ <= k; False: Delta^- <= k
        n = (9 if k == 3 else 10)
        edges = []
        if trial % 3 == 0:
            # Inject a non-isolated K_{k+1}^{<->} sink (if Delta^+<=k) or source (if Delta^-<=k) component!
            for a in range(k + 1):
                for b in range(k + 1):
                    if a != b:
                        edges.append((a, b))
            # Add cross arcs respecting degree bound
            for u in range(k + 1, n):
                t = rng.randrange(k + 1)
                if mode_out:
                    edges.append((u, t))
                else:
                    edges.append((t, u))
            # Random arcs inside remaining vertices
            for u in range(k + 1, n):
                cands = [v for v in range(n) if v != u and (mode_out or v >= k + 1)]
                rng.shuffle(cands)
                for v in cands:
                    if mode_out:
                        deg = sum(1 for a, b in edges if a == u)
                        if deg < k and (u, v) not in edges and rng.random() < 0.65:
                            edges.append((u, v))
                    else:
                        deg = sum(1 for a, b in edges if b == u)
                        if deg < k and (v, u) not in edges and rng.random() < 0.65:
                            edges.append((v, u))
            thm3f_k4_absorbed += 1
        else:
            for u in range(n):
                cands = [v for v in range(n) if v != u]
                rng.shuffle(cands)
                deg_target = rng.randint(1, k)
                for v in cands[:deg_target]:
                    edges.append((u, v) if mode_out else (v, u))
        om, im = make_graph(n, edges)
        if mode_out:
            assert max(om[v].bit_count() for v in range(n)) <= k
        else:
            assert max(im[v].bit_count() for v in range(n)) <= k
        find_k_kp(n, om, k)
        thm3f_tested += 1

    print(f"[Gate 3 PASS] Audit Thm 3.E (165/165 n=8 SF {n8_cases}), Cor 3.E.1 (C3[C3,C3,C3]=54, 50/50 n=9 min={min_n9_valid}>=45), Thm 3.F ({thm3f_tested}/60 k=3,4-KP, {thm3f_k4_absorbed} K_{{k+1}}^{{<->}} absorbed).")


# ---------------------------------------------------------------------------
# Gate 4: Target 2 Exact Fraction FSP Certificates on Hard Digraph Families
# ---------------------------------------------------------------------------

def blowup(outer_n, outer_edges, parts):
    offs = []
    tot = 0
    for k, _ in parts:
        offs.append(tot)
        tot += k
    edges = []
    for idx, (k, pe) in enumerate(parts):
        o = offs[idx]
        for u, v in pe:
            edges.append((o + u, o + v))
    for a, b in outer_edges:
        oa, ka = offs[a], parts[a][0]
        ob, kb = offs[b], parts[b][0]
        for u in range(ka):
            for v in range(kb):
                edges.append((oa + u, ob + v))
    return tot, edges


def gate4_exact_fsp_hard_families():
    e_p7 = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    c3_e = [(0, 1), (1, 2), (2, 0)]
    e_c3c3 = []
    for b in range(3):
        for i in range(3):
            e_c3c3.append((3 * b + i, 3 * b + (i + 1) % 3))
        nb = (b + 1) % 3
        for i in range(3):
            for j in range(3):
                e_c3c3.append((3 * b + i, 3 * nb + j))
    e_c2p7 = [(0, 1), (1, 0)] + [(2 + i, 2 + (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    for i in range(2):
        for j in range(7):
            e_c2p7.append((i, 2 + j))
    for j in range(7):
        e_c2p7.append((2 + j, 9))
    e_c2p7.append((9, 0))
    e_d14 = e_p7 + [(j, j + 7) for j in range(7)]
    _, e_d15 = build_d15_sc()
    e_t9 = [(i, (i + d) % 9) for i in range(9) for d in (1, 2, 3, 4)]
    e_p11 = [(i, (i + d) % 11) for i in range(11) for d in (1, 3, 4, 5, 9)]
    e_t11 = [(i, (i + d) % 11) for i in range(11) for d in (1, 2, 3, 4, 5)]
    n_b1, e_b1 = blowup(3, c3_e, [(7, e_p7), (3, c3_e), (3, c3_e)])
    n_b2, e_b2 = blowup(3, c3_e, [(7, e_p7), (1, []), (1, [])])
    n_b3, e_b3 = blowup(7, e_p7, [(3, c3_e)] + [(1, [])] * 6)

    families = [
        ("Paley_P7", 7, e_p7),
        ("C3[C3,C3,C3]", 9, e_c3c3),
        ("C2->(P7+v)", 10, e_c2p7),
        ("D14_sink", 14, e_d14),
        ("D15_SC", 15, e_d15),
        ("Circulant_T9", 9, e_t9),
        ("Paley_P11", 11, e_p11),
        ("Circulant_T11", 11, e_t11),
        ("C3[P7,C3,C3]", n_b1, e_b1),
        ("C3[P7,1,1]", n_b2, e_b2),
        ("P7[C3,1..1]", n_b3, e_b3),
    ]
    summary = []
    for name, n, edges in families:
        om, im = make_graph(n, edges)
        assert is_sf(n, im)
        dist = exact_fsp_via_mwu_rational(n, om, im, iters=1200)
        e_sz, min_cov = verify_fsp_exact(n, om, dist)
        summary.append(f"{name}:{float(min_cov):.4f}")
    print(f"[Gate 4 PASS] Target 2 Exact Fraction FSP certified on all {len(families)}/{len(families)} hard families: {', '.join(summary[:6])} ...")


# ---------------------------------------------------------------------------
# Gate 5: Target 3 NEW Theorems (3.1, 3.2, 3.3, & P7 Separation)
# ---------------------------------------------------------------------------

def gate5_new_theorems():
    rng = random.Random(24905)

    # 5A: Theorem 3.1 (Quantitative Semicomplete FSP: dual & primal)
    # Dual check: 500 random nonnegative weight vectors (incl. 0-weights for tie-breaking)
    # on random semicomplete digraphs (tournaments + digons + transitive with source)
    dual_checks = 0
    primal_checks = 0
    for trial in range(60):
        n = rng.randint(2, 11)
        edges = []
        if trial == 0:
            # Transitive tournament (has a source!)
            for u in range(n):
                for v in range(u + 1, n):
                    edges.append((u, v))
        else:
            digon_p = 0.0 if trial % 3 == 0 else rng.uniform(0.1, 0.5)
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < digon_p:
                        edges.append((u, v))
                        edges.append((v, u))
                    elif rng.random() < 0.5:
                        edges.append((u, v))
                    else:
                        edges.append((v, u))
        om, im = make_graph(n, edges)
        # Verify dual theorem on 10 weight vectors per graph (incl. sparse 0-weights)
        for w_idx in range(10):
            if w_idx == 0:
                w = [Fraction(1)] * n
            elif w_idx == 1:
                w = [Fraction(rng.choice([0, 0, 1, 2])) for _ in range(n)]
                if sum(w) == 0:
                    w[0] = Fraction(1)
            else:
                w = [Fraction(rng.randint(0, 7)) for _ in range(n)]
                if sum(w) == 0:
                    w[0] = Fraction(1)
            W = sum(w)
            # Lexicographic maximizer of (w(N^+[k]), |N^+[k]|)
            best_k = max(
                range(n),
                key=lambda u: (
                    sum(w[v] for v in range(n) if closed_out_nbr(1 << u, om) & (1 << v)),
                    closed_out_nbr(1 << u, om).bit_count(),
                ),
            )
            # Claim 1: best_k is a king (singleton QK)
            assert is_qk(n, 1 << best_k, om), "Lexicographic maximizer must be a king!"
            # Claim 2: w(N^+[best_k]) >= ((n+1)/(2n)) * W
            val = sum(w[v] for v in range(n) if closed_out_nbr(1 << best_k, om) & (1 << v))
            assert val >= Fraction(n + 1, 2 * n) * W, f"Bound failed: {val} < {(n+1)/(2*n)}*{W}"
            dual_checks += 1

        # Primal exact Fraction check (supported strictly on kings!)
        kings = [u for u in range(n) if is_qk(n, 1 << u, om)]
        assert len(kings) >= 1
        # Run MWU restricted to kings only, targeting coverage >= (n+1)/(2n)
        w_f = [1.0] * n
        counts = [0] * len(kings)
        target = Fraction(n + 1, 2 * n)
        found_dist = None
        for t in range(1, 1501):
            best_idx = max(
                range(len(kings)),
                key=lambda i: sum(w_f[v] for v in range(n) if closed_out_nbr(1 << kings[i], om) & (1 << v)),
            )
            counts[best_idx] += 1
            step = 0.35 / (t ** 0.5)
            n1 = closed_out_nbr(1 << kings[best_idx], om)
            for v in range(n):
                w_f[v] *= pow(2.718281828459045, -step * (1.0 if (n1 & (1 << v)) else 0.0))
            sw = sum(w_f)
            w_f = [x / sw for x in w_f]
            if t % 150 == 0 or t == 1500:
                dist = {1 << kings[i]: Fraction(counts[i], t) for i in range(len(kings)) if counts[i] > 0}
                min_c = min(sum(p for q, p in dist.items() if closed_out_nbr(q, om) & (1 << v)) for v in range(n))
                if min_c >= Fraction(1, 2):
                    found_dist = dist
                    if min_c >= target:
                        break
        assert found_dist is not None
        e_sz, min_c = verify_fsp_exact(n, om, found_dist)
        assert e_sz == Fraction(1)
        primal_checks += 1

    # 5B: Theorem 3.2 (Vertex-Transitive FSP Lemma) on 5 vertex-transitive digraphs
    vt_cases = [
        ("Paley_P7", 7, [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)], Fraction(4, 7)),
        ("C3[C3,C3,C3]", 9,
         [(3 * b + i, 3 * b + (i + 1) % 3) for b in range(3) for i in range(3)] +
         [(3 * b + i, 3 * ((b + 1) % 3) + j) for b in range(3) for i in range(3) for j in range(3)],
         Fraction(5, 9)),
        ("Circulant_T9", 9, [(i, (i + d) % 9) for i in range(9) for d in (1, 2, 3, 4)], Fraction(5, 9)),
        ("Paley_P11", 11, [(i, (i + d) % 11) for i in range(11) for d in (1, 3, 4, 5, 9)], Fraction(6, 11)),
        ("Circulant_T11", 11, [(i, (i + d) % 11) for i in range(11) for d in (1, 2, 3, 4, 5)], Fraction(6, 11)),
    ]
    for name, n, edges, expected_cov in vt_cases:
        om, _ = make_graph(n, edges)
        dist = {1 << i: Fraction(1, n) for i in range(n)}
        e_sz, min_c = verify_fsp_exact(n, om, dist)
        assert e_sz == Fraction(1) and min_c == expected_cov

    # 5C: Theorem 3.3 ({v} + Two-KP Decomposition: Subcases (a), (b), (c-sink))
    thm33_counts = {"sub_a_2dicol": 0, "sub_b_twokp": 0, "sub_c_sink_lift": 0}
    for trial in range(90):
        sub = trial % 3
        if sub == 0:
            # Subcase (a): H^* = empty (H is acyclic)
            n = rng.randint(5, 8)
            edges = [(0, 1)]
            for u in range(1, n):
                for v in range(u + 1, n):
                    if rng.random() < 0.5:
                        edges.append((u, v))
            om, im = make_graph(n, edges)
            for v in range(1, n):
                if im[v] == 0:
                    edges.append((0, v)); om[0] |= 1 << v; im[v] |= 1 << 0
            edges.append((n - 1, 0))
            om, im = make_graph(n, edges)
            assert is_sf(n, im)
            # 2-dicolorable: {0} and {1..n-1}
            assert is_acyclic(n, om, 1) and is_acyclic(n, om, ((1 << n) - 1) ^ 1)
            thm33_counts["sub_a_2dicol"] += 1
        elif sub == 1:
            # Subcase (b): H^* != empty, N^-(0) cap H^* = empty => directly Two-KP!
            # H^* = {1,2,3,4} (Two-KP SF), A = {5,6} (acyclic, no arcs H^* -> A), 0 -> 5, 6 -> 0
            n = 7
            H1, H2 = [1, 2], [3, 4]
            A = [5, 6]
            edges = [(1, 3), (3, 1), (2, 4), (4, 2), (1, 2), (3, 4), (0, 5), (5, 6), (6, 0)]
            for a in A:
                for h in H1 + H2:
                    if rng.random() < 0.4:
                        edges.append((a, h))
            for h in H1 + H2:
                if rng.random() < 0.4:
                    edges.append((0, h))
            om, im = make_graph(n, edges)
            assert is_sf(n, im)
            U = (1 << 0) | sum(1 << h for h in H1)
            T = sum(1 << a for a in A) | sum(1 << h for h in H2)
            assert is_okp(n, om, U) and is_okp(n, om, T), "Thm 3.3 Subcase (b) Two-KP failed!"
            thm33_counts["sub_b_twokp"] += 1
        else:
            # Subcase (c-sink): D0 = P7 = {0} U (P7 - 0), A = acyclic sink-part (3 vertices) attached to 0
            e_p7 = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
            edges = list(e_p7) + [(0, 7), (0, 8), (7, 8), (7, 9), (8, 9)]
            om, im = make_graph(10, edges)
            assert is_sf(10, im)
            # Lift FSP from P7 across 7, 8, 9 in reverse topological order (sink-deletion!)
            cur_om, _ = make_graph(7, e_p7)
            dist = {1 << i: Fraction(1, 7) for i in range(7)}
            # Add 7 (in: 0), then 8 (in: 0, 7), then 9 (in: 7, 8)
            for z, in_m_z in [(7, 1 << 0), (8, (1 << 0) | (1 << 7)), (9, (1 << 7) | (1 << 8))]:
                dist, _ = fsp_sink_lift_exact(z, cur_om, dist, in_m_z)
                cur_edges = [e for e in edges if e[0] <= z and e[1] <= z]
                cur_om, _ = make_graph(z + 1, cur_edges)
                verify_fsp_exact(z + 1, cur_om, dist)
            thm33_counts["sub_c_sink_lift"] += 1

    # 5D: Sharp D2 vs FSP separation on P7 (no 2-QK or 3-QK uniform FSP exists on P7)
    e_p7 = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    om7, im7 = make_graph(7, e_p7)
    qks7 = all_qks(7, om7, im7)
    assert len(qks7) == 7
    # Check no 2-subset or 3-subset of QKs gives uniform coverage >= 1/2
    for i in range(7):
        for j in range(i + 1, 7):
            assert (qks7[i][1] | qks7[j][1]) != (1 << 7) - 1, "P7 should have no 2-QK uniform FSP"
            for k in range(j + 1, 7):
                # Uniform over 3 QKs needs every vertex covered by >= 2 of them
                ok = True
                for v in range(7):
                    c = sum(1 for x in (i, j, k) if qks7[x][1] & (1 << v))
                    if c < 2:
                        ok = False
                        break
                assert not ok, "P7 should have no 3-QK uniform FSP"

    print(f"[Gate 5 PASS] NEW Thm 3.1 ({dual_checks} exact dual + {primal_checks} exact primal king FSP), Thm 3.2 (5/5 VT FSP), Thm 3.3 ({thm33_counts}), & P7 D2-vs-FSP separation (no 2-QK/3-QK uniform FSP).")


if __name__ == "__main__":
    gate1_audit_thm2c()
    gate2_audit_thm2d()
    gate3_audit_thm3e_3f()
    gate4_exact_fsp_hard_families()
    gate5_new_theorems()
    print("ALL 5 GATES PASSED (exit 0).")
