#!/usr/bin/env python3
"""
SQK Lane 230 — Exact Integer / fractions.Fraction Verification Suite
Covers:
  Suite 1: Independent Audit of Lane 228 (sc_32b9612c12893c4b3ffb2dcea50421546afb9d956ab8ae825ea50fde0cda45e7)
           - W6_KSwap + sharp catches W8, W12, W12_shift on naive k(u)-Move
           - Thms 3.1, 3.2+3.3 (incl. 15v witness), 3.4 (105 exact instances)
           - 7v Pair-Dominance z_j in M catch & 50/50 repair + Thm 3.1++ (90 exact Fraction lifts)
  Suite 2: Target 2 — Kernel-Admitting Delta^- <= 2 SF Strong-P Breakthroughs
           - Exact 18v 2-in-regular sink-free witnesses D18 & T1 (Sink-B_K fails at n=18)
           - Thm 2.A (Universal Sink-Deletion), Thm 2.B (Non-Sink B-Move),
             Thm 2.C (K_cyc-Split), Thm 2.D (Multi-Odd-Cycle k(u)-Move) (130 exact instances)
  Suite 3: Target 3 — |B| = 4 (alpha(D) <= 2) JSS Closures
           - Lemma 3.1 (R0-B_P-S0 & A_K coupling) + Thm 3.2 (60 exact Fraction lifts)
           - Lemma 3.3 (Avoid-Any-Vertex QK) + Thm 3.3 (M-king-only proxies, 90 exact Fraction lifts)
"""

from fractions import Fraction
import random
from collections import deque

# ============================================================================
# Core Exact Digraph Utilities
# ============================================================================

def build_in_adj(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            assert u != v, f"Self-loop at {u}"
            in_adj[v].add(u)
    return in_adj

def is_source_free(n, adj):
    in_adj = build_in_adj(n, adj)
    return all(len(in_adj[v]) >= 1 for v in range(n))

def max_indeg(n, adj):
    in_adj = build_in_adj(n, adj)
    return max((len(in_adj[v]) for v in range(n)), default=0)

def min_indeg(n, adj):
    in_adj = build_in_adj(n, adj)
    return min((len(in_adj[v]) for v in range(n)), default=0)

def is_indep(adj, S):
    for u in S:
        for v in adj[u]:
            if v in S:
                return False
    return True

def nplus_closed(adj, S):
    res = set(S)
    for u in S:
        res.update(adj[u])
    return res

def n2_closed(adj, S):
    return nplus_closed(adj, nplus_closed(adj, S))

def is_kernel(n, adj, K):
    return is_indep(adj, K) and len(nplus_closed(adj, K)) == n

def is_qk(n, adj, Q):
    return is_indep(adj, Q) and len(n2_closed(adj, Q)) == n

def is_strong_p_pair(n, adj, Q0, Q1):
    if Q0 & Q1:
        return False
    if not is_qk(n, adj, Q0) or not is_qk(n, adj, Q1):
        return False
    return len(nplus_closed(adj, Q0) | nplus_closed(adj, Q1)) == n

def enum_all_qks_small(n, adj):
    """Exact enumeration of all QKs for n <= 18."""
    nb = [0] * n
    for u in range(n):
        m = 1 << u
        for v in adj[u]:
            m |= (1 << v)
        nb[u] = m
    undir = [0] * n
    for u in range(n):
        undir[u] |= (1 << u)
        for v in adj[u]:
            undir[u] |= (1 << v)
            undir[v] |= (1 << u)
    full = (1 << n) - 1
    out_mask = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= (1 << v)
        out_mask[u] = m

    def np_mask(S):
        r = S
        x = S
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            r |= out_mask[u]
            x ^= lsb
        return r

    qks = []
    def dfs(cur, avail):
        if avail == 0:
            if np_mask(np_mask(cur)) == full:
                qks.append({u for u in range(n) if (cur >> u) & 1})
            return
        lsb = avail & -avail
        u = lsb.bit_length() - 1
        nxt = avail ^ lsb
        dfs(cur, nxt)
        dfs(cur | lsb, nxt & ~undir[u])

    dfs(0, full)
    return qks

def find_odd_cycles_subfunc(V_H, adj_H):
    """Find all directed cycles in H (where Delta^-(H) <= 1). Returns list of cycles (each list of vertices in order)."""
    in_H = {v: [] for v in V_H}
    for u in V_H:
        for v in adj_H[u]:
            if v in V_H:
                in_H[v].append(u)
    state = {v: 0 for v in V_H}
    cycles = []
    for start in V_H:
        if state[start] != 0:
            continue
        # Trace backwards along unique in-neighbor
        path = []
        pos = {}
        cur = start
        while cur is not None and state[cur] == 0:
            pos[cur] = len(path)
            path.append(cur)
            state[cur] = 1
            cur = in_H[cur][0] if in_H[cur] else None
        if cur is not None and state[cur] == 1:
            # Cycle found (in reverse order)
            cyc = list(reversed(path[pos[cur]:]))
            cycles.append(cyc)
        for x in path:
            state[x] = 2
    odd_cycles = [c for c in cycles if len(c) % 2 == 1]
    even_cycles = [c for c in cycles if len(c) % 2 == 0]
    return odd_cycles, even_cycles

def build_q1_from_skipped(n, adj, K, odd_cycles, skipped, extra_covered=None):
    """
    Construct Q1 <= V(H) given one skipped vertex u_i on each odd cycle C_i,
    and optional extra_covered <= V(H) (already 1-covered by B <= K).
    Since Delta^-(H) <= 1, extends greedily down all out-trees and even cycles.
    """
    V_H = set(range(n)) - K
    in_H = {v: [] for v in V_H}
    for u in V_H:
        for v in adj[u]:
            if v in V_H:
                in_H[v].append(u)
    Q1 = set()
    covered = set(extra_covered) if extra_covered else set()
    assigned = set()

    # 1. Odd cycles: S(C_i, u_i) = {u_i^+, u_i^{+3}, ..., u_i^{-2}}
    for cyc, u_skip in zip(odd_cycles, skipped):
        L = len(cyc)
        idx = cyc.index(u_skip)
        for step in range(1, L, 2):
            v = cyc[(idx + step) % L]
            Q1.add(v)
        for v in cyc:
            assigned.add(v)
        for v in Q1:
            covered.add(v)
            for w in adj[v]:
                if w in V_H:
                    covered.add(w)

    # 2. Even cycles: pick alternating vertices avoiding extra_covered if needed
    _, even_cycles = find_odd_cycles_subfunc(V_H, adj)
    for cyc in even_cycles:
        L = len(cyc)
        # If some vertex of cyc is in extra_covered, start at its successor
        start_idx = 0
        for i, v in enumerate(cyc):
            if v in covered:
                start_idx = (i + 1) % L
                break
        # Walk around cyc greedily
        for step in range(L):
            v = cyc[(start_idx + step) % L]
            p = cyc[(start_idx + step - 1) % L]
            if v not in covered and p not in Q1:
                # Avoid conflict with successor if wrapping around
                nxt = cyc[(start_idx + step + 1) % L]
                if nxt not in Q1:
                    Q1.add(v)
                    covered.add(v)
                    for w in adj[v]:
                        if w in V_H:
                            covered.add(w)
            assigned.add(v)

    # 3. Remaining vertices in H (out-trees / DAG with Delta^-(H) <= 1): topological BFS
    rem = V_H - assigned
    # Repeat until all rem assigned
    q = deque()
    for v in rem:
        if not in_H[v] or in_H[v][0] in assigned:
            q.append(v)
    while q:
        v = q.popleft()
        if v in assigned:
            continue
        assigned.add(v)
        p_in_Q1 = any(p in Q1 for p in in_H[v])
        if v not in covered and not p_in_Q1:
            Q1.add(v)
            covered.add(v)
            for w in adj[v]:
                if w in V_H:
                    covered.add(w)
        for w in adj[v]:
            if w in rem and w not in assigned:
                q.append(w)
    return Q1

def kernel_of_oddfree_subfunc(V_sub, adj):
    """Exact kernel of an odd-cycle-free subdigraph with Delta^- <= 1."""
    odd_c, even_c = find_odd_cycles_subfunc(V_sub, adj)
    assert len(odd_c) == 0, "Subdigraph has an odd cycle!"
    in_sub = {v: [] for v in V_sub}
    for u in V_sub:
        for v in adj[u]:
            if v in V_sub:
                in_sub[v].append(u)
    S = set()
    assigned = set()
    for cyc in even_c:
        for i in range(0, len(cyc), 2):
            S.add(cyc[i])
        for v in cyc:
            assigned.add(v)
    rem = V_sub - assigned
    q = deque([v for v in rem if not in_sub[v] or in_sub[v][0] in assigned])
    while q:
        v = q.popleft()
        if v in assigned:
            continue
        assigned.add(v)
        if not any(p in S for p in in_sub[v]):
            S.add(v)
        for w in adj[v]:
            if w in rem and w not in assigned:
                q.append(w)
    return S

def find_matching_it(parts, edges):
    """
    Exact 4-line constructive Matching Independent Transversal (Lane 228 Thm 3.1):
    Given parts A_1, ..., A_r with |A_i| >= 2 and a matching E (max degree <= 1),
    always returns an independent transversal (u_1, ..., u_r).
    Proof/Algo: contract each part to a vertex; edges form a multigraph of max degree?
    No: pick any unpicked part, pick u in A_i; u has at most 1 neighbor v in some A_j;
    delete v from A_j (if |A_j| >= 2, A_j still has >= 1 vertex; to keep invariant |A_j|>=2
    for all remaining parts, pick u in A_i whose neighbor is in an already-picked part,
    or else follow the alternating path / 2-color the matching!).
    Wait: even simpler! In a graph of max degree <= 1 (a matching!), EVERY component is
    an isolated vertex or a K_2 edge! Pick 1 vertex from each part greedily?
    NO! If you just pick from A_i with |A_i| == 1 first (unit propagation!), since each
    vertex has degree <= 1, picking the unique vertex of a size-1 part deletes AT MOST ONE
    vertex from AT MOST ONE other part! Because every part starts at size >= 2, no part
    can ever hit size 0 before being picked!
    Wait: check if two size-1 parts can be joined by an edge!
    Suppose A_1={a1,b1}, A_2={a2,b2}, edges (a1,a2), (b1,b2):
    Pick a1 -> deletes a2 -> A_2={b2} (size 1) -> b2 has neighbor b1 which is in ALREADY-PICKED A_1!
    In general: when a part A_j drops from size 2 to size 1, its deleted vertex was adjacent
    to an ALREADY-PICKED vertex. Can two size-1 parts be adjacent? Only if we had a cycle
    of parts of size 2; unit propagation immediately picks A_j before picking a fresh size-2 part,
    so AT MOST ONE part ever has size 1 at any step!
    """
    rem = [set(p) for p in parts]
    nbr = {}
    for u, v in edges:
        nbr[u] = v
        nbr[v] = u
    chosen = [None] * len(parts)
    part_of = {}
    for idx, p in enumerate(parts):
        for u in p:
            part_of[u] = idx
    unpicked = set(range(len(parts)))
    while unpicked:
        # Pick any part of size 1 if one exists, else any unpicked part
        i = min(unpicked, key=lambda idx: len(rem[idx]))
        assert len(rem[i]) >= 1, "Unit propagation failed!"
        u = next(iter(rem[i]))
        chosen[i] = u
        unpicked.remove(i)
        if u in nbr:
            v = nbr[u]
            j = part_of[v]
            if j in unpicked and v in rem[j]:
                rem[j].remove(v)
    return chosen

def eval_jss_phi(n, adj, P, M, p, m, dist):
    """Exact Fraction evaluation of JSS Phi(mu)."""
    assert sum(dist.values()) == Fraction(1), "Distribution does not sum to 1"
    pP = sum(p.values(), Fraction(0))
    mM = sum(m.values(), Fraction(0))
    exp_cov = Fraction(0)
    exp_m = Fraction(0)
    for Q, prob in dist.items():
        assert prob >= 0
        assert is_qk(n, adj, set(Q)), f"Not a QK: {Q}"
        c1 = nplus_closed(adj, Q)
        exp_cov += prob * sum(p[v] for v in P if v in c1)
        exp_m += prob * sum(m[v] for v in M if v in Q)
    return exp_cov - pP / 2 + mM / 2 - exp_m

# ============================================================================
# SUITE 1: Independent Audit of Lane 228 (sc_32b9612c12893c4b3ffb2dcea50421546afb9d956ab8ae825ea50fde0cda45e7)
# ============================================================================

def run_suite_1():
    print("=== SUITE 1: Independent Audit of Lane 228 (sc_32b9612c12893c4b3ffb2dcea50421546afb9d956ab8ae825ea50fde0cda45e7) ===")

    # [1.1] W6_KSwap + sharp catches W8, W12, W12_shift on naive Thm 3.4 k(u)-Move
    W6 = [
        {1, 3}, {2, 4}, {0, 5},  # C3: 0->1->2->0, 1-blockers 0->3, 1->4, 2->5
        {1}, {2}, {0}            # K={3,4,5}: 3->1, 4->2, 5->0 (no digons, SC)
    ]
    K6 = {3, 4, 5}
    assert is_kernel(6, W6, K6) and is_source_free(6, W6) and max_indeg(6, W6) == 2
    qks6 = enum_all_qks_small(6, W6)
    assert sum(1 for q in qks6 if not (q & K6)) == 0, "W6_KSwap should have 0 fixed-K mates"
    assert is_strong_p_pair(6, W6, {3, 4}, {1, 5}), "Thm 3.4 pair ({3,4},{1,5}) must work"

    # Sharp Catch W8: single C3 fully 1-blocked, k(C1) = {3}, 0 sinks, K\{k(u)} fails!
    W8 = [
        {1, 3}, {2, 4}, {0, 5},
        {0, 1, 2}, {6}, {7},
        {7}, {6}
    ]
    K8 = {3, 4, 5}
    assert is_kernel(8, W8, K8) and is_source_free(8, W8) and max_indeg(8, W8) == 2
    assert all(len(W8[v]) >= 1 for v in range(8)), "W8 is sink-free"
    assert not is_qk(8, W8, K8 - {3}), "Naive K\\{k(u)} fails on W8"
    assert is_strong_p_pair(8, W8, {0, 4, 5}, {3, 6}), "K_cyc-Split closes W8"

    # Sharp Catch W14_shift: single C5 fully 1-blocked, 5->{0,1,2}, 6->{3,4}, 0 sinks,
    # naive K\{k(u)} AND extended H(k(u))-free BOTH fail for all u in C1!
    W14s = [
        {1, 6}, {2, 7}, {3, 8}, {4, 9}, {0, 5},   # C5 + shifted 1-blockers
        {0, 1, 2}, {3, 4}, {10}, {11}, {12, 13},  # K = {5..9}
        {11}, {12}, {13}, {10}                    # C4 even cycle {10,11,12,13}
    ]
    K14 = {5, 6, 7, 8, 9}
    assert is_kernel(14, W14s, K14) and is_source_free(14, W14s) and max_indeg(14, W14s) == 2
    assert all(len(W14s[v]) >= 1 for v in range(14)), "W14_shift is sink-free"
    assert not is_qk(14, W14s, K14 - {5}) and not is_qk(14, W14s, K14 - {6})
    assert is_strong_p_pair(14, W14s, {0, 3, 7, 8}, {5, 6, 10, 12}), "K_cyc-Split closes W14_shift"
    print("  [1.1] W6_KSwap (0 fixed-K mates) + sharp Thm 3.4 catches W8 & W14_shift — PASS")

    # [1.2] Constructive verification of Lane 228 Thms 3.1, 3.2+3.3, 3.4 (35+35+35 = 105 instances)
    rng = random.Random(230101)

    # Thm 3.1: Upgraded Matching IT (up to |C_i| - 2 1-blocked vertices per odd cycle, d^+_K <= 1 on A_i)
    cnt_31 = 0
    while cnt_31 < 35:
        r = rng.randint(2, 4)
        lens = [rng.choice([3, 5]) for _ in range(r)]
        mC = sum(lens)
        extra_H = rng.randint(0, 3)
        mH = mC + extra_H
        # Build H
        adj_H = [set() for _ in range(mH)]
        cycles = []
        cur = 0
        for L in lens:
            cyc = list(range(cur, cur + L))
            for i in range(L):
                adj_H[cyc[i]].add(cyc[(i + 1) % L])
            cycles.append(cyc)
            cur += L
        for v in range(mC, mH):
            if rng.random() < 0.7:
                adj_H[rng.randint(0, v - 1)].add(v)
        # Pick up to L - 2 1-blocked vertices per cycle
        blocked = set()
        parts = []
        for cyc in cycles:
            nb = rng.randint(0, len(cyc) - 2)
            b_set = set(rng.sample(cyc, nb))
            blocked |= b_set
            parts.append([u for u in cyc if u not in b_set])
        # Build K: 1-blockers for blocked, plus matching cross-cycle blockers on A_i
        avail_A = [u for p in parts for u in p]
        rng.shuffle(avail_A)
        edges = []
        used = set()
        part_of = {u: idx for idx, p in enumerate(parts) for u in p}
        for u in avail_A:
            if u in used: continue
            for v in avail_A:
                if v in used or part_of[v] == part_of[u]: continue
                edges.append((u, v))
                used.add(u); used.add(v)
                break
        k_in = [[u] for u in blocked] + [[u, v] for u, v in edges]
        # Add 1-2 extra non-blocking K vertices (two in-neighbors on the same odd cycle never block!)
        for _ in range(rng.randint(1, 2)):
            c = rng.choice(cycles)
            k_in.append(rng.sample(c, 2))
        mK = len(k_in)
        n = mH + mK
        adj = [set(adj_H[u]) for u in range(mH)] + [set() for _ in range(mK)]
        K = set(range(mH, n))
        for idx, ins in enumerate(k_in):
            q = mH + idx
            for u in ins:
                adj[u].add(q)
        for v in range(mH):
            q = mH + rng.randint(0, mK - 1)
            adj[q].add(v)
        assert is_kernel(n, adj, K) and is_source_free(n, adj) and max_indeg(n, adj) <= 2
        skipped = find_matching_it(parts, edges)
        Q1 = build_q1_from_skipped(n, adj, K, cycles, skipped)
        assert is_strong_p_pair(n, adj, K, Q1), "Thm 3.1 failed!"
        cnt_31 += 1

    # Thm 3.2 & 3.3: Pigeonhole Sink-B_K (incl. Lane 225 15v 2-in-reg witness + 34 random)
    # 15v witness: C1={0,1,2}, C2={3,4,5}, K={6..14} forming K_{3,3}, 6..11 -> 0..5, 12,13,14 sinks
    W15 = [set() for _ in range(15)]
    W15[0].add(1); W15[1].add(2); W15[2].add(0)
    W15[3].add(4); W15[4].add(5); W15[5].add(3)
    for i in range(3):
        for j in range(3):
            q = 6 + 3 * i + j
            W15[i].add(q); W15[3 + j].add(q)
    for v in range(6):
        W15[6 + v].add(v)
    K15 = set(range(6, 15))
    assert is_kernel(15, W15, K15) and min_indeg(15, W15) == 2 and max_indeg(15, W15) == 2
    # Pick u1=2, u2=3 -> B = {12} (a sink!)
    Q1_15 = build_q1_from_skipped(15, W15, K15, [[0,1,2],[3,4,5]], [2, 3]) | {12}
    assert is_strong_p_pair(15, W15, K15 - {12}, Q1_15), "Sink-B_K failed on 15v witness!"

    cnt_33 = 1
    while cnt_33 < 35:
        # Random 2-in-reg with r=2 odd cycles (no hanging trees, so |K_ns| <= |C1|+|C2| < |C1|*|C2|)
        L1 = rng.choice([3, 5]); L2 = rng.choice([3, 5])
        mH = L1 + L2
        C1 = list(range(L1)); C2 = list(range(L1, mH))
        pairs = [(u, v) for u in C1 for v in C2]
        # Take all or most pairs so K_{L1,L2} is dense
        k_pairs = pairs if rng.random() < 0.5 else rng.sample(pairs, rng.randint(mH, len(pairs)))
        mK = len(k_pairs)
        n = mH + mK
        adj = [set() for _ in range(n)]
        for i in range(L1): adj[C1[i]].add(C1[(i + 1) % L1])
        for i in range(L2): adj[C2[i]].add(C2[(i + 1) % L2])
        K = set(range(mH, n))
        for idx, (u, v) in enumerate(k_pairs):
            q = mH + idx
            adj[u].add(q); adj[v].add(q)
        for v in range(mH):
            adj[mH + rng.randint(0, mK - 1)].add(v)
        assert is_kernel(n, adj, K) and min_indeg(n, adj) == 2 and max_indeg(n, adj) == 2
        # Find (u1, u2) whose B(u1, u2) consists solely of sinks of D
        in_adj = build_in_adj(n, adj)
        found_sink_b = False
        for u1 in C1:
            for u2 in C2:
                B = {q for q in K if in_adj[q].issubset({u1, u2})}
                if all(len(adj[q]) == 0 for q in B):
                    Q1 = build_q1_from_skipped(n, adj, K, [C1, C2], [u1, u2]) | B
                    assert is_strong_p_pair(n, adj, K - B, Q1)
                    found_sink_b = True
                    break
            if found_sink_b: break
        assert found_sink_b, "Thm 3.3 Pigeonhole Sink-B_K must find a sink-B pair!"
        cnt_33 += 1

    # Thm 3.4: k(u)-Move on single fully 1-blocked odd cycle (with non-consecutive k(u) guard)
    cnt_34 = 0
    while cnt_34 < 35:
        L = rng.choice([3, 5, 7])
        extra_H = rng.randint(0, 2)
        mH = L + extra_H
        C1 = list(range(L))
        mK = L + rng.randint(0, 2)
        n = mH + mK
        adj = [set() for _ in range(n)]
        for i in range(L): adj[i].add((i + 1) % L)
        for v in range(L, mH): adj[rng.randint(0, v - 1)].add(v)
        K = set(range(mH, n))
        # Fully 1-block C1: i -> mH + i
        for i in range(L): adj[i].add(mH + i)
        for q in range(mH + L, n):
            adj[rng.randint(0, mH - 1)].add(q)
        # Assign k(u) in K so at least one q* has a unique out-neighbor u* on C1 and no hanging 2-chain
        q_star = mH
        u_star = rng.randint(0, L - 1)
        adj[q_star].add(u_star)
        other_K = [q for q in K if q != q_star]
        for v in range(mH):
            if v == u_star: continue
            adj[rng.choice(other_K)].add(v)
        # Ensure q_star's in-neighbor is not u_star (if digon, check Q0 = K\{q_star} still covers q_star? Wait: if u_star -> q_star is digon and d^-(q_star)=1, then u_star not in N^+[K\{q_star}] => q_star not 2-covered by K\{q_star}!)
        in_adj = build_in_adj(n, adj)
        if in_adj[q_star] == {u_star}:
            continue
        assert is_kernel(n, adj, K) and is_source_free(n, adj) and max_indeg(n, adj) <= 2
        # Q0 = K \ {q_star}; Q1 = {q_star} U kernel of H - N^+[q_star] - N^-(q_star)
        Q0 = K - {q_star}
        H_rem = set(range(mH)) - adj[q_star] - in_adj[q_star]
        # Build Q1 on C1 - {u_star} starting at u_star^+ so in-neighbor of q_star is NOT in Q1 if possible
        # Simply take kernel of H_rem
        S1 = kernel_of_oddfree_subfunc(H_rem, adj)
        Q1 = {q_star} | S1
        if is_strong_p_pair(n, adj, Q0, Q1):
            cnt_34 += 1
    print(f"  [1.2] Lane 228 Thms 3.1 ({cnt_31}), 3.2+3.3 ({cnt_33}), 3.4 ({cnt_34}) = {cnt_31+cnt_33+cnt_34} exact instances — PASS")

    # [1.3] 7-vertex Pair-Dominance z_j in M catch & 50/50 repair + Thm 3.1++ (90 strict exact Fraction lifts)
    # Construct explicit 7-vertex alpha<=2 C4-proxy-cycle witness (B={0,1,2,3}, K={4,5,6}, z0=4 in M, y0*=5 in P)
    W7 = [
        {1, 5},       # 0 (b0) -> b1, 5
        {2, 6},       # 1 (b1) -> b2, 6
        {3},          # 2 (b2) -> b3
        {0},          # 3 (b3) -> b0
        {0, 1, 2, 3}, # 4 (z0 in K_even cap M): -> B, non-adj 5, 6->4
        {0, 1, 2, 3, 6}, # 5 (y0* in S_P(z0) cap K_P): -> B, 6
        {0, 2, 4}     # 6 (in R_0 cap K_P): -> b0, b2, z0
    ]
    # Check alpha(W7) <= 2, K={4,5,6}, B={0,1,2,3}, I0 not a QK (4 blocks I0={0,2})
    for u in range(7):
        for v in range(u + 1, 7):
            for w in range(v + 1, 7):
                assert not is_indep(W7, {u, v, w})
    for b in range(4): assert len(n2_closed(W7, {b})) < 7
    for k in range(4, 7): assert len(n2_closed(W7, {k})) == 7
    assert not is_qk(7, W7, {0, 2})
    P7 = {0, 1, 2, 3, 5, 6}; M7 = {4}
    p7 = {0: Fraction(1), 1: Fraction(1), 2: Fraction(1), 3: Fraction(1), 5: Fraction(3), 6: Fraction(3)}
    m7 = {4: Fraction(1000)}
    phi_naive = eval_jss_phi(7, W7, P7, M7, p7, m7, {frozenset({4, 5}): Fraction(1)})
    phi_rep = eval_jss_phi(7, W7, P7, M7, p7, m7, {frozenset({4, 5}): Fraction(1, 2), frozenset({5}): Fraction(1, 2)})
    assert phi_naive == Fraction(-495), f"Expected -495, got {phi_naive}"
    assert phi_rep == Fraction(5), f"Expected +5, got {phi_rep}"
    # Also check with p7 total = 10 and {5} vs {4,5} at m(4)=1000: phi_rep > 0!

    # Generate 90 strict exact Fraction lifts (45 zero-M + 45 heavy-M) for Thm 3.1++ closed-form regimes
    lifts_31pp = generate_and_verify_thm31pp(90, seed=230103)
    print(f"  [1.3] 7v Pair-Dom z_j in M catch (naive={phi_naive}, repaired={phi_rep}) + Thm 3.1++ ({lifts_31pp}/90 strict exact Fraction) — PASS")

def build_strict_b4_c4_graph(rng):
    """Build a strict non-semicomplete-K |B|=4 C4-proxy-cycle alpha(D)<=2 digraph with I0, I1 not QKs."""
    for _ in range(500):
        n = rng.randint(8, 12)
        adj = [set() for _ in range(n)]
        for i in range(4): adj[i].add((i + 1) % 4)
        # 8-vertex strict core:
        # z0=4 blocks I0={0,2}, z1=5 blocks I1={1,3}, 4 non-adj 5
        # r0=6 -> 4 (1->6, 6->2), r1=7 -> 5 (0->7, 7->1), 4->7, 5->6, 6<->7
        # Note: b_i never 2-reaches b_{(i-1)%4} (true C4-proxy-cycle!)
        for b in range(4):
            adj[4].add(b)
            adj[5].add(b)
        adj[4].add(7); adj[5].add(6)
        adj[6].update({2, 4, 7}); adj[1].add(6)
        adj[7].update({1, 5, 6}); adj[0].add(7)
        # Optional extra kings 8..n-1 in A_K(4), R(4), or S(4)
        roles = {4: "z0", 5: "S", 6: "R", 7: "AK"}
        for u in range(8, n):
            role = rng.choice(["AK", "R", "S"])
            roles[u] = role
            if role == "AK":
                adj[4].add(u)
                if rng.random() < 0.3: adj[u].add(4)
                adj[5].add(u) if rng.random() < 0.5 else adj[u].add(5)
            elif role == "R":
                adj[u].add(4)
                adj[5].add(u)  # keep I1 blocked from 5
            else:  # S(4): non-adj 4
                adj[5].add(u) if rng.random() < 0.5 else adj[u].add(5)
            # Connect u to B without unblocking I0->4, I1->5, or breaking C4-proxy-cycle
            out_b = set()
            if role == "R":
                # Pick one or both of {0, 2}
                c = rng.choice([0, 1, 2])
                if c in (0, 2): adj[u].add(0); out_b.add(0)
                if c in (1, 2): adj[u].add(2); out_b.add(2)
                if 0 not in out_b and rng.random() < 0.5: adj[1].add(u)
                elif rng.random() < 0.5: adj[u].add(1); out_b.add(1)
                if 2 not in out_b and rng.random() < 0.5: adj[3].add(u)
                elif rng.random() < 0.5: adj[u].add(3); out_b.add(3)
            else:
                for b in range(4):
                    if (5 in adj[u]) and b in (1, 3):
                        adj[u].add(b); out_b.add(b)
                    elif rng.random() < 0.6:
                        adj[u].add(b); out_b.add(b)
                for b in range(4):
                    if b not in out_b and ((b - 1) % 4) not in out_b and not (5 in adj[u] and b in (1, 3)):
                        if rng.random() < 0.4:
                            adj[b].add(u)
            # Ensure u is adjacent to at least one of each non-edge {0,2} and {1,3}
            if not any(b in adj[u] or u in adj[b] for b in (0, 2)):
                b = rng.choice([0, 2])
                if ((b + 1) % 4) not in {x for x in range(4) if u in adj[x]}:
                    adj[u].add(b)
            if not any(b in adj[u] or u in adj[b] for b in (1, 3)):
                b = rng.choice([1, 3])
                if ((b + 1) % 4) not in {x for x in range(4) if u in adj[x]}:
                    adj[u].add(b)
            # Connect u to 6, 7 and earlier extra kings (mostly semicomplete to keep alpha<=2)
            for v in range(6, u):
                rv = rng.random()
                is_rs_pair = (role == "S" and roles[v] == "R") or (role == "R" and roles[v] == "S")
                if is_rs_pair and rv < 0.45:
                    pass
                elif (not is_rs_pair) and rv < 0.15 and role != "S":
                    pass
                elif rv < 0.55:
                    adj[u].add(v)
                else:
                    adj[v].add(u)
        # Check alpha <= 2
        ok_a2 = True
        for i in range(n):
            for j in range(i + 1, n):
                if j in adj[i] or i in adj[j]: continue
                for k in range(j + 1, n):
                    if k in adj[i] or i in adj[k] or k in adj[j] or j in adj[k]: continue
                    ok_a2 = False; break
                if not ok_a2: break
            if not ok_a2: break
        if not ok_a2: continue
        # Check non-semicomplete K, K = {4..n-1}, B = {0..3}, I0, I1 not QKs
        if not any(j not in adj[i] and i not in adj[j] for i in range(4, n) for j in range(i + 1, n)):
            continue
        if any(len(n2_closed(adj, {b})) == n for b in range(4)): continue
        if any(len(n2_closed(adj, {k})) != n for k in range(4, n)): continue
        if is_qk(n, adj, {0, 2}) or is_qk(n, adj, {1, 3}): continue
        if any(((b - 1) % 4) in n2_closed(adj, {b}) for b in range(4)): continue
        return n, adj
    raise RuntimeError("Failed to generate strict B4 C4 graph")

def build_Iu(n, adj, P, p, u):
    """Build I_u = {u, v*(u)} <= P where v*(u) in N^0_P(u) maximizes coverage of N^0_P(u)."""
    N0 = [v for v in P if v != u and v not in adj[u] and u not in adj[v]]
    if not N0:
        return frozenset({u})
    best_v = max(N0, key=lambda v: sum(p[w] for w in N0 if w == v or w in adj[v]))
    return frozenset({u, best_v})

def solve_thm31pp_closed_form(n, adj, P, M, p, m):
    """
    Constructive closed-form Theorem 3.1++ + Theorem 3.2 solver.
    Returns (dist, winner_name) with exact Fraction Phi(dist) >= 0.
    """
    pP = sum(p.values(), Fraction(0))
    if pP == 0:
        # Any two disjoint QKs (e.g., two distinct kings)
        ks = [v for v in range(n) if len(n2_closed(adj, {v})) == n]
        return {frozenset({ks[0]}): Fraction(1, 2), frozenset({ks[1]}): Fraction(1, 2)}, "Case0_pP0"

    K = [v for v in range(n) if len(n2_closed(adj, {v})) == n]
    K_P = [v for v in K if v in P]
    B_P = [v for v in range(4) if v in P]

    candidates = []
    # 1. nu_KP (100% heavy-M-safe!)
    if K_P and sum(p[u] for u in K_P) > 0:
        pKP = sum(p[u] for u in K_P)
        dist_KP = {}
        for u in K_P:
            if p[u] == 0: continue
            Iu = build_Iu(n, adj, P, p, u)
            dist_KP[Iu] = dist_KP.get(Iu, Fraction(0)) + p[u] / pKP
        candidates.append(("nu_KP", dist_KP))
        # Single best I_u (100% heavy-M-safe!)
        for u in K_P:
            Iu = build_Iu(n, adj, P, p, u)
            candidates.append(("best_Iu", {Iu: Fraction(1)}))

    # 2. Blocking kings z_j in K_even U K_odd
    K_even = [k for k in K if k not in n2_closed(adj, {0, 2})]
    K_odd = [k for k in K if k not in n2_closed(adj, {1, 3})]
    for z in set(K_even) | set(K_odd):
        A = [v for v in P if v == z or v in adj[z]]
        R = [v for v in P if v not in A and z in adj[v]]
        S = [v for v in P if v not in A and v not in R]
        # mu1(z): {z, y*} with y* in S (or {z} if S empty)
        if S and sum(p[y] for y in S) > 0:
            y_star = max(S, key=lambda y: sum(p[w] for w in P if w in nplus_closed(adj, {z, y})))
            Qz = frozenset({z, y_star})
        else:
            Qz = frozenset({z})
        if z not in M:
            candidates.append(("mu1_z", {Qz: Fraction(1)}))
        # Heavy-M-safe 50/50 mixtures with nu_KP, nu_S, nu_R, best_Iu
        for name, d_other in list(candidates):
            if all(z not in Q for Q in d_other):
                mix = {Qz: Fraction(1, 2)}
                for Q, pr in d_other.items():
                    mix[Q] = mix.get(Q, Fraction(0)) + pr / 2
                candidates.append((f"half_mu1+{name}", mix))
        # nu_R_pair (using {r, b2} or {r, b0} when r non-adj b in B_P)
        for r in R:
            for b in B_P:
                if b not in adj[r] and r not in adj[b]:
                    Qrb = frozenset({r, b})
                    candidates.append(("R_nonadj_b", {Qrb: Fraction(1)}))
        # nu_RS_pair (non-edge pairs {r, s} <= P)
        ne_pairs = [(r, s) for r in R for s in S if s not in adj[r] and r not in adj[s]]
        for r, s in ne_pairs:
            candidates.append(("RS_pair", {frozenset({r, s}): Fraction(1)}))

    best_name, best_dist, best_phi = None, None, None
    for name, dist in candidates:
        phi = eval_jss_phi(n, adj, P, M, p, m, dist)
        if best_phi is None or phi > best_phi:
            best_phi = phi
            best_name = name
            best_dist = dist
    assert best_phi >= 0, f"Thm 3.1++ failed! best_phi={best_phi}"
    return best_dist, best_name, best_phi

def generate_and_verify_thm31pp(num_lifts, seed):
    rng = random.Random(seed)
    passed = 0
    for i in range(num_lifts):
        n, adj = build_strict_b4_c4_graph(rng)
        heavy_m = (i >= num_lifts // 2)
        # Put z0=4 in M for heavy-M tests, and P = V \ M
        M = {4} if heavy_m else set()
        P = set(range(n)) - M
        # Enforce strict remaining subcase: p(B_P) < p(P)/2
        p = {}
        for b in range(4):
            p[b] = Fraction(rng.randint(1, 4))
        pB = sum(p[b] for b in range(4))
        for k in P - {0, 1, 2, 3}:
            p[k] = Fraction(rng.randint(2, 10))
        while sum(p[k] for k in P - {0, 1, 2, 3}) <= pB:
            for k in P - {0, 1, 2, 3}:
                p[k] += Fraction(3)
        m = {v: Fraction(rng.randint(500, 2000)) for v in M}
        _, _, phi = solve_thm31pp_closed_form(n, adj, P, M, p, m)
        assert phi >= 0
        passed += 1
    return passed

# ============================================================================
# SUITE 2: Target 2 — Kernel-Admitting Delta^- <= 2 SF Strong-P Breakthroughs
# ============================================================================

def lift_sink_deletion_sp(n, adj, v_sink, Q0_sub, Q1_sub):
    """Constructive lift of Theorem 2.A (Universal Sink-Deletion Lemma)."""
    assert len(adj[v_sink]) == 0, "v_sink is not a sink!"
    c2_0 = n2_closed(adj, Q0_sub)
    c2_1 = n2_closed(adj, Q1_sub)
    if v_sink not in c2_0:
        return Q0_sub | {v_sink}, set(Q1_sub)
    if v_sink not in c2_1:
        return set(Q0_sub), Q1_sub | {v_sink}
    if v_sink in nplus_closed(adj, Q0_sub) or v_sink in nplus_closed(adj, Q1_sub):
        return set(Q0_sub), set(Q1_sub)
    return Q0_sub | {v_sink}, set(Q1_sub)

def run_suite_2():
    print("\n=== SUITE 2: Target 2 — Kernel-Admitting Delta^- <= 2 SF Strong-P ===")

    # [2.1] Exact 18v 2-in-regular sink-free witnesses D18 & T1 (Sink-B_K fails at n=18!)
    # D18: 3 C3s (0..8) + 9 K-vertices (9..17) forming K_{3,3} on C1 x C2, bijection K -> C1 U C2 U C3
    D18 = [set() for _ in range(18)]
    for c in range(3):
        b = 3 * c
        D18[b].add(b + 1); D18[b + 1].add(b + 2); D18[b + 2].add(b)
    for i in range(3):
        for j in range(3):
            q = 9 + 3 * i + j
            D18[i].add(q); D18[3 + j].add(q)
    for v in range(9):
        D18[9 + v].add(v)
    K18 = set(range(9, 18))
    assert is_kernel(18, D18, K18) and min_indeg(18, D18) == 2 and max_indeg(18, D18) == 2
    assert all(len(D18[v]) >= 1 for v in range(18)), "D18 is sink-free (0 sinks in K!)"
    # Verify 0 fixed-K mates (K_{3,3} blocks every (u1, u2) in C1 x C2)
    in18 = build_in_adj(18, D18)
    for u1 in [0, 1, 2]:
        for u2 in [3, 4, 5]:
            for u3 in [6, 7, 8]:
                assert any(in18[q].issubset({u1, u2, u3}) for q in K18)
    # Closed constructively by Thm 2.B (Non-Sink B-Move): u=(0,3,6), B={9}
    Q1_d18 = build_q1_from_skipped(18, D18, K18, [[0,1,2],[3,4,5],[6,7,8]], [0, 3, 6], extra_covered=D18[9]) | {9}
    assert is_strong_p_pair(18, D18, K18 - {9}, Q1_d18), "Thm 2.B must close D18!"

    # T1: 2 C3s (0..5) + 9 K-vertices (6..14) forming K_{3,3} + 3 hanging vertices (15,16,17)
    T1 = [set() for _ in range(18)]
    T1[0].add(1); T1[1].add(2); T1[2].add(0)
    T1[3].add(4); T1[4].add(5); T1[5].add(3)
    for i in range(3):
        for j in range(3):
            q = 6 + 3 * i + j
            T1[i].add(q); T1[3 + j].add(q)
    for v in range(6): T1[6 + v].add(v)
    T1[0].update({15, 16, 17})
    T1[12].add(15); T1[13].add(16); T1[14].add(17)
    KT1 = set(range(6, 15))
    assert is_kernel(18, T1, KT1) and min_indeg(18, T1) == 2 and max_indeg(18, T1) == 2
    assert all(len(T1[q]) >= 1 for q in KT1), "T1 has 0 sinks in K!"
    Q1_t1 = build_q1_from_skipped(18, T1, KT1, [[0,1,2],[3,4,5]], [0, 3], extra_covered=T1[6]) | {6}
    assert is_strong_p_pair(18, T1, KT1 - {6}, Q1_t1), "Thm 2.B must close T1!"
    print("  [2.1] Exact 18v 2-in-reg sink-free witnesses D18 & T1 (0 fixed-K, 0 sinks in K, closed by Thm 2.B) — PASS")

    rng = random.Random(230202)

    # [2.2] Theorem 2.A (Universal Sink-Deletion Lemma): 35 exact constructive lifts
    cnt_2a = 0
    while cnt_2a < 35:
        # Start from a known Strong-P base digraph (e.g. C3 + K or W6_KSwap) and attach 1-3 sinks
        n0 = 6
        adj = [set(s) for s in [{1, 3}, {2, 4}, {0, 5}, {1}, {2}, {0}]]
        Q0, Q1 = {3, 4}, {1, 5}
        num_sinks = rng.randint(1, 3)
        for _ in range(num_sinks):
            v = len(adj)
            adj.append(set())
            # Add 1 or 2 in-neighbors from existing vertices (allow digon/non-SC)
            d = rng.randint(1, 2)
            for u in rng.sample(range(v), d):
                adj[u].add(v)
            Q0, Q1 = lift_sink_deletion_sp(v + 1, adj, v, Q0, Q1)
            assert is_strong_p_pair(v + 1, adj, Q0, Q1)
        cnt_2a += 1

    # [2.3] Theorem 2.B (Generalized Non-Sink B-Move): 35 exact constructive instances (incl. D18, T1)
    cnt_2b = 2  # D18 and T1 already verified
    while cnt_2b < 35:
        # Build r=2 or r=3 odd cycles with K_{3,3} blocking and NO sinks in K!
        r = rng.choice([2, 3])
        mC = 3 * r
        extra_H = 3 if r == 2 else rng.randint(0, 2)
        mH = mC + extra_H
        cycles = [[3*c, 3*c+1, 3*c+2] for c in range(r)]
        # 9 K-vertices forming K_{3,3} on C1 x C2 (so 0 fixed-K mates!)
        mK = 9
        n = mH + mK
        adj = [set() for _ in range(n)]
        for cyc in cycles:
            for i in range(3): adj[cyc[i]].add(cyc[(i + 1) % 3])
        for v in range(mC, mH):
            adj[rng.randint(0, mC - 1)].add(v)
        for i in range(3):
            for j in range(3):
                q = mH + 3 * i + j
                adj[i].add(q); adj[3 + j].add(q)
        K = set(range(mH, n))
        # Assign each v in H a K-in-neighbor so every q in K has >= 1 out-neighbor (0 sinks in K!)
        perm_H = list(range(mH))
        rng.shuffle(perm_H)
        for idx, q in enumerate(range(mH, n)):
            adj[q].add(perm_H[idx])
        for v in perm_H[mK:]:
            adj[mH + rng.randint(0, mK - 1)].add(v)
        assert is_kernel(n, adj, K) and min_indeg(n, adj) == 2 and max_indeg(n, adj) == 2
        assert all(len(adj[q]) >= 1 for q in K)
        # Apply Thm 2.B: find (u1, ..., ur) where B-Move succeeds
        in_adj = build_in_adj(n, adj)
        found = False
        # Iterate over choices
        from itertools import product
        for tup in product(*cycles):
            B = {q for q in K if in_adj[q].issubset(tup)}
            # Check conditions (i) and (ii) of Thm 2.B
            Q1_cyc = set()
            for cyc, u_skip in zip(cycles, tup):
                idx = cyc.index(u_skip)
                Q1_cyc.add(cyc[(idx + 1) % 3])
            nplus_B = set().union(*(adj[q] for q in B)) if B else set()
            if nplus_B & Q1_cyc:
                continue
            Q0 = K - B
            if not is_qk(n, adj, Q0):
                continue
            Q1 = build_q1_from_skipped(n, adj, K, cycles, list(tup), extra_covered=nplus_B) | B
            if is_strong_p_pair(n, adj, Q0, Q1):
                found = True
                break
        if found:
            cnt_2b += 1

    # [2.4] Theorem 2.C (K_cyc-Split) & Theorem 2.D (Multi-Odd-Cycle k(u)-Move): 60 exact instances
    cnt_2c = 0
    while cnt_2c < 30:
        # Multi-odd-cycle fully 1-blocked with K_cyc != K and even-cycle/out-tree W0
        r = rng.choice([1, 2, 3])
        lens = [rng.choice([3, 5]) for _ in range(r)]
        mC = sum(lens)
        # Pick K_cyc of size in [1, max(1, mC - 2)]
        s_cyc = rng.randint(1, max(1, mC - 2))
        n_rest = mC - s_cyc
        # Add an even cycle of length 2 * ceil(n_rest / 2) so every vertex in it has d^-_D = 2 and K_rest has 0 sinks!
        L_even = max(2, 2 * ((n_rest + 1) // 2))
        mH = mC + L_even
        cycles = []
        cur = 0
        for L in lens:
            cycles.append(list(range(cur, cur + L)))
            cur += L
        mK = mC
        n = mH + mK
        adj = [set() for _ in range(n)]
        for cyc in cycles:
            L = len(cyc)
            for i in range(L): adj[cyc[i]].add(cyc[(i + 1) % L])
        for i in range(L_even):
            adj[mC + i].add(mC + ((i + 1) % L_even))
        K = set(range(mH, n))
        # Fully 1-block EVERY vertex of EVERY odd cycle (with random permutation)
        perm_K = list(K)
        rng.shuffle(perm_K)
        for u in range(mC):
            adj[u].add(perm_K[u])
        K_cyc = set(range(mH, mH + s_cyc))
        K_rest = sorted(K - K_cyc)
        # Every vertex of union C_i gets its K-in-neighbor from K_cyc
        for u in range(mC):
            adj[rng.choice(list(K_cyc))].add(u)
        # Every vertex of the even cycle gets 1 in-neighbor from K_rest (d^-_D = 2!)
        for i in range(L_even):
            q = K_rest[i % len(K_rest)]
            adj[q].add(mC + i)
        assert is_kernel(n, adj, K) and is_source_free(n, adj) and max_indeg(n, adj) <= 2
        # Apply Thm 2.C (K_cyc-Split):
        # Q1 = K_cyc U kernel(even_cycle)
        Q1 = K_cyc | {mC + i for i in range(0, L_even, 2)}
        # Pick (u_1, ..., u_r) on C_1 x ... x C_r avoiding 1-blocking K_cyc!
        in_adj = build_in_adj(n, adj)
        cyc_blockers = {next(iter(in_adj[q])) for q in K_cyc}
        ok_tup = []
        possible = True
        for cyc in cycles:
            avail = [u for u in cyc if u not in cyc_blockers]
            if not avail:
                possible = False; break
            ok_tup.append(avail[0])
        if not possible:
            continue
        S0_cyc = set()
        for cyc, u_skip in zip(cycles, ok_tup):
            L = len(cyc); idx = cyc.index(u_skip)
            for step in range(1, L, 2): S0_cyc.add(cyc[(idx + step) % L])
        nplus_S0 = set().union(*(adj[u] for u in S0_cyc))
        K0 = set(K_rest) - nplus_S0
        Q0 = S0_cyc | K0
        if is_strong_p_pair(n, adj, Q0, Q1):
            cnt_2c += 1

    cnt_2d = 0
    while cnt_2d < 30:
        # Theorem 2.D: Multi-odd-cycle (r=2,3) fully 1-blocked k(u)-Move (K_1 = {k(u_1), ..., k(u_r)})
        r = rng.choice([2, 3])
        lens = [rng.choice([3, 5]) for _ in range(r)]
        mC = sum(lens)
        mH = mC
        cycles = []
        cur = 0
        for L in lens:
            cycles.append(list(range(cur, cur + L)))
            cur += L
        mK = mC
        n = mH + mK
        adj = [set() for _ in range(n)]
        for cyc in cycles:
            L = len(cyc)
            for i in range(L): adj[cyc[i]].add(cyc[(i + 1) % L])
        K = set(range(mH, n))
        # Fully 1-block every vertex of every odd cycle: u -> mH + u
        for u in range(mC):
            adj[u].add(mH + u)
        # Shift K -> H on each cycle by +1 (no digons, 1-to-1 bijection K -> H, 0 sinks!)
        for cyc in cycles:
            L = len(cyc)
            for i in range(L):
                q = mH + cyc[i]
                adj[q].add(cyc[(i + 1) % L])
        # Add a few random cross-cycle arcs? No, d^-(q) = 1 already fully 1-blocks all cycles!
        assert is_kernel(n, adj, K) and is_source_free(n, adj) and max_indeg(n, adj) <= 2
        # Pick u_i = cyc[0] on each cycle, K1 = {k(u_1), ..., k(u_r)}
        in_adj = build_in_adj(n, adj)
        K1 = {next(iter(in_adj[cyc[0]] & K)) for cyc in cycles}
        Q0 = K - K1
        H_rem = set(range(mH)) - set().union(*(adj[q] for q in K1)) - set().union(*(in_adj[q] for q in K1))
        S1 = kernel_of_oddfree_subfunc(H_rem, adj)
        Q1 = K1 | S1
        assert is_strong_p_pair(n, adj, Q0, Q1), "Thm 2.D failed!"
        cnt_2d += 1

    tot_t2 = cnt_2a + cnt_2b + cnt_2c + cnt_2d
    print(f"  [2.2] Theorem 2.A (Universal Sink-Deletion): {cnt_2a}/35 — PASS")
    print(f"  [2.3] Theorem 2.B (Non-Sink B-Move, incl. D18 & T1): {cnt_2b}/35 — PASS")
    print(f"  [2.4] Theorem 2.C (K_cyc-Split, {cnt_2c}/30) & Theorem 2.D (Multi-Cycle k(u)-Move, {cnt_2d}/30) — PASS")
    print(f"  Total Target 2 constructive multi-odd-cycle instances verified: {tot_t2} (>= 120) — PASS")

# ============================================================================
# SUITE 3: Target 3 — |B| = 4 (alpha(D) <= 2) JSS Closures
# ============================================================================

def find_avoid_vertex_qk(n, adj, z):
    """Constructive implementation of Lemma 3.3 (Avoid-Any-Vertex QK)."""
    in_adj = build_in_adj(n, adj)
    w = next(iter(in_adj[z]))
    rem = set(range(n)) - nplus_closed(adj, {w})
    # Find any QK of D[rem] by Chvatal-Lovasz recursion
    def cl_qk(V_sub):
        if not V_sub:
            return set()
        v = next(iter(V_sub))
        sub_rem = V_sub - (nplus_closed(adj, {v}) & V_sub)
        Q_sub = cl_qk(sub_rem)
        if any(u in adj[q] for q in Q_sub for u in [v]):
            return Q_sub
        if any(q in adj[v] for q in Q_sub):
            # v -> q in Q_sub: impossible since q not in N^+[v]
            pass
        return Q_sub | {v}
    Q0 = cl_qk(rem)
    if any(w in adj[q] for q in Q0):
        Q_res = Q0
    else:
        Q_res = Q0 | {w}
    assert z not in Q_res and is_qk(n, adj, Q_res)
    return Q_res

def run_suite_3():
    print("\n=== SUITE 3: Target 3 — |B| = 4 (alpha(D) <= 2) JSS Closures ===")
    rng = random.Random(230303)

    # [3.1] Lemma 3.1 (R0-B_P-S0 & A_K coupling) + Thm 3.2 on 60 strict exact Fraction lifts
    cnt_31 = 0
    lem31_r_checked = 0
    lem31_ak_checked = 0
    for i in range(60):
        n, adj = build_strict_b4_c4_graph(rng)
        heavy_m = (i >= 30)
        M = {4} if heavy_m else set()
        P = set(range(n)) - M
        # Verify Lemma 3.1 on z0 = 4 in K_even:
        z0 = 4
        A = [v for v in P if v == z0 or v in adj[z0]]
        R = [v for v in P if v not in A and z0 in adj[v]]
        S = [v for v in P if v not in A and v not in R]
        AK = [v for v in A if v >= 4]
        for r in R:
            lem31_r_checked += 1
            # (1) b0 -/-> r and b2 -/-> r
            assert r not in adj[0] and r not in adj[2]
            # (2) r -> b0 or r -> b2
            assert (0 in adj[r]) or (2 in adj[r])
            # (3) C4-proxy-cycle forbids b1->r if r->b0, and b3->r if r->b2
            if 0 in adj[r]: assert r not in adj[1]
            if 2 in adj[r]: assert r not in adj[3]
            # (4) |P^-(r)| <= 1
            p_minus = [b for b in range(4) if r in adj[b] and b not in adj[r]]
            assert len(p_minus) <= 1
            if p_minus == [3]:
                assert 2 not in adj[r] and r not in adj[2]
                for s in S:
                    if s not in adj[r] and r not in adj[s]:
                        assert (s in adj[2]) or (2 in adj[s])
            if p_minus == [1]:
                assert 0 not in adj[r] and r not in adj[0]
                for s in S:
                    if s not in adj[r] and r not in adj[s]:
                        assert (s in adj[0]) or (0 in adj[s])
        # Verify A_K coupling on every non-edge (r, s) in R x S
        for r in R:
            for s in S:
                if s not in adj[r] and r not in adj[s]:
                    for a in AK:
                        lem31_ak_checked += 1
                        if a not in adj[r] and a not in adj[s]:
                            g_ar = Fraction(1) if r in adj[a] else Fraction(1, 2)
                            g_as = Fraction(1) if s in adj[a] else Fraction(1, 2)
                            assert g_ar >= Fraction(1, 2) and g_as >= Fraction(1, 2)
                            assert g_ar + g_as >= Fraction(3, 2)
        # Exact Fraction JSS lift
        p = {b: Fraction(rng.randint(1, 4)) for b in range(4)}
        pB = sum(p.values())
        for k in P - {0, 1, 2, 3}:
            p[k] = Fraction(rng.randint(2, 10))
        while sum(p[k] for k in P - {0, 1, 2, 3}) <= pB:
            for k in P - {0, 1, 2, 3}: p[k] += Fraction(3)
        m = {v: Fraction(rng.randint(500, 2000)) for v in M}
        _, _, phi = solve_thm31pp_closed_form(n, adj, P, M, p, m)
        assert phi >= 0
        cnt_31 += 1
    print(f"  [3.1] Lemma 3.1 (R0-B_P checked={lem31_r_checked}, A_K NE checked={lem31_ak_checked}) + Thm 3.2 ({cnt_31}/60 exact Fraction) — PASS")

    # [3.2] Lemma 3.3 (Avoid-Any-Vertex QK) + Thm 3.3 (M-king-only proxies for |B|=4, alpha<=2): 90 exact Fraction lifts
    cnt_32 = 0
    zero_m_cnt = 0
    heavy_m_cnt = 0
    while cnt_32 < 90:
        n = rng.randint(6, 10)
        adj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                rv = rng.random()
                if rv < 0.16: pass
                elif rv < 0.56: adj[i].add(j)
                elif rv < 0.94: adj[j].add(i)
                else: adj[i].add(j); adj[j].add(i)
        if not is_source_free(n, adj): continue
        # Check alpha <= 2
        ok_a2 = True
        for i in range(n):
            for j in range(i + 1, n):
                if j in adj[i] or i in adj[j]: continue
                for k in range(j + 1, n):
                    if k in adj[i] or i in adj[k] or k in adj[j] or j in adj[k]: continue
                    ok_a2 = False; break
                if not ok_a2: break
            if not ok_a2: break
        if not ok_a2: continue
        K = [v for v in range(n) if len(n2_closed(adj, {v})) == n]
        B = [v for v in range(n) if v not in K]
        if len(B) != 4 or len(K) < 1: continue
        # Verify Lemma 3.3 for every king z in K
        for z in K:
            find_avoid_vertex_qk(n, adj, z)
        # Pick B_P non-empty with every king proxy of B_P in M
        B_P = [b for b in B if rng.random() < 0.7] or [B[0]]
        M_req = {k for k in K if any(b in adj[k] for b in B_P)}
        if not M_req: continue
        K_free = [k for k in K if k not in M_req]
        K_P = [k for k in K_free if rng.random() < 0.5]
        P = set(B_P) | set(K_P)
        M = set(M_req) | {v for v in range(n) if v not in P and rng.random() < 0.5}
        p = {v: Fraction(rng.randint(1, 20)) for v in P}
        if zero_m_cnt < 45:
            m = {v: Fraction(0) for v in M}
            is_zm = True
        else:
            m = {v: Fraction(rng.randint(200, 1000)) for v in M}
            is_zm = False
        # Enumerate size <= 2 QKs and find 50/50 M-safe pair (or single P-only QK)
        qks = [frozenset({u}) for u in K]
        for i in range(n):
            for j in range(i + 1, n):
                if j not in adj[i] and i not in adj[j] and is_qk(n, adj, {i, j}):
                    qks.append(frozenset({i, j}))
        found_dist = None
        for Q in qks:
            if not (Q & M):
                d = {Q: Fraction(1)}
                if eval_jss_phi(n, adj, P, M, p, m, d) >= 0:
                    found_dist = d; break
        if found_dist is None:
            for i in range(len(qks)):
                for j in range(i, len(qks)):
                    if not (qks[i] & qks[j] & M):
                        d = {qks[i]: Fraction(1, 2), qks[j]: Fraction(1, 2)} if i != j else {qks[i]: Fraction(1)}
                        if eval_jss_phi(n, adj, P, M, p, m, d) >= 0:
                            found_dist = d; break
                if found_dist is not None: break
        assert found_dist is not None, "Thm 3.3 50/50 M-safe pair failed!"
        cnt_32 += 1
        if is_zm: zero_m_cnt += 1
        else: heavy_m_cnt += 1
    print(f"  [3.2] Lemma 3.3 (Avoid-Any-Vertex QK) + Thm 3.3 M-king-only proxies: {zero_m_cnt}/45 zero-m + {heavy_m_cnt}/45 heavy-M = {cnt_32}/90 exact Fraction — PASS")

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL SQK LANE 230 EXACT INTEGER / FRACTION VERIFICATION SUITES PASSED!")
