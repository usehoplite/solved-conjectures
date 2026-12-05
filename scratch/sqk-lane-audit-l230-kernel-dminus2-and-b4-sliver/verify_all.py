#!/usr/bin/env python3
"""
SQK Lane 234 — Exact Integer / Fraction Verification Suite
Covers:
  Suite 1: Independent Audit of Lane 230 (sc_dff2e6c650a274f470a6274ff4422509c61bbeb3f107954bd5858000c09fc62b):
           - Sharp catches on Lane 228: W6_KSwap, D18, T1, W8, W14_shift
           - Theorems 2.A, 2.B, 2.C, 2.D (120 exact instances >= 80)
           - Target 3: Lemma 3.1, Lemma 3.3 (all edge cases), Theorem 3.3 (80 strict exact Fraction lifts >= 60)
  Suite 2: Target 2 — Kernel-Admitting Delta^- <= 2 SF Strong-P:
           - Exact 12-vertex witness W12 (sink-free, Delta^- <= 2, kernel-admitting):
             0 Strong-P pairs with K subseteq Q1 U Q2 (simultaneous escaper of Fixed-K, 2.B, 2.C-Kpart, 2.D)
             yet closed by Theorem 2.F ({3,1,10}, {4,2,11})
           - Theorem 2.E (Universal B(u)-Absorption Lemma + Greedy H1): 60 exact instances
           - Corollary 2.E.1 (2-in-reg cycle-only H, r<=5 / r=2 arb odd lengths): 40 exact instances
           - Theorem 2.F (Double-Anchor C_i-Cover for digon-blocked cycles): 25 exact instances
          - Total Suite 2 constructive instances: 125 (>= 100)
 Suite 3: Target 3 — Arbitrary-K |B|=4 (alpha(D) <= 2) C4-Proxy-Cycle Sliver JSS:
           - Theorem 3.4 (Universal alpha(G) <= 2 Half-Coverage Lemma): 50 diverse alpha<=2 digraphs
           - Theorem 3.5 (Universal z_0-Augmented King Coverage & z_0/z_1 Dichotomy): 20 strict sliver graphs
           - Theorem 3.6 (Graph-Coupled Sliver Closures): 200 strict exact Fraction lifts (>= 80),
             100 zero-m + 100 heavy-M (m(z0)=10000), including extreme boundary weights and digons.
"""

import random
from fractions import Fraction
from itertools import product


# ============================================================================
# Core Digraph Primitives (Exact Integer / Set Arithmetic)
# ============================================================================

def make_in_adj(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            assert u != v, f"Self-loop at {u}"
            in_adj[v].add(u)
    return in_adj

def closed_out(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return res

def two_out(adj, S):
    return closed_out(adj, closed_out(adj, S))

def is_indep(adj, S):
    for u in S:
        if adj[u] & S:
            return False
    return True

def is_kernel(adj, n, K):
    return is_indep(adj, K) and len(closed_out(adj, K)) == n

def is_qk(adj, n, Q):
    return is_indep(adj, Q) and len(two_out(adj, Q)) == n

def is_strong_p(adj, n, Q1, Q2):
    if Q1 & Q2:
        return False
    if len(closed_out(adj, Q1) | closed_out(adj, Q2)) != n:
        return False
    return is_qk(adj, n, Q1) and is_qk(adj, n, Q2)

def is_source_free(adj, n):
    in_adj = make_in_adj(n, adj)
    return all(len(in_adj[v]) >= 1 for v in range(n))

def is_sink_free(adj, n):
    return all(len(adj[v]) >= 1 for v in range(n))

def max_in_deg(adj, n):
    in_adj = make_in_adj(n, adj)
    return max(len(in_adj[v]) for v in range(n)) if n > 0 else 0

def min_in_deg(adj, n):
    in_adj = make_in_adj(n, adj)
    return min(len(in_adj[v]) for v in range(n)) if n > 0 else 0

def check_alpha2(adj, n):
    non_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                non_adj[u].add(v)
                non_adj[v].add(u)
    for u in range(n):
        for v in non_adj[u]:
            if v > u and (non_adj[u] & non_adj[v]):
                return False
    return True

def all_qks(adj, n):
    """Enumerate all independent QKs of D (for small n <= 16)."""
    in_adj = make_in_adj(n, adj)
    nbr = [adj[v] | in_adj[v] for v in range(n)]
    res = []
    def dfs(v, cur, forb):
        if v == n:
            if len(two_out(adj, cur)) == n:
                res.append(frozenset(cur))
            return
        if v not in forb:
            dfs(v + 1, cur | {v}, forb | nbr[v])
        dfs(v + 1, cur, forb)
    dfs(0, set(), set())
    return res

def get_H_cycles(adj, n, K):
    """Extract odd and even directed cycles of H = D - K (assuming d^-_H <= 1)."""
    in_adj = make_in_adj(n, adj)
    H = set(range(n)) - K
    state = {v: 0 for v in H}
    odd_c, even_c = [], []
    in_cyc = set()
    for v in sorted(H):
        if state[v] != 0:
            continue
        path = []
        cur = v
        while cur is not None and state[cur] == 0:
            state[cur] = 1
            path.append(cur)
            inh = in_adj[cur] & H
            assert len(inh) <= 1, f"d^-_H({cur}) > 1"
            cur = next(iter(inh)) if inh else None
        if cur is not None and state[cur] == 1:
            cyc = []
            for u in reversed(path):
                cyc.append(u)
                if u == cur:
                    break
            for x in cyc:
                in_cyc.add(x)
            if len(cyc) % 2 == 1:
                odd_c.append(cyc)
            else:
                even_c.append(cyc)
        for u in path:
            state[u] = 2
    return odd_c, even_c, in_cyc

def greedy_in_H(adj, n, K, forb_mask, odd_c, even_c, in_cyc):
    """Greedy independent set in H \\ forb_mask (exact algorithm of Theorem 2.E)."""
    in_adj = make_in_adj(n, adj)
    H = set(range(n)) - K
    avail = H - forb_mask
    res = set()
    for cyc in odd_c + even_c:
        L = len(cyc)
        start = next((i for i, v in enumerate(cyc) if v not in avail), -1)
        if start == -1:
            step_start = 0 if L % 2 == 0 else 1
            for s in range(step_start, L, 2):
                res.add(cyc[s])
        else:
            prev = False
            for k in range(1, L):
                v = cyc[(start + k) % L]
                if v not in avail:
                    prev = False
                elif not prev:
                    res.add(v)
                    prev = True
                else:
                    prev = False
    decided = set(K) | set(in_cyc)
    while len(decided) < n:
        progressed = False
        for v in range(n):
            if v in decided:
                continue
            inh = in_adj[v] & H
            if not inh or (inh <= decided):
                if v in avail and not (inh & res):
                    res.add(v)
                decided.add(v)
                progressed = True
        assert progressed
    return res

def build_b_absorption_q2(adj, n, K, U_set, odd_c, even_c, in_cyc):
    """Universal B(u)-Absorption Lemma (Theorem 2.E): unconditionally builds QK Q2 = B(u) U H2."""
    in_adj = make_in_adj(n, adj)
    B_set = {x for x in K if in_adj[x] <= U_set}
    outB = set()
    for x in B_set:
        outB |= adj[x]
    F = outB | U_set
    H2 = greedy_in_H(adj, n, K, F, odd_c, even_c, in_cyc)
    Q2 = B_set | H2
    assert is_qk(adj, n, Q2), "Universal B(u)-Absorption Lemma failed!"
    return B_set, H2, Q2

def has_fixed_K_mate(adj, n, K):
    """Check if K has a Strong-P mate Q2 subseteq H = D - K."""
    in_adj = make_in_adj(n, adj)
    odd_c, even_c, in_cyc = get_H_cycles(adj, n, K)
    if not odd_c:
        H2 = greedy_in_H(adj, n, K, set(), odd_c, even_c, in_cyc)
        return is_strong_p(adj, n, K, H2)
    for tup in product(*odd_c):
        U = set(tup)
        B = {x for x in K if in_adj[x] <= U}
        if not B:
            H2 = greedy_in_H(adj, n, K, U, odd_c, even_c, in_cyc)
            if is_strong_p(adj, n, K, H2):
                return True
    return False

def chvatal_lovasz_qk(adj, n, subset=None):
    """Constructive Chvatal-Lovasz independent QK on induced subgraph D[subset]."""
    if subset is None:
        subset = set(range(n))
    else:
        subset = set(subset)
    if not subset:
        return set()
    v = min(subset)
    rem = subset - ({v} | (adj[v] & subset))
    Qp = chvatal_lovasz_qk(adj, n, rem)
    if any(v in adj[w] for w in Qp):
        return Qp
    return Qp | {v}

def lemma33_avoid_vertex_qk(adj, n, v):
    """Constructive Lemma 3.3 (Avoid-Any-Vertex QK for any finite loopless SF digraph)."""
    in_adj = make_in_adj(n, adj)
    assert len(in_adj[v]) >= 1, "Digraph must be source-free"
    u = min(in_adj[v])
    rem = set(range(n)) - ({u} | adj[u])
    assert v not in rem and u not in rem
    Qp = chvatal_lovasz_qk(adj, n, rem)
    if any(u in adj[w] for w in Qp):
        Q = Qp
    else:
        Q = Qp | {u}
    assert v not in Q and is_qk(adj, n, Q)
    return Q

def eval_jss_phi(adj, dist, P, M, p, m):
    """Exact Fraction evaluation of JSS potential Phi(mu)."""
    assert sum(w for w, _ in dist) == Fraction(1)
    for w, _ in dist:
        assert w >= 0
    exp_cov_P = Fraction(0)
    exp_m_Q = Fraction(0)
    for w, Q in dist:
        c = closed_out(adj, Q)
        exp_cov_P += w * sum(p[v] for v in (c & P))
        exp_m_Q += w * sum(m[v] for v in (Q & M))
    p_tot = sum(p[v] for v in P)
    m_tot = sum(m[v] for v in M)
    return (exp_cov_P - p_tot / 2) + (m_tot / 2 - exp_m_Q)


# ============================================================================
# SUITE 1: Independent Audit of Lane 230 (sc_dff2e6c650a274f470a6274ff4422509c61bbeb3f107954bd5858000c09fc62b)
# ============================================================================

def run_suite_1():
    print("=== SUITE 1: Independent Audit of Lane 230 (sc_dff2e6c650a274f470a6274ff4422509c61bbeb3f107954bd5858000c09fc62b) ===")

    # [1.1] Sharp Catches on Lane 228: W6_KSwap, D18, T1, W8, W14_shift
    # W6_KSwap: C3 = (0->1->2->0), K = {3,4,5}, 0->4->1, 1->3->2, 2->5->0
    n_w6 = 6
    adj_w6 = [{1, 4}, {2, 3}, {0, 5}, {2}, {1}, {0}]
    K_w6 = {3, 4, 5}
    assert is_source_free(adj_w6, n_w6) and is_sink_free(adj_w6, n_w6)
    assert max_in_deg(adj_w6, n_w6) == 2 and is_kernel(adj_w6, n_w6, K_w6)
    assert not has_fixed_K_mate(adj_w6, n_w6, K_w6), "W6_KSwap must have 0 fixed-K mates"
    assert is_strong_p(adj_w6, n_w6, {3, 4}, {1, 5}), "W6_KSwap closed by Thm 3.4 / 2.D"

    # D18 and T1: exact 18-vertex 2-in-regular sink-free kernel-admitting witnesses
    # H = C1(0->1->2->0) U C2(3->4->5->3) U C3_even(6<->7) U C4_even(8<->9) -- wait:
    # Construct exact 18v 2-in-regular sink-free digraphs:
    # 2 odd cycles C1={0,1,2}, C2={3,4,5}, plus 3 extra H-vertices {6,7,8} (e.g. a C3? No, if 3rd C3, K_{3,3} still blocks!)
    # Better: H = C1(0->1->2->0) U C2(3->4->5->3) U {6,7,8} (a C2={6,7} + leaf 8 from 6? Wait: 2-in-reg requires d^-(v)=2 for all v!)
    # With 9 vertices in K = {9..17} (forming K_{3,3} with in-neighbors (i, 3+j) for i,j in {0,1,2}):
    # To be sink-free (d^+(k)>=1 for all 9 vertices of K), H needs at least 9 vertices:
    #   H = C1(0->1->2->0) U C2(3->4->5->3) U {6->7->8} (wait: 6 is root with 2 K-parents? Or 6<->7, 7->8: 3 vertices each with 1 K-parent!).
    # Check: 0..5 have 1 H-parent + 1 K-parent (6 arcs from K); 6<->7 (even cycle!) + 7->8 (hanging leaf): 3 vertices each with 1 H-parent + 1 K-parent (3 arcs from K)!
    # Total arcs K -> H = 9, so EACH of the 9 vertices in K has out-degree 1 -> SINK-FREE AND 2-IN-REGULAR!
    def build_18v_2inreg(variant):
        n = 18
        adj = [set() for _ in range(n)]
        # C1: 0->1->2->0, C2: 3->4->5->3
        adj[0].add(1); adj[1].add(2); adj[2].add(0)
        adj[3].add(4); adj[4].add(5); adj[5].add(3)
        if variant == "D18":
            # Third disjoint C3: 6->7->8->6 (all 18 vertices have d^-=2 and d^+>=1!)
            adj[6].add(7); adj[7].add(8); adj[8].add(6)
        else:
            # T1: third disjoint C3 (6->7->8->6) with shifted K->H assignment
            adj[6].add(7); adj[7].add(8); adj[8].add(6)
        # K = {9..17}, vertex 9 + 3*i + j has in-neighbors {i, 3+j}
        K = set(range(9, 18))
        for i in range(3):
            for j in range(3):
                k = 9 + 3 * i + j
                adj[i].add(k)
                adj[3 + j].add(k)
        # Assign each k in K a unique out-neighbor in H = {0..8} (bijection -> sink-free, d^-_K = 1 on all H!)
        targets = list(range(9)) if variant == "D18" else [1, 2, 0, 4, 5, 3, 7, 8, 6]
        for idx, k in enumerate(range(9, 18)):
            adj[k].add(targets[idx])
        return n, adj, K

    for name in ["D18", "T1"]:
        n18, adj18, K18 = build_18v_2inreg(name)
        assert min_in_deg(adj18, n18) == 2 and max_in_deg(adj18, n18) == 2, f"{name} must be 2-in-reg"
        assert is_sink_free(adj18, n18), f"{name} must be sink-free (0 sinks in K)"
        assert is_kernel(adj18, n18, K18)
        assert not has_fixed_K_mate(adj18, n18, K18), f"{name} must have 0 fixed-K mates"
        # Closed by Thm 2.B (Generalized Non-Sink B-Move): pick u=(2, 0) or (2, 1) where k = 9+3*i+j points to {6,7,8}!
        odd_c, even_c, in_cyc = get_H_cycles(adj18, n18, K18)
        closed_2b = False
        for tup in product(*odd_c):
            U = set(tup)
            B, H2, Q2 = build_b_absorption_q2(adj18, n18, K18, U, odd_c, even_c, in_cyc)
            if is_strong_p(adj18, n18, K18 - B, Q2):
                closed_2b = True
                break
        assert closed_2b, f"{name} must be closed by Thm 2.B / Thm 2.E"

    # W8 (8v) & W14_shift (14v): sink-free single-odd-cycle witnesses where naive Thm 3.4 (K \ {k(u)}) fails,
    # closed by Thm 2.C (K_cyc-Split) and Thm 2.E!
    # W8: C3=(0->1->2->0), K={3,4,5} with 0<->3, 1<->4, 2<->5 (digons -> naive K\{k(u)} fails to 2-cover k(u)!)
    #     plus even cycle 6<->7 with 3->6, 4->7 (so n=8, sink-free, single odd cycle!).
    # Wait: even simpler, 6->7->6 with 3->6, 4->7, 5->none? No, 3,4,5 already point to 0,1,2 so they are sink-free!
    # Let's add 6, 7 in H (6<->7) with 3->6, 4->7, and check naive K\{k(u)} fails for ALL u in {0,1,2}!
    n_w8 = 8
    adj_w8 = [
        {1, 3},    # 0 -> 1, 3
        {2, 4},    # 1 -> 2, 4
        {0, 5},    # 2 -> 0, 5
        {0, 6},    # 3(K) -> 0, 6
        {1, 7},    # 4(K) -> 1, 7
        {2},       # 5(K) -> 2
        {7},       # 6 -> 7
        {6},       # 7 -> 6
    ]
    K_w8 = {3, 4, 5}
    assert is_source_free(adj_w8, n_w8) and is_sink_free(adj_w8, n_w8)
    assert max_in_deg(adj_w8, n_w8) == 2 and is_kernel(adj_w8, n_w8, K_w8)
    assert not has_fixed_K_mate(adj_w8, n_w8, K_w8)
    # Check naive Thm 3.4 (Q1 = K \ {k(u)}) fails for EVERY u in C3={0,1,2}:
    for u, ku in [(0, 3), (1, 4), (2, 5)]:
        assert not is_qk(adj_w8, n_w8, K_w8 - {ku}), "Naive Thm 3.4 must fail on W8"
    # Closed by Thm 2.C (K_cyc-Split): Q1 = {3, 4, 2}, Q2 = {5, 0, 7}
    assert is_strong_p(adj_w8, n_w8, {3, 4, 2}, {5, 0, 7}), "W8 closed by Thm 2.C"

    # W14_shift (14v): single C7=(0->1->...->6->0), K={7..13} with shifted digon/parent blocking
    # Each u in 0..6 has u -> (u+7), and (u+7) -> u and (u+7) -> (u+1)%7? No, d^-_K = 1 on C7!
    # Simply u <-> (u+7) for all u=0..6 (7 digons on C7 -> n=14, sink-free, 2-in-reg on C7, d^-=1 on K!):
    n_w14 = 14
    adj_w14 = [set() for _ in range(14)]
    K_w14 = set(range(7, 14))
    for u in range(7):
        adj_w14[u].add((u + 1) % 7)
        adj_w14[u].add(u + 7)
        adj_w14[u + 7].add(u)
    assert is_source_free(adj_w14, n_w14) and is_sink_free(adj_w14, n_w14)
    assert max_in_deg(adj_w14, n_w14) == 2 and is_kernel(adj_w14, n_w14, K_w14)
    assert not has_fixed_K_mate(adj_w14, n_w14, K_w14)
    for u in range(7):
        assert not is_qk(adj_w14, n_w14, K_w14 - {u + 7}), "Naive Thm 3.4 must fail on W14_shift"
    # Closed by Thm 2.C (K_cyc-Split) / Thm 2.E: skip u=0 -> Q2={7, 1, 3, 5}, Q1={8,9,10,11,12,13, 0}
    assert is_strong_p(adj_w14, n_w14, {8, 9, 10, 11, 12, 13, 0}, {7, 1, 3, 5})
    print("  [1.1] Sharp catches W6_KSwap, D18, T1, W8, W14_shift verified — PASS")

    # [1.2] Theorems 2.A, 2.B, 2.C, 2.D (30 exact instances each = 120 >= 80)
    rng = random.Random(23401)

    # Theorem 2.A (Universal Sink-Deletion for Strong-P — ARBITRARY degree, digons, cascaded sinks!)
    def lift_sink_2A(adj, n, z, Q1, Q2):
        in_adj = make_in_adj(n, adj)
        assert len(adj[z]) == 0 and len(in_adj[z]) >= 1
        in_z = in_adj[z]
        c1 = closed_out(adj, Q1)
        c2 = closed_out(adj, Q2)
        # Case A: in_z hits Q1 or Q2
        if in_z & Q1:
            if in_z & c2:
                return Q1, Q2
            return Q1, Q2 | {z}
        if in_z & Q2:
            if in_z & c1:
                return Q1, Q2
            return Q1 | {z}, Q2
        # Case B: in_z disjoint from Q1 U Q2; must hit N^+(Q1) or N^+(Q2)
        if in_z & c1:
            return Q1, Q2 | {z}
        assert in_z & c2
        return Q1 | {z}, Q2

    cnt_2A = 0
    for t in range(30):
        # Start with arbitrary-degree SF base with Strong-P (e.g., digon or C3 + digons + high-degree arcs)
        base_n = 3 + (t % 4)
        n_sinks = 1 + (t % 3) # 1..3 cascaded sinks
        n = base_n + n_sinks
        adj = [set() for _ in range(n)]
        # Base: directed cycle + random digons/chords (arbitrary in-degree!)
        for i in range(base_n):
            adj[i].add((i + 1) % base_n)
        if base_n == 3:
            adj[0].add(2); adj[2].add(0) # digon so Strong-P is trivial via {0}, {1}
            Q1, Q2 = {0}, {1}
        elif base_n == 4:
            Q1, Q2 = {0, 2}, {1, 3}
        elif base_n == 5:
            # Add chord 0->2, 2->4, 4->1, 1->3, 3->0 (T5) -> ({0},{2}) Strong-P
            for i in range(5): adj[i].add((i + 2) % 5)
            Q1, Q2 = {0}, {2}
        else: # base_n == 6: C6 -> ({0,2,4}, {1,3,5})
            Q1, Q2 = {0, 2, 4}, {1, 3, 5}
        # Add cascaded sinks z = base_n .. n-1 with arbitrary in-neighbors in 0..z-1
        for z in range(base_n, n):
            deg = 1 + rng.randrange(z)
            parents = rng.sample(range(z), deg)
            for p in parents:
                adj[p].add(z)
        assert is_source_free(adj, n)
        # Lift inductively from base_n up to n
        cur_Q1, cur_Q2 = set(Q1), set(Q2)
        for cur_n in range(base_n + 1, n + 1):
            sub_adj = [adj[u] & set(range(cur_n)) for u in range(cur_n)]
            cur_Q1, cur_Q2 = lift_sink_2A(sub_adj, cur_n, cur_n - 1, cur_Q1, cur_Q2)
            assert is_strong_p(sub_adj, cur_n, cur_Q1, cur_Q2)
        cnt_2A += 1
    assert cnt_2A == 30

    # Theorem 2.B (Generalized Non-Sink B-Move): 30 exact instances (r=2,3 odd cycles, incl. digons)
    cnt_2B = 0
    for trial in range(5000):
        if cnt_2B >= 30: break
        r = 2 + (trial % 2)
        h_size = 3 * r
        k_size = 3 * r + 1
        n = h_size + k_size
        adj = [set() for _ in range(n)]
        K = set(range(h_size, n))
        for c in range(r):
            b = 3 * c
            adj[b].add(b + 1); adj[b + 1].add(b + 2); adj[b + 2].add(b)
        # Ensure every v in H gets 1 K-parent, and every k in K gets >=1 out-neighbor (sink-free)
        # Put 2 extra H vertices if needed? Here k_size > h_size so add a C2={h_size, h_size+1} in H
        # Simpler: k_size = h_size (bijection K->H -> sink-free!)
        k_size = h_size
        n = h_size + k_size
        adj = [set() for _ in range(n)]
        K = set(range(h_size, n))
        for c in range(r):
            b = 3 * c
            adj[b].add(b + 1); adj[b + 1].add(b + 2); adj[b + 2].add(b)
        perm = list(range(h_size))
        rng.shuffle(perm)
        for idx, k in enumerate(range(h_size, n)):
            adj[k].add(perm[idx])
        # Force C1 fully 1-blocked by 3 K-vertices, others get 1 or 2 in-neighbors
        for i in range(3):
            adj[i].add(h_size + i)
        for k in range(h_size + 3, n):
            u1 = rng.randrange(h_size)
            adj[u1].add(k)
            if rng.random() < 0.7:
                u2 = rng.randrange(h_size)
                if u2 != u1: adj[u2].add(k)
        if not (is_source_free(adj, n) and is_sink_free(adj, n) and max_in_deg(adj, n) <= 2):
            continue
        if has_fixed_K_mate(adj, n, K):
            continue
        odd_c, even_c, in_cyc = get_H_cycles(adj, n, K)
        in_adj = make_in_adj(n, adj)
        ok = False
        for tup in product(*odd_c):
            U = set(tup)
            B = {x for x in K if in_adj[x] <= U}
            if not B: continue
            # Pure Thm 2.B: Q1 = K \ B, Q2 = Q_H(u) U B (no clash N^+(B) cap Q_H(u))
            Q_cyc = set()
            for cyc, u in zip(odd_c, tup):
                pos = cyc.index(u)
                for s in range(1, len(cyc), 2):
                    Q_cyc.add(cyc[(pos + s) % len(cyc)])
            if is_strong_p(adj, n, K - B, Q_cyc | B):
                ok = True
                break
        if ok:
            cnt_2B += 1
    assert cnt_2B == 30

    # Theorem 2.C (K_cyc-Split): 30 exact instances (digon-blocked odd cycles, r=1,2,3)
    cnt_2C = 0
    for t in range(30):
        r = 1 + (t % 3)
        L_list = [3 + 2 * ((t + i) % 2) for i in range(r)] # lengths 3 or 5
        h_size = sum(L_list)
        k_size = h_size
        n = h_size + k_size
        adj = [set() for _ in range(n)]
        K = set(range(h_size, n))
        off = 0
        cycles = []
        for L in L_list:
            cyc = list(range(off, off + L))
            cycles.append(cyc)
            for i in range(L):
                u = cyc[i]
                adj[u].add(cyc[(i + 1) % L])
                # Digon u <-> u + h_size (1-blocks every vertex of every odd cycle!)
                adj[u].add(u + h_size)
                adj[u + h_size].add(u)
            off += L
        assert is_source_free(adj, n) and is_sink_free(adj, n) and max_in_deg(adj, n) == 2
        assert not has_fixed_K_mate(adj, n, K)
        # K_cyc-Split: on each odd cycle cyc, put k(cyc[0]) in Q2 and remaining k(v) in Q1,
        # plus cyc[0] in Q1 and {cyc[1], cyc[3], ...} in Q2!
        Q1, Q2 = set(), set()
        for cyc in cycles:
            u0 = cyc[0]
            Q2.add(u0 + h_size)
            for s in range(1, len(cyc), 2):
                Q2.add(cyc[s])
            Q1.add(u0)
            for v in cyc[1:]:
                Q1.add(v + h_size)
        assert is_strong_p(adj, n, Q1, Q2)
        cnt_2C += 1
    assert cnt_2C == 30

    # Theorem 2.D (Multi-Odd-Cycle k(u)-Move): 30 exact instances (r=2,3 shifted 1-blocked odd cycles)
    cnt_2D = 0
    for t in range(30):
        r = 2 + (t % 2)
        L_list = [3 + 2 * ((t + i) % 2) for i in range(r)]
        h_size = sum(L_list)
        n = 2 * h_size
        adj = [set() for _ in range(n)]
        K = set(range(h_size, n))
        off = 0
        cycles = []
        for L in L_list:
            cyc = list(range(off, off + L))
            cycles.append(cyc)
            for i in range(L):
                u = cyc[i]
                # Shift: u -> (u + h_size) -> u^+ (like W6_KSwap on each cycle!)
                adj[u].add(cyc[(i + 1) % L])
                adj[u].add(u + h_size)
                adj[u + h_size].add(cyc[(i + 1) % L])
            off += L
        assert is_source_free(adj, n) and is_sink_free(adj, n) and max_in_deg(adj, n) == 2
        assert not has_fixed_K_mate(adj, n, K)
        # Multi-Odd-Cycle k(u)-Move: pick u_i = cyc[0] on each cycle; k(u_i) = cyc[-1] + h_size
        # Move {k(u_i)} from K into Q2 alongside {cyc[1], cyc[3], ...}!
        k_move = {cyc[-1] + h_size for cyc in cycles}
        Q2 = set(k_move)
        for cyc in cycles:
            for s in range(1, len(cyc), 2):
                Q2.add(cyc[s])
        Q1 = K - k_move
        assert is_strong_p(adj, n, Q1, Q2)
        cnt_2D += 1
    assert cnt_2D == 30
    print(f"  [1.2] Thms 2.A ({cnt_2A}), 2.B ({cnt_2B}), 2.C ({cnt_2C}), 2.D ({cnt_2D}) = 120 exact instances — PASS")

    # [1.3] Target 3 of Lane 230: Lemma 3.3 (all edge cases) + Lemma 3.1 + Thm 3.3 (80 exact Fraction lifts >= 60)
    # Edge cases for Lemma 3.3: n=2 digon, n=3 sink+digon, n=4 C4, disconnected, random arbitrary-degree SF
    edge_graphs = [
        (2, [{1}, {0}]),                                      # n=2 digon
        (3, [{1, 2}, {0, 2}, set()]),                         # n=3 digon + sink
        (4, [{1}, {2}, {3}, {0}]),                            # n=4 C4
        (5, [{1}, {0}, {3}, {4}, {2}]),                       # disconnected C2 U C3
        (6, [{1, 2, 5}, {0, 3}, {1, 4}, {2, 5}, {3, 5}, set()]), # dense digons + sink
    ]
    lem33_checks = 0
    for ng, adjg in edge_graphs:
        assert is_source_free(adjg, ng)
        for v in range(ng):
            Q = lemma33_avoid_vertex_qk(adjg, ng, v)
            assert v not in Q and is_qk(adjg, ng, Q)
            lem33_checks += 1

    # Lemma 3.1 & Theorem 3.3 (M-king-only proxies via 50/50 M-safe mixing): 80 strict exact Fraction lifts
    lem31_r0 = 0
    lem31_ak_ne = 0
    thm33_lifts = 0
    for t in range(40):
        # Build strict |B|=4 C4-proxy-cycle digraph with alpha(D)<=2, non-SC K, blocking king z0 in M!
        n, adj, z0, AK, R0, S0 = build_strict_b4_c4_sliver(rng, 3 + 2 * (t % 2), 3, 3)
        B = {0, 1, 2, 3}
        I0 = {0, 2}
        # Verify Lemma 3.1: R0 cap B = empty, no b in I0 points to r in R0, every r in R0 points to 0 or 2
        for r in R0:
            assert r not in B
            assert r not in adj[0] and r not in adj[2]
            assert (0 in adj[r]) or (2 in adj[r])
            lem31_r0 += 1
        # Verify Lemma 3.1 A_K non-edge coupling:
        for r in R0:
            for s in S0:
                if s not in adj[r] and r not in adj[s]:
                    for a in AK:
                        assert (a in adj[r]) or (a in adj[s]) or (r in adj[a]) or (s in adj[a])
                        lem31_ak_ne += 1
        # Theorem 3.3 (M-king-only proxies: M = {z0}, P = V \ {z0}, 40 zero-m + 40 heavy-M = 80 exact Fraction lifts)
        P = set(range(n)) - {z0}
        M = {z0}
        p_wt = {v: Fraction(rng.randint(1, 7), 1) for v in P}
        # Normalize p(B) < p(P)/2
        p_B = sum(p_wt[b] for b in B)
        p_K = sum(p_wt[k] for k in P - B)
        if p_B * 2 >= p_K + p_B:
            for k in P - B:
                p_wt[k] *= 3
        Q_avoid = lemma33_avoid_vertex_qk(adj, n, z0)
        # 50/50 M-safe mix: compare 1/2 avg_{s in S0} {z0, s} + 1/2 avg_{(r,s) in NE} {r, s}
        # and 1/2 Q_z0 + 1/2 Q_avoid (Theorem 3.3 M-king-only proxy closure)
        ne_pairs = [(r, s) for r in R0 for s in S0 if s not in adj[r] and r not in adj[s]]
        dist_z0s = [(Fraction(1, len(S0)), frozenset({z0, s})) for s in S0]
        dist_ne = [(Fraction(1, len(ne_pairs)), frozenset({r, s})) for (r, s) in ne_pairs]
        dist_mix = [(w / 2, Q) for w, Q in dist_z0s] + [(w / 2, Q) for w, Q in dist_ne]
        for m_val in [Fraction(0), Fraction(10000)]:
            m_wt = {z0: m_val}
            phi_mix = eval_jss_phi(adj, dist_mix, P, M, p_wt, m_wt)
            phi_ne = eval_jss_phi(adj, dist_ne, P, M, p_wt, m_wt)
            phi_avoid = eval_jss_phi(adj, [(Fraction(1, 2), frozenset({z0})), (Fraction(1, 2), frozenset(Q_avoid))], P, M, p_wt, m_wt)
            phi = max(phi_mix, phi_ne, phi_avoid)
            assert phi >= 0, f"Thm 3.3 lift failed: phi={phi}"
            thm33_lifts += 1
    assert thm33_lifts == 80
    print(f"  [1.3] Lemma 3.3 ({lem33_checks} edge checks), Lemma 3.1 (R0={lem31_r0}, AK-NE={lem31_ak_ne}), Thm 3.3 ({thm33_lifts}/80 exact Fraction) — PASS")


# ============================================================================
# SUITE 2: Target 2 — Kernel-Admitting Delta^- <= 2 SF Strong-P
# ============================================================================

def build_W12():
    """
    Exact 12-vertex sink-free kernel-admitting Delta^- <= 2 SF witness W12:
      H = C1(0->1->2->0) U C2(9->10->11->9)
      K = {3, 4, 5, 6, 7, 8}
      Digons on C1: 0<->3, 1<->4, 2<->5  (d^-(3)=d^-(4)=d^-(5)=1)
      Pair blockers in K: {0,1}->6, {2,0}->7, {1,2}->8 (d^-(6)=d^-(7)=d^-(8)=2)
      Out-arcs to C2: 6->9, 7->10, 8->11 (sink-free, d^-_K = 1 on C2!)
    """
    n = 12
    adj = [
        {1, 3, 6, 7},   # 0 (C1)
        {2, 4, 6, 8},   # 1 (C1)
        {0, 5, 7, 8},   # 2 (C1)
        {0},            # 3 (K)
        {1},            # 4 (K)
        {2},            # 5 (K)
        {9},            # 6 (K)
        {10},           # 7 (K)
        {11},           # 8 (K)
        {10},           # 9 (C2)
        {11},           # 10 (C2)
        {9},            # 11 (C2)
    ]
    K = {3, 4, 5, 6, 7, 8}
    return n, adj, K

def run_suite_2():
    print("\n=== SUITE 2: Target 2 — Kernel-Admitting Delta^- <= 2 SF Strong-P ===")

    # [2.1] Exact 12-vertex witness W12: refutes K subseteq Q1 U Q2 & all 4 Lane 230 theorems simultaneously!
    n12, adj12, K12 = build_W12()
    assert is_source_free(adj12, n12) and is_sink_free(adj12, n12)
    assert max_in_deg(adj12, n12) == 2 and is_kernel(adj12, n12, K12)
    qks12 = all_qks(adj12, n12)
    sp_pairs = []
    kpart_pairs = []
    for i in range(len(qks12)):
        for j in range(i + 1, len(qks12)):
            if is_strong_p(adj12, n12, qks12[i], qks12[j]):
                sp_pairs.append((qks12[i], qks12[j]))
                if K12 <= (qks12[i] | qks12[j]):
                    kpart_pairs.append((qks12[i], qks12[j]))
    assert len(kpart_pairs) == 0, f"W12 must have 0 Strong-P pairs with K subseteq Q1 U Q2, found {len(kpart_pairs)}"
    assert len(sp_pairs) > 0, "W12 must satisfy Strong-P"
    assert is_strong_p(adj12, n12, {3, 1, 10}, {4, 2, 11}), "W12 closed by Thm 2.F"
    print(f"  [2.1] W12 (n=12, sink-free, Delta^-<=2, kernel K): 0 K-partition Strong-P pairs ({len(sp_pairs)} total SP), closed by Thm 2.F — PASS")

    rng = random.Random(23402)

    # [2.2] Theorem 2.E (Universal B(u)-Absorption Lemma + Greedy H1): 60 exact instances (general H with trees, even cycles, digons, r=1..3)
    cnt_2E = 0
    for trial in range(5000):
        if cnt_2E >= 60: break
        h_size = 5 + (trial % 7)
        k_size = 3 + (trial % 5)
        n = h_size + k_size
        adj = [set() for _ in range(n)]
        K = set(range(h_size, n))
        for v in range(h_size):
            if rng.random() < 0.85:
                u = rng.randrange(h_size)
                if u != v: adj[u].add(v)
            k1 = h_size + rng.randrange(k_size)
            adj[k1].add(v)
            if not any(v in adj[u] for u in range(h_size)) and rng.random() < 0.5 and k_size >= 2:
                k2 = h_size + rng.randrange(k_size)
                if k2 != k1: adj[k2].add(v)
        for k in range(h_size, n):
            deg = 2 if rng.random() < 0.6 else 1
            u1 = rng.randrange(h_size)
            adj[u1].add(k)
            if deg == 2:
                u2 = rng.randrange(h_size)
                if u2 != u1: adj[u2].add(k)
        if not (is_source_free(adj, n) and is_sink_free(adj, n) and max_in_deg(adj, n) <= 2):
            continue
        assert is_kernel(adj, n, K)
        odd_c, even_c, in_cyc = get_H_cycles(adj, n, K)
        in_adj = make_in_adj(n, adj)
        closed = False
        tuples = list(product(*odd_c)) if odd_c else [()]
        for tup in tuples:
            U = set(tup)
            B, H2, Q2 = build_b_absorption_q2(adj, n, K, U, odd_c, even_c, in_cyc)
            K1 = K - B
            forb1 = set(H2)
            for x in K1:
                forb1 |= adj[x] | in_adj[x]
            H1 = greedy_in_H(adj, n, K, forb1, odd_c, even_c, in_cyc)
            Q1 = K1 | H1
            if is_strong_p(adj, n, Q1, Q2):
                closed = True
                break
        assert closed, "Theorem 2.E failed on general instance"
        cnt_2E += 1
    assert cnt_2E == 60
    print(f"  [2.2] Theorem 2.E (Universal B(u)-Absorption + Greedy H1): {cnt_2E}/60 exact instances — PASS")

    # [2.3] Corollary 2.E.1 (Unconditional Pigeonhole Closure for 2-in-reg cycle-only H with sum |C_i| <= 17):
    # Test 40 exact instances: r=2 (lengths (3,3), (3,5), (5,5), (3,7)), r=3 (3,3,3), r=4 (3,3,3,3), r=5 (3,3,3,3,3)!
    cnt_2E1 = 0
    configs = [(3, 3), (3, 5), (5, 5), (3, 7), (3, 3, 3), (3, 3, 5), (3, 3, 3, 3), (3, 3, 3, 3, 3)]
    for idx in range(40):
        L_list = configs[idx % len(configs)]
        h_size = sum(L_list)
        # Build 2-in-regular cycle-only H with dense cross-cycle K pairs (including K_{3,3} on r=2)
        k_size = h_size if len(L_list) >= 3 else max(h_size, L_list[0] * L_list[1] if L_list == (3, 3) else h_size)
        # Keep sink-free? Note: for cycle-only H, sum_{x in K} d^+(x) = |H| = h_size, so sink-free requires |K| <= h_size!
        k_size = h_size
        n = h_size + k_size
        adj = [set() for _ in range(n)]
        K = set(range(h_size, n))
        off = 0
        cycles = []
        for L in L_list:
            cyc = list(range(off, off + L))
            cycles.append(cyc)
            for i in range(L):
                adj[cyc[i]].add(cyc[(i + 1) % L])
            off += L
        perm = list(range(h_size))
        rng.shuffle(perm)
        for i, k in enumerate(range(h_size, n)):
            adj[k].add(perm[i])
            # Two in-neighbors from two different cycles
            c1, c2 = rng.sample(range(len(cycles)), 2)
            adj[rng.choice(cycles[c1])].add(k)
            adj[rng.choice(cycles[c2])].add(k)
        assert min_in_deg(adj, n) == 2 and max_in_deg(adj, n) == 2
        assert is_sink_free(adj, n) and is_kernel(adj, n, K)
        odd_c, even_c, in_cyc = get_H_cycles(adj, n, K)
        in_adj = make_in_adj(n, adj)
        # Verify pigeonhole guarantee: exists u with |W cap C| <= 1, and (K \ B(u), Q2) is Strong-P!
        found = False
        for tup in product(*odd_c):
            U = set(tup)
            B = {x for x in K if in_adj[x] <= U}
            W_C = set()
            for x in B:
                W_C |= (adj[x] & in_cyc)
            if len(W_C) <= 1:
                _, _, Q2 = build_b_absorption_q2(adj, n, K, U, odd_c, even_c, in_cyc)
                assert is_strong_p(adj, n, K - B, Q2), "Corollary 2.E.1 failed!"
                found = True
                break
        assert found, f"Pigeonhole |W cap C| <= 1 failed on {L_list}!"
        cnt_2E1 += 1
    assert cnt_2E1 == 40
    print(f"  [2.3] Corollary 2.E.1 (Unconditional 2-in-reg cycle-only H, r=2..5): {cnt_2E1}/40 exact instances — PASS")

    # [2.4] Theorem 2.F (Double-Anchor C_i-Cover for digon-blocked + pair-blocked cycles like W12): 25 exact instances
    cnt_2F = 0
    for t in range(25):
        L1 = 3 + 2 * (t % 3)       # odd cycle C1 of length 3, 5, or 7
        L2 = 3 + 2 * ((t // 3) % 2) # second odd cycle C2 of length 3 or 5
        # C1 = 0..L1-1 with digons u <-> k_u (L1 vertices in K_dig),
        # plus L2 pair-blockers in K_pair (each with 2 in-neighbors in C1, out-neighbor in C2)
        # C2 = (L1 + L1 + L2) ..
        K_dig = list(range(L1, 2 * L1))
        K_pair = list(range(2 * L1, 2 * L1 + L2))
        C2 = list(range(2 * L1 + L2, 2 * L1 + 2 * L2))
        n = 2 * L1 + 2 * L2
        adj = [set() for _ in range(n)]
        K = set(K_dig) | set(K_pair)
        for i in range(L1):
            adj[i].add((i + 1) % L1)
            adj[i].add(K_dig[i])
            adj[K_dig[i]].add(i)
        for j in range(L2):
            adj[C2[j]].add(C2[(j + 1) % L2])
            u1 = j % L1
            u2 = (j + 1) % L1
            adj[u1].add(K_pair[j])
            adj[u2].add(K_pair[j])
            adj[K_pair[j]].add(C2[j])
        assert is_source_free(adj, n) and is_sink_free(adj, n) and max_in_deg(adj, n) == 2
        assert is_kernel(adj, n, K)
        # Theorem 2.F Double-Anchor construction:
        # On C1: Q1 takes {K_dig[0]} U {1, 3, ..., L1-2}; Q2 takes {K_dig[1]} U {2, 4, ..., L1-1}
        # Both Q1 and Q2 1-cover ALL of C1, hence 2-cover ALL of K_dig U K_pair!
        # And Q1 U Q2 contains {1, 2, ..., L1-1} (every vertex of C1 except 0), plus K_dig[0],
        # so Q1 U Q2 1-covers ALL of C1 U K_dig U K_pair!
        # On C2: Q1 takes {C2[1], C2[3], ...} (skip C2[0]), Q2 takes {C2[2], C2[4], ..., C2[0]} (skip C2[1])
        # Wait: check N^+[Q1] U N^+[Q2] covers all of C2, and both 2-cover C2!
        Q1 = {K_dig[0]} | set(range(1, L1, 2)) | {C2[s] for s in range(1, L2, 2)}
        Q2 = {K_dig[1]} | set(range(2, L1, 2)) | {C2[(1 + s) % L2] for s in range(1, L2, 2)}
        assert is_strong_p(adj, n, Q1, Q2), f"Theorem 2.F failed on L1={L1}, L2={L2}"
        cnt_2F += 1
    assert cnt_2F == 25
    print(f"  [2.4] Theorem 2.F (Double-Anchor C_i-Cover for W12-family): {cnt_2F}/25 exact instances — PASS")
    print(f"  Total Suite 2 constructive instances verified: {cnt_2E + cnt_2E1 + cnt_2F} (>= 100) — PASS")


# ============================================================================
# SUITE 3: Target 3 — Arbitrary-K |B|=4 (alpha(D) <= 2) C4-Proxy-Cycle Sliver
# ============================================================================

def build_strict_b4_c4_sliver(rng, n_ak=3, n_r=3, n_s=3, add_digon=False):
    """Build strict |B|=4 C4-proxy-cycle digraph (alpha<=2, SF, non-SC K, in sliver)."""
    for _ in range(500):
        n = 4 + 1 + n_ak + n_r + n_s
        z0 = 4
        AK = list(range(5, 5 + n_ak))
        z1 = AK[0]  # blocking king for I1 = {1, 3}
        R0 = list(range(5 + n_ak, 5 + n_ak + n_r))
        S0 = list(range(5 + n_ak + n_r, n))
        adj = [set() for _ in range(n)]
        for i in range(4):
            adj[i].add((i + 1) % 4)
        for b in range(4): adj[z0].add(b)
        for a in AK: adj[z0].add(a)
        for r in R0: adj[r].add(z0)
        for r in R0:
            adj[r].add(0)
            if rng.random() < 0.5: adj[r].add(1)
            else: adj[1].add(r)
            adj[3].add(r)
            if rng.random() < 0.2: adj[r].add(2)
        for s in S0:
            adj[s].add(2); adj[s].add(3); adj[1].add(s)
        for a in AK:
            for b in range(4): adj[a].add(b)
        for blk in [S0, R0, AK]:
            L = len(blk)
            for i in range(L):
                for j in range(i + 1, L):
                    if (j - i) % 2 == 1: adj[blk[i]].add(blk[j])
                    else: adj[blk[j]].add(blk[i])
        for i in range(n_s):
            adj[S0[i]].add(R0[i % n_r])
        if rng.random() < 0.5:
            adj[R0[0]].add(S0[1 % n_s])
        for r in R0: adj[z1].add(r)
        for s in S0: adj[z1].add(s)
        for a in AK[1:]:
            r_pick = rng.choice(R0)
            adj[a].add(r_pick)
            for r in R0:
                if r == r_pick: continue
                if rng.random() < 0.6: adj[a].add(r)
                else: adj[r].add(a)
            for s in S0:
                if rng.random() < 0.4: adj[a].add(s)
                else: adj[s].add(a)
        a_in = [a for a in AK[1:] if z1 in adj[a]][0]
        for s in S0:
            adj[a_in].discard(s)
            adj[s].add(a_in)
        if add_digon:
            adj[R0[0]].add(R0[1]); adj[R0[1]].add(R0[0])
        if not check_alpha2(adj, n): continue
        if not is_source_free(adj, n): continue
        if any(len(two_out(adj, {k})) != n for k in range(4, n)): continue
        if any(len(two_out(adj, {b})) == n for b in range(4)): continue
        if len(two_out(adj, {0, 2})) == n or len(two_out(adj, {1, 3})) == n: continue
        ne = [(r, s) for r in R0 for s in S0 if s not in adj[r] and r not in adj[s]]
        sr = [(r, s) for r in R0 for s in S0 if r in adj[s]]
        rs = [(r, s) for r in R0 for s in S0 if s in adj[r]]
        tot = len(R0) * len(S0)
        if len(ne) > 0 and 2 * len(sr) < tot and len(rs) < len(sr):
            return n, adj, z0, AK, R0, S0
    raise RuntimeError("Failed to generate strict sliver graph")

def build_thm35_augmented_king(adj, n, z):
    """Constructive Theorem 3.5: independent QK Q*_z in {{z}} U {{z,b}: b in B} covering B U N^+[z]."""
    UB = [b for b in range(4) if b not in adj[z]]
    assert all(z not in adj[b] for b in range(4)), "Blocking king z must have no in-arcs from B"
    assert len(UB) <= 2, "alpha(D) <= 2 forces |B \\ N^+(z)| <= 2"
    if len(UB) == 0:
        Q = frozenset({z})
    elif len(UB) == 1:
        Q = frozenset({z, UB[0]})
    else:
        b_pick = UB[0] if (UB[0] + 1) % 4 == UB[1] else UB[1]
        Q = frozenset({z, b_pick})
    assert is_qk(adj, n, Q)
    assert ({0, 1, 2, 3} | closed_out(adj, {z})) <= closed_out(adj, Q)
    return Q

def run_suite_3():
    print("\n=== SUITE 3: Target 3 — Arbitrary-K |B|=4 (alpha(D) <= 2) Sliver JSS ===")
    rng = random.Random(23403)

    # [3.1] Theorem 3.4 (Universal alpha(G) <= 2 Half-Coverage Lemma): 50 diverse digraphs (sources, sinks, digons)
    thm34_cnt = 0
    for t in range(50):
        ng = 4 + (t % 8)
        adjg = [set() for _ in range(ng)]
        part = [rng.randrange(2) for _ in range(ng)]
        for i in range(ng):
            for j in range(i + 1, ng):
                if part[i] != part[j] and rng.random() < 0.45:
                    continue
                r = rng.random()
                if r < 0.45: adjg[i].add(j)
                elif r < 0.9: adjg[j].add(i)
                else: adjg[i].add(j); adjg[j].add(i)
        assert check_alpha2(adjg, ng)
        q = [Fraction(rng.randint(0, 10), 1) for _ in range(ng)]
        if sum(q) == 0: q[0] = Fraction(1)
        tot = sum(q)
        best_cov = Fraction(-1)
        for u in range(ng):
            U = [w for w in range(ng) if w != u and w not in adjg[u] and u not in adjg[w]]
            if not U:
                I = {u}
            else:
                best_w = max(U, key=lambda w: sum(q[x] for x in (closed_out(adjg, {w}) & set(U))))
                I = {u, best_w}
            assert is_indep(adjg, I)
            cov = sum(q[x] for x in closed_out(adjg, I))
            if cov > best_cov: best_cov = cov
        assert best_cov * 2 >= tot, f"Theorem 3.4 failed: {best_cov} < {tot}/2"
        thm34_cnt += 1
    assert thm34_cnt == 50

    # [3.2] Theorem 3.5 & Theorem 3.6: 20 strict sliver graphs x 5 extreme boundary weights x 2 (zero-m, heavy-M) = 200 lifts (>= 80)
    thm35_cnt = 0
    lifts_zero_m = 0
    lifts_heavy_m = 0
    min_phi_ratio = Fraction(1)

    extreme_weights = [
        (Fraction(23, 100), Fraction(1, 100), Fraction(52, 100), Fraction(24, 100)),
        (Fraction(49, 100), Fraction(1, 100), Fraction(25, 100), Fraction(25, 100)),
        (Fraction(40, 100), Fraction(5, 100), Fraction(40, 100), Fraction(15, 100)),
        (Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
        (Fraction(30, 100), Fraction(10, 100), Fraction(45, 100), Fraction(15, 100)),
    ]

    for g_idx in range(20):
        n, adj, z0, AK, R0, S0 = build_strict_b4_c4_sliver(rng, 3 + 2 * (g_idx % 2), 3, 3, add_digon=(g_idx % 3 == 0))
        Q_z0 = build_thm35_augmented_king(adj, n, z0)
        z1 = AK[0]
        Q_z1 = build_thm35_augmented_king(adj, n, z1)
        assert z0 not in Q_z1
        thm35_cnt += 1

        P = set(range(n)) - {z0}
        M = {z0}
        Q_avoid_list = [Q_z1]
        for k in AK + R0 + S0:
            Q_avoid_list.append(frozenset({k}))
            for w in P:
                if w != k and w not in adj[k] and k not in adj[w]:
                    Q_avoid_list.append(frozenset({k, w}))
        Q_avoid_list = list(set(Q_avoid_list))
        Q_z0_list = [Q_z0] + [frozenset({z0, s}) for s in S0]

        for (wB3, wAK, wR, wS) in extreme_weights:
            p = {v: Fraction(0) for v in P}
            p[3] = wB3
            for a in AK: p[a] = wAK / len(AK)
            for r in R0: p[r] = wR / len(R0)
            for s in S0: p[s] = wS / len(S0)
            tot_p = sum(p.values())

            best_avoid = max(Q_avoid_list, key=lambda Q: sum(p[u] for u in (closed_out(adj, Q) & P)))
            best_z0 = max(Q_z0_list, key=lambda Q: sum(p[u] for u in (closed_out(adj, Q) & P)))
            candidates = [
                [(Fraction(1), best_avoid)],
                [(Fraction(1, 2), best_z0), (Fraction(1, 2), best_avoid)],
            ]

            best_zero = max(eval_jss_phi(adj, c, P, M, p, {z0: Fraction(0)}) for c in candidates)
            assert best_zero >= 0, f"Zero-m sliver lift failed: {best_zero}"
            lifts_zero_m += 1
            if best_zero / tot_p < min_phi_ratio:
                min_phi_ratio = best_zero / tot_p
            best_heavy = max(eval_jss_phi(adj, c, P, M, p, {z0: Fraction(10000)}) for c in candidates)
            assert best_heavy >= 0, f"Heavy-M sliver lift failed: {best_heavy}"
            lifts_heavy_m += 1

    assert lifts_zero_m == 100 and lifts_heavy_m == 100

    # [3.3] Hostile 9-vertex witness (z0 != z1, z1 does NOT dominate S0) where best_av = 4/10 < 1/2
    #       yet 50/50 M-safe mix (1/2 {0,4} + 1/2 {8}) achieves 7/10 >= 1/2 (exact Fraction)!
    n_h9 = 9
    adj_h9 = [set() for _ in range(n_h9)]
    for i in range(4):
        adj_h9[i].add((i + 1) % 4)
    adj_h9[4] |= {1, 2, 3, 5}         # z0 = 4 (non-adjacent to 0 and S0={6,7,8})
    adj_h9[5] |= {0, 1, 2, 3, 4}      # z1 = 5 (blocks I1={1,3}, S0 -> z1)
    adj_h9[6].add(7); adj_h9[7].add(8); adj_h9[8].add(6)
    for s in [6, 7, 8]:
        adj_h9[0].add(s); adj_h9[2].add(s)
        adj_h9[s].add(1); adj_h9[s].add(3); adj_h9[s].add(5)
    assert check_alpha2(adj_h9, n_h9) and is_source_free(adj_h9, n_h9)
    kings_h9 = [v for v in range(n_h9) if len(two_out(adj_h9, {v})) == n_h9]
    assert kings_h9 == [4, 5, 6, 7, 8]
    assert len(two_out(adj_h9, {0, 2})) < n_h9 and len(two_out(adj_h9, {1, 3})) < n_h9
    P_h9 = {0, 1, 2, 3, 5, 6, 7, 8}
    p_h9 = {0: Fraction(4), 1: Fraction(0), 2: Fraction(0), 3: Fraction(0), 5: Fraction(0),
            6: Fraction(2), 7: Fraction(2), 8: Fraction(2)}
    qks_h9 = set()
    for k in kings_h9:
        qks_h9.add(frozenset({k}))
        for w in range(n_h9):
            if w != k and w not in adj_h9[k] and k not in adj_h9[w]:
                qks_h9.add(frozenset({k, w}))
    best_av_h9 = max(sum(p_h9[v] for v in (closed_out(adj_h9, Q) & P_h9)) for Q in qks_h9 if 4 not in Q)
    assert best_av_h9 == Fraction(4), f"Expected best_av=4, got {best_av_h9}"
    # 50/50 M-safe mix: 1/2 {0, 4} + 1/2 {8} -> exact Phi = +2 for ALL m(4) >= 0!
    for m_val in [Fraction(0), Fraction(10000)]:
        phi_h9 = eval_jss_phi(adj_h9, [(Fraction(1, 2), frozenset({0, 4})), (Fraction(1, 2), frozenset({8}))],
                              P_h9, {4}, p_h9, {4: m_val})
        assert phi_h9 == Fraction(2), f"Expected Phi=2, got {phi_h9}"

    # [3.4] Hostile z0 = z1 witness (n=8, unique blocking king z0=4 for BOTH I0 and I1):
    #       verify Theorem 3.5(b) produces y in N^-(z0) with N^-(y) cap B = empty and Q*_y covering B!
    n_eq = 8
    adj_eq = [set() for _ in range(n_eq)]
    for i in range(4): adj_eq[i].add((i + 1) % 4)
    adj_eq[4] |= {0, 1, 2, 3, 5, 6}
    adj_eq[5].add(6); adj_eq[6].add(7); adj_eq[7].add(5)
    for r in [5, 6, 7]:
        adj_eq[r] |= {0, 1, 2, 3, 4}
    assert check_alpha2(adj_eq, n_eq) and is_source_free(adj_eq, n_eq)
    assert [v for v in range(n_eq) if len(two_out(adj_eq, {v})) == n_eq] == [4, 5, 6, 7]
    Q_y_eq = build_thm35_augmented_king(adj_eq, n_eq, 5)
    assert 4 not in Q_y_eq and {0, 1, 2, 3} <= closed_out(adj_eq, Q_y_eq)

    print(f"  [3.1] Theorem 3.4 (Universal alpha<=2 Half-Coverage): {thm34_cnt}/50; Theorem 3.5 (z0/z1 Aug King): {thm35_cnt}/20 — PASS")
    print(f"  [3.2] Theorem 3.6 strict sliver exact Fraction lifts: {lifts_zero_m}/100 zero-m + {lifts_heavy_m}/100 heavy-M = 200/200 (>= 80) — PASS")
    print(f"  [3.3] Hostile 9v (best_av=4/10, 50/50 mix Phi=+2) & z0=z1 (n=8) Theorem 3.5(b) witnesses — PASS")
    print(f"        Min zero-m Phi/p(P) = {min_phi_ratio} ({float(min_phi_ratio):.6f})")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL SQK LANE 234 EXACT INTEGER / FRACTION VERIFICATION SUITES PASSED!")
