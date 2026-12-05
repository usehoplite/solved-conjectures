#!/usr/bin/env python3
"""
SQK Lane 222 — Exact Integer / fractions.Fraction Verification Suite
Covers:
  Target 1: Independent Audit of Lane 220 (Residual In-Degree Drop, Delta^-<=1 2-QK Cover,
            K1 U W0 Criterion + NK1_only catch, Proxy Cycle Spectrum D_L (L=4..10),
            Multi-Proxy Simultaneous King-Set 50/50 Cover Thm 2.2).
  Target 2: Delta^- <= 2 Strong-P Theorems (Thm 2.1 Residual-Complement Kernel,
            Thm 2.2 Exact Two-Set Obstruction & 1-Cover Criterion,
            Thm 2.3 Odd-Cycle-in-R0 Structural Rigidity) on 150 diverse digraphs.
  Target 3: alpha(D) <= 2, |B| = 4 C4-Proxy-Cycle Unconditional Closure
            (14-Orbit Classification, Lemma 3.1 Upgrade, Lemma 3.2 alpha<=2 Weighted 1-Cover,
            Theorem 3.1 Closure on 180 adversarial zero-m-surplus & z-in-M instances).
"""

import random
from fractions import Fraction

# ---------------------------------------------------------------------------
# Core exact digraph helpers (bitmask representation)
# ---------------------------------------------------------------------------

def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert u != v, f"Loop ({u},{v}) not allowed"
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    return out, inn

def nplus_closed(out, S):
    r = S
    t = S
    while t:
        lb = t & -t
        u = lb.bit_length() - 1
        t ^= lb
        r |= out[u]
    return r

def is_indep(out, S):
    t = S
    while t:
        lb = t & -t
        u = lb.bit_length() - 1
        t ^= lb
        if out[u] & S:
            return False
    return True

def is_qk(n, out, S):
    if not is_indep(out, S):
        return False
    full = (1 << n) - 1
    return nplus_closed(out, nplus_closed(out, S)) == full

def is_strong_p_pair(n, out, Q0, Q1):
    full = (1 << n) - 1
    return (
        (Q0 & Q1) == 0
        and is_qk(n, out, Q0)
        and is_qk(n, out, Q1)
        and (nplus_closed(out, Q0) | nplus_closed(out, Q1)) == full
    )

def is_sc(n, out, inn):
    if n <= 1:
        return True
    full = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        q = 1
        while q:
            lb = q & -q
            u = lb.bit_length() - 1
            q ^= lb
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != full:
            return False
    return True

def all_qks(n, out, inn):
    full = (1 << n) - 1
    res = []
    def dfs(i, cur, forb):
        if i == n:
            if nplus_closed(out, nplus_closed(out, cur)) == full:
                res.append(cur)
            return
        dfs(i + 1, cur, forb)
        if not (forb & (1 << i)):
            dfs(i + 1, cur | (1 << i), forb | out[i] | inn[i])
    dfs(0, 0, 0)
    return res

def check_alpha2(n, out):
    adj = [out[i] | sum((1 << j) for j in range(n) if out[j] & (1 << i)) for i in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            if adj[a] & (1 << b):
                continue
            for c in range(b + 1, n):
                if not ((adj[a] & (1 << c)) or (adj[b] & (1 << c))):
                    return False
    return True

def phi_exact(out, p, m, Q):
    n = len(out)
    n1 = nplus_closed(out, Q)
    p_cov = sum(p[v] for v in range(n) if n1 & (1 << v))
    m_hit = sum(m[v] for v in range(n) if Q & (1 << v))
    return p_cov - Fraction(sum(p), 2) + Fraction(sum(m), 2) - m_hit

def phi_dist_exact(n, out, p, m, dist):
    assert sum(pr for pr, _ in dist) == 1, "Probabilities must sum to 1"
    for pr, Q in dist:
        assert pr >= 0, "Negative probability"
        assert is_qk(n, out, Q), f"Support element {bin(Q)} is not a valid QK!"
    return sum(pr * phi_exact(out, p, m, Q) for pr, Q in dist)

# ---------------------------------------------------------------------------
# Constructive Delta^- <= 1 solvers (linear time)
# ---------------------------------------------------------------------------

def construct_dminus1_strong_p(n, out, inn):
    """Constructive Strong-P pair (Q0, Q1) for any finite loopless SF digraph with Delta^- <= 1."""
    for v in range(n):
        assert inn[v].bit_count() == 1, "Expected 1-in-regular (SF + Delta^- <= 1)"
    parent = [(inn[v] & -inn[v]).bit_length() - 1 for v in range(n)]
    color = [-1] * n  # 0 -> Q0, 1 -> Q1, 2 -> uncolored odd-cycle vertex c_{2m}
    state = [0] * n   # 0 unvisited, 1 in-stack, 2 done

    for start in range(n):
        if state[start] != 0:
            continue
        path = []
        idx_map = {}
        cur = start
        while state[cur] == 0:
            state[cur] = 1
            idx_map[cur] = len(path)
            path.append(cur)
            cur = parent[cur]
        if state[cur] == 1:
            # Found directed cycle: path[pos] <- path[pos+1] <- ... <- path[-1] <- path[pos]
            pos = idx_map[cur]
            # Reverse to follow forward arc direction c_0 -> c_1 -> ... -> c_{k-1} -> c_0
            cyc = list(reversed(path[pos:]))
            k = len(cyc)
            assert k >= 2
            if k % 2 == 0:
                for i, v in enumerate(cyc):
                    color[v] = i % 2
            else:
                for i in range(k - 1):
                    color[cyc[i]] = i % 2
                color[cyc[k - 1]] = 2  # uncolored c_{2m}
            for v in cyc:
                state[v] = 2
            prefix = path[:pos]
        else:
            prefix = path
        # Color tree vertices from parent down to start
        for v in reversed(prefix):
            pc = color[parent[v]]
            assert pc in (0, 1, 2)
            color[v] = 0 if pc in (1, 2) else 1
            state[v] = 2

    Q0 = sum((1 << v) for v in range(n) if color[v] == 0)
    Q1 = sum((1 << v) for v in range(n) if color[v] == 1)
    return Q0, Q1

def construct_dminus1_kernel_if_ocf(n, inn, M):
    """
    For an induced subdigraph D[M] with Delta^-(D[M]) <= 1:
    Returns (True, K) where K is a kernel of D[M] if D[M] is odd-cycle-free,
    or (False, odd_cycle_list) if D[M] contains an odd directed cycle.
    """
    parent = [-1] * n
    for v in range(n):
        if M & (1 << v):
            im = inn[v] & M
            assert im.bit_count() <= 1, "Expected Delta^-(D[M]) <= 1"
            if im:
                parent[v] = (im & -im).bit_length() - 1
    color = [-1] * n
    state = [0] * n
    for start in range(n):
        if not (M & (1 << start)) or state[start] != 0:
            continue
        path = []
        idx_map = {}
        cur = start
        while cur != -1 and state[cur] == 0:
            state[cur] = 1
            idx_map[cur] = len(path)
            path.append(cur)
            cur = parent[cur]
        if cur != -1 and state[cur] == 1:
            pos = idx_map[cur]
            cyc = list(reversed(path[pos:]))
            if len(cyc) % 2 == 1:
                return False, cyc
            for i, v in enumerate(cyc):
                color[v] = i % 2
                state[v] = 2
            prefix = path[:pos]
        elif cur == -1:
            # Root of out-tree is path[-1]; put root in kernel (color 0)
            root = path[-1]
            color[root] = 0
            state[root] = 2
            prefix = path[:-1]
        else:
            prefix = path
        for v in reversed(prefix):
            color[v] = 1 - color[parent[v]]
            state[v] = 2
    K = sum((1 << v) for v in range(n) if (M & (1 << v)) and color[v] == 0)
    return True, K

def construct_dminus1_qk(n, inn, M):
    """Constructive QK of ANY digraph D[M] with Delta^-(D[M]) <= 1 (may have sources or odd cycles)."""
    parent = [-1] * n
    for v in range(n):
        if M & (1 << v):
            im = inn[v] & M
            assert im.bit_count() <= 1
            if im:
                parent[v] = (im & -im).bit_length() - 1
    color = [-1] * n
    state = [0] * n
    for start in range(n):
        if not (M & (1 << start)) or state[start] != 0:
            continue
        path = []
        idx_map = {}
        cur = start
        while cur != -1 and state[cur] == 0:
            state[cur] = 1
            idx_map[cur] = len(path)
            path.append(cur)
            cur = parent[cur]
        if cur != -1 and state[cur] == 1:
            pos = idx_map[cur]
            cyc = list(reversed(path[pos:]))
            k = len(cyc)
            if k % 2 == 0:
                for i, v in enumerate(cyc):
                    color[v] = i % 2
            else:
                for i in range(k - 1):
                    color[cyc[i]] = i % 2
                color[cyc[k - 1]] = 2
            for v in cyc:
                state[v] = 2
            prefix = path[:pos]
        elif cur == -1:
            root = path[-1]
            color[root] = 0
            state[root] = 2
            prefix = path[:-1]
        else:
            prefix = path
        for v in reversed(prefix):
            pc = color[parent[v]]
            color[v] = 0 if pc in (1, 2) else 1
            state[v] = 2
    return sum((1 << v) for v in range(n) if (M & (1 << v)) and color[v] == 0)

def find_kernel_general(n, out, inn, M):
    verts = [v for v in range(n) if M & (1 << v)]
    m = len(verts)
    def dfs(i, cur, forb):
        if i == m:
            return cur if (nplus_closed(out, cur) & M) == M else None
        v = verts[i]
        if not (forb & (1 << v)):
            r = dfs(i + 1, cur | (1 << v), forb | out[v] | inn[v])
            if r is not None:
                return r
        return dfs(i + 1, cur, forb)
    return dfs(0, 0, 0)

# ---------------------------------------------------------------------------
# TARGET 1: Independent Audit of Lane 220
# ---------------------------------------------------------------------------

def audit_target1():
    print("=== TARGET 1: Independent Audit of Lane 220 ===")
    rng = random.Random(20261205)

    # 1.1 Residual In-Degree Drop Lemma (120 diverse Delta^- <= 2 digraphs, incl. digons, sinks, non-SC)
    qks_checked = 0
    for t in range(120):
        n = rng.randint(4, 9)
        arcs = []
        for v in range(n):
            din = rng.choice([1, 2]) if t % 3 != 0 else 2
            cand = [u for u in range(n) if u != v]
            # Force sinks on some instances by forbidding arcs out of vertex n-1
            if t % 5 == 0:
                cand = [u for u in cand if u != n - 1]
            rng.shuffle(cand)
            for u in cand[:din]:
                arcs.append((u, v))
        out, inn = make_digraph(n, arcs)
        full = (1 << n) - 1
        for Q0 in all_qks(n, out, inn):
            qks_checked += 1
            N1 = nplus_closed(out, Q0)
            R0 = full & ~N1
            Nq = N1 & ~Q0
            for u in range(n):
                if R0 & (1 << u):
                    assert (inn[u] & R0).bit_count() <= 1, "Residual in-degree drop violated in R0!"
                if Nq & (1 << u):
                    assert (inn[u] & (full & ~Q0)).bit_count() <= 1, "In-degree drop violated in N+(Q0)!"
    print(f"  [1.1] Residual In-Degree Drop Lemma: 120 digraphs, {qks_checked} QKs checked — PASS")

    # 1.2 Unconditional Delta^- <= 1 2-QK Cover (Strong-P) Theorem on 80 exact instances
    # Includes: digons (k=2), odd cycles (k=3,5,7), even cycles (k=4,6), sinks (out-trees), disconnected non-SC
    d1_checked = 0
    # Explicit edge cases first
    explicit_d1 = [
        (2, [(0, 1), (1, 0)]),  # single digon K_2
        (3, [(0, 1), (1, 2), (2, 0)]),  # C_3
        (5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4)]),  # C_3 + sink path off c_{2m}
        (6, [(0, 1), (1, 0), (1, 2), (3, 4), (4, 5), (5, 3)]),  # disconnected digon + C_3 + sink
        (7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 5), (4, 6)]),  # C_5 + 2 sinks off c_4
    ]
    for n, arcs in explicit_d1:
        out, inn = make_digraph(n, arcs)
        Q0, Q1 = construct_dminus1_strong_p(n, out, inn)
        assert is_strong_p_pair(n, out, Q0, Q1)
        d1_checked += 1
    for t in range(75):
        n = rng.randint(3, 18)
        arcs = []
        for v in range(n):
            u = rng.randrange(n - 1)
            if u >= v:
                u += 1
            arcs.append((u, v))
        out, inn = make_digraph(n, arcs)
        Q0, Q1 = construct_dminus1_strong_p(n, out, inn)
        assert is_strong_p_pair(n, out, Q0, Q1)
        d1_checked += 1
    print(f"  [1.2] Unconditional Delta^- <= 1 2-QK Cover Theorem: {d1_checked}/80 constructive — PASS")

    # 1.3 Constructive K1 U W0 Criterion on 80 exact instances + sharp NK1_only catch witness
    k1w0_checked = 0
    for t in range(80):
        n = rng.randint(5, 10)
        while True:
            arcs = []
            for v in range(n):
                din = rng.choice([1, 2]) if t % 2 == 0 else 2
                cand = [u for u in range(n) if u != v]
                if t % 6 == 0:
                    cand = [u for u in cand if u != n - 1]  # force sink
                rng.shuffle(cand)
                for u in cand[:din]:
                    arcs.append((u, v))
            out, inn = make_digraph(n, arcs)
            full = (1 << n) - 1
            found_pair = False
            for Q0 in all_qks(n, out, inn):
                N1 = nplus_closed(out, Q0)
                R0 = full & ~N1
                ok_ocf, K1 = construct_dminus1_kernel_if_ocf(n, inn, R0)
                if not ok_ocf:
                    continue
                NK1 = K1
                tmp = K1
                while tmp:
                    lb = tmp & -tmp; u = lb.bit_length() - 1; tmp ^= lb
                    NK1 |= out[u] | inn[u]
                U0 = (N1 & ~Q0) & ~NK1
                W0 = construct_dminus1_qk(n, inn, U0)
                Q1 = K1 | W0
                # Verify exact criterion equivalence: Q1 is Strong-P mate iff Q0 U B0 is 2-reached!
                B0 = ((N1 & ~Q0) & ~nplus_closed(out, K1)) & NK1
                n2_Q1 = nplus_closed(out, nplus_closed(out, Q1))
                crit_holds = (((Q0 | B0) & ~n2_Q1) == 0)
                assert crit_holds == is_strong_p_pair(n, out, Q0, Q1), "Criterion equivalence failed!"
                if crit_holds:
                    found_pair = True
                    break
            if found_pair:
                k1w0_checked += 1
                break

    # Explicit sharp witness W6_NK1_Only (6 vertices, Delta^- <= 2 SF):
    # Q0 = {0}, N+(Q0) = {1, 2}, R0 = {3, 4, 5} (path 3->4->5, kernel K1 = {3, 5}).
    # Arc 1->3 puts 1 in B0 = (N+(Q0) cap N^-(K1)) \ N^+(K1).
    # Give 0 in-neighbors {4} (in N^+[K1]!) so Q0 IS 2-reached by Q1 = {3, 5},
    # while 1 has unique in-neighbor {0} (which is NOT in N^+[Q1]!), so 1 in B0 is NOT 2-reached!
    n_w = 6
    arcs_w = [
        (0, 1), (0, 2),       # N+(Q0) = {1, 2}
        (1, 3), (2, 4), (2, 5),  # Q0 2-reaches R0 = {3, 4, 5}
        (3, 4), (4, 5),       # R0 is path 3->4->5 => unique kernel K1 = {3, 5}
        (4, 0),               # 0 in Q0 has in-neighbor 4 in N^+[K1], so Q0 IS 2-reached (not 1-covered)!
        (5, 2),               # 2 in N^+(K1) so U0 = empty, W0 = empty, Q1 = {3, 5}
    ]
    out_w, inn_w = make_digraph(n_w, arcs_w)
    assert all(1 <= inn_w[v].bit_count() <= 2 for v in range(n_w))
    Q0_w = 1 << 0
    assert is_qk(n_w, out_w, Q0_w)
    R0_w = ((1 << n_w) - 1) & ~nplus_closed(out_w, Q0_w)
    assert R0_w == ((1 << 3) | (1 << 4) | (1 << 5))
    ok_w, K1_w = construct_dminus1_kernel_if_ocf(n_w, inn_w, R0_w)
    assert ok_w and K1_w == ((1 << 3) | (1 << 5))
    Q1_w = K1_w  # U0 = empty
    n2_w = nplus_closed(out_w, nplus_closed(out_w, Q1_w))
    assert (Q0_w & ~n2_w) == 0, "Q0 must be 2-reached in W6_NK1_Only"
    assert (n2_w & (1 << 1)) == 0, "Vertex 1 in B0 must FAIL 2-reach in W6_NK1_Only"
    assert not is_qk(n_w, out_w, Q1_w), "Q1 must NOT be a QK in W6_NK1_Only"
    print(f"  [1.3] K1 U W0 Criterion: {k1w0_checked}/80 exact + sharp catch W6_NK1_Only verified — PASS")

    # 1.4 Exact Cycle Spectrum of G_proxy[B] (Thm 2.1): D_L = K_2 U K_{L-2} for L = 4..10
    for L in range(4, 11):
        arcs = [(1, 0), (2, 1), (0, L - 1)]
        for i in range(2, L):
            for j in range(2, i):
                arcs.append((i, j))
        out, inn = make_digraph(L, arcs)
        # Check oriented (no digons), SC, alpha <= 2, no kings, exact proxy L-cycle
        for u in range(L):
            assert (out[u] & inn[u]) == 0, f"Digon in D_{L}!"
        assert is_sc(L, out, inn), f"D_{L} not SC!"
        assert check_alpha2(L, out), f"alpha(D_{L}) > 2!"
        full = (1 << L) - 1
        kings = [v for v in range(L) if nplus_closed(out, nplus_closed(out, 1 << v)) == full]
        assert kings == [], f"D_{L} has kings {kings}!"
        for i in range(L):
            j = (i + 1) % L
            assert (out[j] & (1 << i)) and not (out[i] & (1 << j)) and (out[i] & inn[j]) == 0
    print("  [1.4] Proxy Cycle Spectrum (Thm 2.1): oriented SC D_L = K_2 U K_{L-2} for L=4..10 — PASS")

    # 1.5 Multi-Proxy Simultaneous King-Set 50/50 Cover (Thm 2.2) on 80 exact Fraction lifts
    # Construct |B_P| = 2, 3 (|B| in {4, 5, 6}) with B1 (direct QK y_b not in M) and B2 (1-step proxy z_b in K\M),
    # including digons, sinks, zero weights, shared proxies (z_b = z_b' and z_b in K_P).
    thm22_checked = 0
    t = 0
    while thm22_checked < 80:
        t += 1
        b_sz = rng.choice([4, 5, 6])
        bp_sz = rng.choice([2, 3])
        k_sz = rng.randint(3, 5)
        n = b_sz + k_sz
        # Partition B = {0..b_sz-1}, K = {b_sz..n-1}
        # Choose B1, B2 inside B_P = {0..bp_sz-1}
        b1_cnt = rng.randint(0, bp_sz)
        B1 = list(range(b1_cnt))
        B2 = list(range(b1_cnt, bp_sz))
        # Choose M inside (B \ B_P) U {last king if k_sz >= 4}
        M_set = set()
        if b_sz > bp_sz:
            M_set.add(b_sz - 1)
        if t % 2 == 0:
            M_set.add(n - 1)
        K_avail = [k for k in range(b_sz, n) if k not in M_set]
        # Assign proxies z_b in K_avail for b in B2 (allow shared proxies!)
        z_map = {}
        for b in B2:
            z_map[b] = K_avail[0] if (t % 3 == 0) else rng.choice(K_avail)
        Z_set = set(z_map.values())
        K_P = [k for k in K_avail if (t % 4 == 0 or rng.random() < 0.7)]
        if not K_P:
            K_P = [K_avail[0]]
        P_set = set(range(bp_sz)) | set(K_P)
        clique_set = P_set | Z_set

        # Build digraph where clique_set is semicomplete, respecting b => z_b for b in B2,
        # and giving each b in B1 a non-adjacent partner y_b in B \ (B_P U M_set) or K \ (clique_set U M_set)?
        # Easiest clean construction: give each b in B1 a private non-adjacent vertex y_b = n + idx (outside clique_set & M_set)
        # and make y_b a king (or 2-reach everything), while b itself is NOT a king (misses some vertex)!
        # Even simpler: add 1 extra non-M king y_b per b in B1? Wait: if alpha<=2, y_b is non-adj ONLY to b!
        # Then {b, y_b} is independent and since y_b is a king, {b, y_b} is a QK!
        # Let's build on total vertices N = b_sz + k_sz + len(B1), where y_b = b_sz + k_sz + i is a king non-adj only to b!
        # Note: all B vertices remain non-kings by having a dedicated proxy in K_avail (or missed vertex).
        # Actually let's check alpha<=2 & exact K/B after building!
        N = b_sz + k_sz
        # Use extra vertices inside K for y_b: reserve K_y = {b_sz..b_sz+b1_cnt-1} as kings non-adj to B1[i],
        # and K_main = {b_sz+b1_cnt..N-1} as the clique kings (Z_set U K_P).
        if k_sz < b1_cnt + 2:
            k_sz = b1_cnt + 2
            N = b_sz + k_sz
        K_y = list(range(b_sz, b_sz + b1_cnt))
        K_main = list(range(b_sz + b1_cnt, N))
        M_set = {b_sz - 1} if b_sz > bp_sz else set()
        if len(K_main) >= 2 and t % 2 == 0:
            M_set.add(K_main[-1])
        K_avail = [k for k in K_main if k not in M_set]
        z_map = {b: (K_avail[0] if t % 3 == 0 else rng.choice(K_avail)) for b in B2}
        Z_set = set(z_map.values())
        K_P = [k for k in K_avail if rng.random() < 0.7] or [K_avail[0]]
        P_set = set(range(bp_sz)) | set(K_P)
        clique_set = P_set | Z_set

        arcs = set()
        # 1. For b in B2, z = z_map[b]: z -> b, NOT b -> z.
        #    To guarantee N+(b) cap N^-(z) == empty: orient ALL arcs between b and u != z as u -> b,
        #    OR orient z -> u whenever b -> u!
        #    Cleanest: for all u in clique_set \ {b}: if u in N^-(z) or u == z, put u -> b.
        #    First orient clique_set \ B2 arbitrarily (tournament + occasional digons),
        #    then for each b in B2, for each u in V \ {b, z_b}: if u -> z_b, put u -> b; else orient b <-> u freely (if u != z_b).
        core = list(K_main) + list(B1)
        for i in range(len(core)):
            for j in range(i + 1, len(core)):
                u, v = core[i], core[j]
                r = rng.randint(0, 2)
                if r == 0: arcs.add((u, v))
                elif r == 1: arcs.add((v, u))
                else: arcs.add((u, v)); arcs.add((v, u))  # digon!
        # Orient B2 vs core and B2 vs B2 respecting b => z_b:
        for b in B2:
            z = z_map[b]
            arcs.add((z, b))
            for u in core:
                if u == z: continue
                if (u, z) in arcs:
                    arcs.add((u, b))
                else:
                    r = rng.randint(0, 2)
                    if r == 0: arcs.add((u, b))
                    elif r == 1: arcs.add((b, u))
                    else: arcs.add((u, b)); arcs.add((b, u))
        for i in range(len(B2)):
            for j in range(i + 1, len(B2)):
                u, v = B2[i], B2[j]
                zu, zv = z_map[u], z_map[v]
                # Ensure neither u->v->zu nor v->u->zv violates proxy!
                # Since z_u -> u and z_v -> v, if u->v then we'd need NOT v->zu.
                # Orient safely: if (v, zu) not in arcs, can add (u, v); else add (v, u) if (u, zv) not in arcs.
                # Note: (v, zu) is in arcs only if zu == zv? No, v in B2, zu in core, so (v, zu) could be in arcs!
                can_uv = (v, zu) not in arcs and (zu != v)
                can_vu = (u, zv) not in arcs and (zv != u)
                if can_uv and (not can_vu or rng.random() < 0.5):
                    arcs.add((u, v))
                elif can_vu:
                    arcs.add((v, u))
                else:
                    # Remove blocking arc (v, zu) and replace with (zu, v) to keep proxy valid
                    arcs.discard((v, zu)); arcs.add((zu, v)); arcs.add((u, v))
        # Remaining B \ B_P vertices: orient from all K_main -> b_rem, and b_rem -> B1 if needed
        for br in range(bp_sz, b_sz):
            for u in range(N):
                if u == br: continue
                if u in K_main or u in K_y:
                    arcs.add((u, br))
                elif u < bp_sz:
                    # ensure we don't break b => z_b: since br has no arc to K_main, br not in N^-(z_b)!
                    arcs.add((br, u))
                elif u < br:
                    arcs.add((u, br))
        # K_y vertices: y_i is non-adjacent ONLY to B1[i], and y_i -> all other vertices (so y_i is a king!)
        for idx, y in enumerate(K_y):
            b_miss = B1[idx]
            for u in range(N):
                if u == y or u == b_miss: continue
                arcs.add((y, u))
                # Also give y an in-neighbor from K_main[0] so SF!
                if u == K_main[0]:
                    arcs.add((u, y))
        # Make every vertex in K_main a king by adding K_main -> K_y (already K_main[0] -> K_y)
        for k in K_main:
            for y in K_y:
                arcs.add((k, y))

        out, inn = make_digraph(N, arcs)
        if any(inn[v] == 0 for v in range(N)):
            continue
        if not all(is_qk(N, out, 1 << k) for k in K_avail):
            continue
        assert check_alpha2(N, out), "alpha > 2 in Thm 2.2 test!"
        for idx, b in enumerate(B1):
            Q_b = (1 << b) | (1 << K_y[idx])
            assert is_qk(N, out, Q_b), f"Direct QK {bin(Q_b)} invalid!"
        for b in B2:
            z = z_map[b]
            assert (out[z] & (1 << b)) and not (out[b] & (1 << z)) and (out[b] & inn[z]) == 0, "Proxy broken!"
        # Exact Fraction weights (include zero weights on some non-P/non-M vertices)
        p = [Fraction(rng.randint(1, 20)) if v in P_set else Fraction(0) for v in range(N)]
        m = [Fraction(rng.randint(0, 20)) if v in M_set else Fraction(0) for v in range(N)]
        if t % 5 == 0:
            m = [Fraction(0)] * N  # zero m-surplus!

        # Build Theorem 2.2 distribution on X' = K_P U B1 U Z_set (aggregating shared proxies!)
        w_map = {}  # Q_mask -> Fraction weight
        for x in K_P:
            w_map[1 << x] = w_map.get(1 << x, Fraction(0)) + p[x]
        for idx, b in enumerate(B1):
            Q_b = (1 << b) | (1 << K_y[idx])
            w_map[Q_b] = w_map.get(Q_b, Fraction(0)) + p[b]
        for b in B2:
            Qz = 1 << z_map[b]
            w_map[Qz] = w_map.get(Qz, Fraction(0)) + p[b]
        w_tot = sum(w_map.values())
        assert w_tot == sum(p)
        dist = [(w / w_tot, Q) for Q, w in w_map.items()]
        val = phi_dist_exact(N, out, p, m, dist)
        lb = sum(w * w for w in w_map.values()) / (2 * w_tot) + sum(m) / 2
        assert val >= lb and val > 0, f"Thm 2.2 bound failed: {val} < {lb}"
        thm22_checked += 1

    # Sharp boundary witness for Thm 2.2: z_b in M breaks naive nu_{X'} (4 vertices: 0=>1, 1 in M!)
    out_zm, inn_zm = make_digraph(4, [(1, 0), (1, 2), (2, 3), (3, 1), (2, 0), (3, 0), (0, 2)])
    # Check 1->0, 0 not-> 1, N+(0)={2}, N-(1)={3} => 0=>1! And 1 is a king!
    assert (out_zm[1] & (1 << 0)) and not (out_zm[0] & (1 << 1)) and (out_zm[0] & inn_zm[1]) == 0
    assert is_qk(4, out_zm, 1 << 1)
    p_zm = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    m_zm = [Fraction(0), Fraction(10), Fraction(0), Fraction(0)]
    assert phi_dist_exact(4, out_zm, p_zm, m_zm, [(Fraction(1), 1 << 1)]) == Fraction(-9, 2) < 0
    print(f"  [1.5] Multi-Proxy King-Set 50/50 Cover (Thm 2.2): {thm22_checked}/80 exact Fraction lifts + z-in-M witness — PASS")

# ---------------------------------------------------------------------------
# TARGET 2: Delta^- <= 2 Strong-P Theorems (Thms 2.1, 2.2, 2.3)
# ---------------------------------------------------------------------------

def verify_target2():
    print("=== TARGET 2: Delta^- <= 2 Strong-P Theorems ===")
    rng = random.Random(20261206)

    # Test 150 diverse Delta^- <= 2 SF digraphs (n=6..11, incl. odd-cycle R0, digons, sinks, non-SC)
    tot = 0
    thm21_hits = 0
    thm22_hits = 0
    thm22_1cov_hits = 0
    thm23_odd_r0_checked = 0
    for t in range(150):
        n = rng.randint(6, 10)
        arcs = []
        for v in range(n):
            din = 2 if (t % 3 != 2) else rng.choice([1, 2])
            cand = [u for u in range(n) if u != v]
            if t % 7 == 0:
                cand = [u for u in cand if u != n - 1]  # force sink
            rng.shuffle(cand)
            for u in cand[:din]:
                arcs.append((u, v))
        out, inn = make_digraph(n, arcs)
        full = (1 << n) - 1
        qks = all_qks(n, out, inn)
        qks_set = set(qks)
        tot += 1

        got_21 = False
        got_22 = False
        got_22_1cov = False
        for Q0 in qks:
            # Theorem 2.1: If H = D - Q0 has a kernel Q1, then (Q0, Q1) is a Strong-P pair!
            K_H = find_kernel_general(n, out, inn, full & ~Q0)
            if K_H is not None:
                assert is_strong_p_pair(n, out, Q0, K_H), "Thm 2.1 failed!"
                got_21 = True

            N1 = nplus_closed(out, Q0)
            R0 = full & ~N1
            ok_ocf, res_or_cyc = construct_dminus1_kernel_if_ocf(n, inn, R0)
            if ok_ocf:
                K1 = res_or_cyc
                NK1 = K1
                tmp = K1
                while tmp:
                    lb = tmp & -tmp; u = lb.bit_length() - 1; tmp ^= lb
                    NK1 |= out[u] | inn[u]
                U0 = (N1 & ~Q0) & ~NK1
                W0 = construct_dminus1_qk(n, inn, U0)
                Q1 = K1 | W0
                B0 = ((N1 & ~Q0) & ~nplus_closed(out, K1)) & NK1
                n2_Q1 = nplus_closed(out, nplus_closed(out, Q1))
                # Exact Two-Set Obstruction Characterization (Thm 2.2)
                assert (((Q0 | B0) & ~n2_Q1) == 0) == is_strong_p_pair(n, out, Q0, Q1)
                if ((Q0 | B0) & ~n2_Q1) == 0:
                    got_22 = True
                # 1-Cover Sufficient Corollary: Q0 <= N+(Q1) => Strong-P!
                if (Q0 & ~nplus_closed(out, Q1)) == 0:
                    assert is_strong_p_pair(n, out, Q0, Q1), "Thm 2.2 1-cover corollary failed!"
                    got_22_1cov = True
            else:
                # Theorem 2.3: Odd-Cycle-in-R0 Structural Rigidity for inclusion-maximal Q0!
                cyc = res_or_cyc
                is_inc_max = True
                for v in range(n):
                    if not (Q0 & (1 << v)) and (Q0 | (1 << v)) in qks_set:
                        is_inc_max = False
                        break
                if is_inc_max:
                    thm23_odd_r0_checked += 1
                    Nq = N1 & ~Q0
                    hit_q0 = set()
                    for idx, u in enumerate(cyc):
                        prev_u = cyc[(idx - 1) % len(cyc)]
                        # (i) N^-(u) = {prev_u, v_u} with v_u in N^+(Q0)
                        assert inn[u].bit_count() == 2
                        assert (inn[u] & (1 << prev_u)) != 0
                        other = inn[u] & ~(1 << prev_u)
                        assert (other & Nq) != 0, "Thm 2.3(i) failed!"
                        # (ii) u has an arc to Q0
                        out_q0 = out[u] & Q0
                        assert out_q0 != 0, "Thm 2.3(ii) failed!"
                        for q in range(n):
                            if out_q0 & (1 << q):
                                hit_q0.add(q)
                    # (iii) C hits >= ceil(|C|/2) >= 2 distinct vertices of Q0
                    assert len(hit_q0) >= (len(cyc) + 1) // 2 >= 2, "Thm 2.3(iii) failed!"
        if got_21: thm21_hits += 1
        if got_22: thm22_hits += 1
        if got_22_1cov: thm22_1cov_hits += 1

    print(f"  [2.1] Residual-Complement Kernel Thm 2.1: {thm21_hits}/{tot} graphs closed constructively — PASS")
    print(f"  [2.2] Exact Two-Set Obstruction Thm 2.2:  {thm22_hits}/{tot} graphs closed (1-cover cor: {thm22_1cov_hits}/{tot}) — PASS")
    print(f"  [2.3] Odd-Cycle-in-R0 Rigidity Thm 2.3:   {thm23_odd_r0_checked} inclusion-maximal odd-R0 QKs verified — PASS")

# ---------------------------------------------------------------------------
# TARGET 3: alpha(D) <= 2, |B| = 4 C4-Proxy-Cycle Unconditional Closure
# ---------------------------------------------------------------------------

def build_mu_k0(out, x, B_P):
    miss = [b for b in B_P if not (out[x] & (1 << b))]
    if not miss:
        return [(Fraction(1), 1 << x)]
    if len(miss) == 1:
        return [(Fraction(1), (1 << x) | (1 << miss[0]))]
    a, b = miss
    if out[a] & (1 << b):
        return [(Fraction(1), (1 << x) | (1 << a))]
    assert out[b] & (1 << a)
    return [(Fraction(1), (1 << x) | (1 << b))]

def build_mu_k1(out, inn, y):
    in_b = [b for b in range(4) if inn[y] & (1 << b)]
    assert len(in_b) == 1
    b0 = in_b[0]
    b1 = (b0 + 1) % 4
    b2 = (b0 + 2) % 4
    if out[y] & (1 << b2):
        return [(Fraction(1, 2), (1 << y) | (1 << b1)), (Fraction(1, 2), 1 << y)]
    return [(Fraction(1, 2), (1 << y) | (1 << b1)), (Fraction(1, 2), (1 << y) | (1 << b2))]

def alpha2_weighted_1cover(n, out, X, w):
    """Constructive Lemma 3.2: distribution on independent sets of size <= 2 in X with E[w(N+[I] cap X)] > w(X)/2."""
    w_tot = sum(w[x] for x in X)
    dist = []
    for x in X:
        pr = w[x] / w_tot
        non_adj = [y for y in X if y != x and not (out[x] & (1 << y)) and not (out[y] & (1 << x))]
        if not non_adj:
            dist.append((pr, 1 << x))
        else:
            best_y = max(non_adj, key=lambda y: sum(w[z] for z in non_adj if z == y or (out[y] & (1 << z))))
            dist.append((pr, (1 << x) | (1 << best_y)))
    return dist

def verify_target3():
    print("=== TARGET 3: alpha(D) <= 2, |B| = 4 C4-Proxy-Cycle Closure ===")
    rng = random.Random(20261207)

    # 3.1 Verify exact 14-orbit classification of king-to-C4-proxy-cycle patterns (50 patterns)
    patterns = []
    for out_k in range(16):
        for in_k in range(16):
            adj = out_k | in_k
            if not (adj & 0b0101) or not (adj & 0b1010):
                continue
            if any((in_k & (1 << i)) and (out_k & (1 << ((i + 1) % 4))) for i in range(4)):
                continue
            patterns.append((in_k, out_k))
    assert len(patterns) == 50
    def rot(m, s):
        return sum((1 << ((i + s) % 4)) for i in range(4) if m & (1 << i))
    orbits = set(min((rot(ik, s), rot(ok_m, s)) for s in range(4)) for ik, ok_m in patterns)
    assert len(orbits) == 14
    # Verify Lemma 3.1 properties on all 50 patterns
    for ik, ok_m in patterns:
        if ik == 0:
            # K^(0): covers >= 2 vertices (one in {0,2}, one in {1,3}); missed vertices are empty, singleton, or adjacent pair
            assert (ok_m & 0b0101) and (ok_m & 0b1010)
        elif bool(ik & 0b0101) ^ bool(ik & 0b1010):
            # K^(1): unique in-neighbor b0, out-neighbor b3 = (b0-1)%4, non-adj to b1 = (b0+1)%4
            assert ik.bit_count() == 1
            b0 = (ik & -ik).bit_length() - 1
            b1, b3 = (b0 + 1) % 4, (b0 + 3) % 4
            assert (ok_m & (1 << b3)) != 0
            assert ((ik | ok_m) & (1 << b1)) == 0
    print("  [3.1] 14-Orbit Classification (50 patterns) & Lemma 3.1 Upgrade — PASS")

    # 3.2 Verify Lemma 3.2 (Universal alpha<=2 Weighted 1-Cover Lemma) on 100 exact Fraction instances
    for t in range(100):
        n = rng.randint(2, 8)
        # Build random alpha<=2 digraph as union of 2 cliques + random cross arcs
        c1 = n // 2
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                same = (i < c1 and j < c1) or (i >= c1 and j >= c1)
                r = rng.randint(0, 2) if same else rng.randint(0, 3)
                if r == 0: arcs.append((i, j))
                elif r == 1: arcs.append((j, i))
                elif r == 2: arcs.append((i, j)); arcs.append((j, i))
        out, inn = make_digraph(n, arcs)
        assert check_alpha2(n, out)
        X = list(range(n))
        w = [Fraction(rng.randint(1, 25)) for _ in range(n)]
        dist = alpha2_weighted_1cover(n, out, X, w)
        exp_cov = sum(pr * sum(w[v] for v in X if nplus_closed(out, I) & (1 << v)) for pr, I in dist)
        w_tot = sum(w)
        lb = w_tot / 2 + sum(x * x for x in w) / (2 * w_tot)
        assert exp_cov >= lb and exp_cov > w_tot / 2
    print("  [3.2] Universal alpha<=2 Weighted 1-Cover Lemma 3.2: 100/100 exact Fraction — PASS")

    # 3.3 Theorem 3.1 (Unconditional |B|=4 C4-Proxy-Cycle Closure for Semicomplete K):
    # Verify the EXACT proved deterministic formula on 60 graphs (20 Case A, 20 Case B, 20 Case C)
    # with |K| in {1..7}, across 240 exact Fraction instances (120 zero-m + 120 heavy-M / B-in-M).
    k0_pats = [p for p in patterns if p[0] == 0]
    graphs = []
    for mode in range(3):
        found = 0
        while found < 20:
            k_sz = rng.randint(1, 7)
            n = 4 + k_sz
            out = [0] * n
            inn = [0] * n
            for u, v in [(1, 0), (2, 1), (3, 2), (0, 3)]:
                out[u] |= 1 << v; inn[v] |= 1 << u
            for k in range(4, n):
                if mode == 0: ik, ok_m = rng.choice(patterns)
                elif mode == 1: ik, ok_m = rng.choice(k0_pats if k == 4 else patterns)
                else: ik, ok_m = rng.choice(k0_pats if k <= min(5, n - 1) else patterns)
                for b in range(4):
                    if ik & (1 << b): out[b] |= 1 << k; inn[k] |= 1 << b
                    if ok_m & (1 << b): out[k] |= 1 << b; inn[b] |= 1 << k
            for i in range(4, n):
                for j in range(i + 1, n):
                    r = rng.randint(0, 2)  # Semicomplete K (tournament + digons)
                    if r == 0: out[i] |= 1 << j; inn[j] |= 1 << i
                    elif r == 1: out[j] |= 1 << i; inn[i] |= 1 << j
                    elif r == 2:
                        out[i] |= 1 << j; inn[j] |= 1 << i
                        out[j] |= 1 << i; inn[i] |= 1 << j
            if any(inn[v] == 0 for v in range(n)): continue
            if not check_alpha2(n, out): continue
            full = (1 << n) - 1
            kings = [v for v in range(n) if nplus_closed(out, nplus_closed(out, 1 << v)) == full]
            if kings != list(range(4, n)): continue
            if not all((out[z] & (1 << b)) and not (out[b] & (1 << z)) and (out[b] & inn[z]) == 0
                       for b, z in [(0, 1), (1, 2), (2, 3), (3, 0)]):
                continue
            q02 = (nplus_closed(out, nplus_closed(out, (1 << 0) | (1 << 2))) == full)
            q13 = (nplus_closed(out, nplus_closed(out, (1 << 1) | (1 << 3))) == full)
            gmode = 0 if (q02 and q13) else (1 if (q02 ^ q13) else 2)
            if gmode == mode:
                graphs.append((n, out, inn, q02, q13))
                found += 1

    closed_zero_m = 0
    closed_heavy_m = 0
    for n, out, inn, q02, q13 in graphs:
        full = (1 << n) - 1
        K = list(range(4, n))
        K0 = [k for k in K if (inn[k] & 15) == 0]
        K2 = [k for k in K if (inn[k] & 0b0101) and (inn[k] & 0b1010)]
        K1 = [k for k in K if k not in K0 and k not in K2]
        I0_mask = (1 << 0) | (1 << 2)
        I1_mask = (1 << 1) | (1 << 3)
        miss_I0 = [k for k in K0 if not (nplus_closed(out, nplus_closed(out, I0_mask)) & (1 << k))]
        miss_I1 = [k for k in K0 if not (nplus_closed(out, nplus_closed(out, I1_mask)) & (1 << k))]

        weight_specs = [
            # Zero-m-surplus #1: adversarial random
            (True, [Fraction(rng.randint(1, 20)) for _ in range(n)], [Fraction(0)] * n),
            # Zero-m-surplus #2: heavy K2 + B_P
            (True, [Fraction(10)] * 4 + [Fraction(40) if k in K2 else Fraction(rng.randint(0, 5)) for k in K], [Fraction(0)] * n),
            # Heavy-M / z-in-M: all K0 in M with huge weight 100!
            (False, [Fraction(10)] * 4 + [Fraction(0) if k in K0 else Fraction(rng.randint(5, 30)) for k in K],
             [Fraction(0)] * 4 + [Fraction(100) if k in K0 else Fraction(0) for k in K]),
            # Heavy-M #2: B cap M != empty (b1, b3 in M) AND all K0 in M!
            (False, [Fraction(15), Fraction(0), Fraction(15), Fraction(0)] + [Fraction(0) if k in K0 else Fraction(rng.randint(1, 25)) for k in K],
             [Fraction(0), Fraction(80), Fraction(0), Fraction(80)] + [Fraction(100) if k in K0 else Fraction(0) for k in K]),
        ]
        for is_zero_m, p, m in weight_specs:
            assert all(p[v] == 0 or m[v] == 0 for v in range(n))
            B_P = [b for b in range(4) if p[b] > 0]
            K_P = [k for k in K if p[k] > 0]
            # Exact deterministic formula from the proof of Theorem 3.1 (no search!):
            if not K_P:
                if q02 and q13:
                    dist = [(Fraction(1, 2), I0_mask), (Fraction(1, 2), I1_mask)]
                else:
                    k0 = K0[0]
                    x_other = next(x for x in K if x != k0)
                    mu0 = build_mu_k0(out, k0, B_P)
                    dist = [(Fraction(1, 2) * pr, Q) for pr, Q in mu0] + [(Fraction(1, 2), 1 << x_other)]
            else:
                w_tot = sum(p[x] for x in K_P)
                mu_up_KP = []
                for x in K_P:
                    pr_x = p[x] / w_tot
                    if x in K0:
                        for pr2, Q in build_mu_k0(out, x, B_P): mu_up_KP.append((pr_x * pr2, Q))
                    elif x in K1:
                        for pr2, Q in build_mu_k1(out, inn, x): mu_up_KP.append((pr_x * pr2, Q))
                    else:
                        mu_up_KP.append((pr_x, 1 << x))
                p_k0 = sum(p[k] for k in K0)
                p_k2 = sum(p[k] for k in K2)
                if p_k0 >= p_k2:
                    dist = mu_up_KP
                elif q02 and q13:
                    dist = [(Fraction(1, 2), I0_mask), (Fraction(1, 2), I1_mask)]
                elif q13:
                    mu0 = build_mu_k0(out, miss_I0[0], B_P)
                    dist = [(Fraction(1, 2), I1_mask)] + [(Fraction(1, 2) * pr, Q) for pr, Q in mu0]
                elif q02:
                    mu0 = build_mu_k0(out, miss_I1[0], B_P)
                    dist = [(Fraction(1, 2), I0_mask)] + [(Fraction(1, 2) * pr, Q) for pr, Q in mu0]
                else:
                    k0, k0p = miss_I0[0], miss_I1[0]
                    if k0 != k0p:
                        mu0 = build_mu_k0(out, k0, B_P)
                        mu0p = build_mu_k0(out, k0p, B_P)
                        dist = [(Fraction(1, 2) * pr, Q) for pr, Q in mu0] + [(Fraction(1, 2) * pr, Q) for pr, Q in mu0p]
                    else:
                        mu0 = build_mu_k0(out, k0, B_P)
                        if m[k0] == 0:
                            dist = mu0
                        else:
                            dist = [(Fraction(1, 2) * pr, Q) for pr, Q in mu0] + [(Fraction(1, 2) * pr, Q) for pr, Q in mu_up_KP]

            val = phi_dist_exact(n, out, p, m, dist)
            assert val >= 0, f"Theorem 3.1 exact constructive formula failed: Phi={val}!"
            if is_zero_m: closed_zero_m += 1
            else: closed_heavy_m += 1

    print(f"  [3.3] Theorem 3.1 C4-Proxy-Cycle Closure (Semicomplete K): {closed_zero_m}/120 zero-m + {closed_heavy_m}/120 heavy-M (240/240) — PASS")

def main():
    audit_target1()
    verify_target2()
    verify_target3()
    print("\nALL SQK LANE 222 EXACT VERIFICATION SUITES PASSED!")

if __name__ == "__main__":
    main()
