#!/usr/bin/env python3
"""
Exact integer / Fraction verifier for SQK Lane:
  - Target 1A: 3-Line Two-Disjoint-QK => Strict Even-Order SQK + 5-Line Bipartite Proof
  - Target 1B: Unblocked / Local-In-King-Covered Strict Even-Order SQK (Thm 1.2 + Sumner's Thm)
  - Target 2A: Exact Sink-Bag Reduction to Weighted-Hall-WLQK(H, m)
  - Target 2B: Unconditional Hd2_any for Cographs & Quasi-Transitive, Hd3_allmin for alpha<=3,
               and Exact Obstruction (Two Disjoint QKs can both fail Hd3)
"""

from fractions import Fraction
from collections import deque
import random
import itertools

# ---------- Core Digraph & Matching Helpers (Exact Integer Arithmetic) ----------

def is_source_free(n, out_masks):
    in_masks = [0] * n
    for u in range(n):
        m = out_masks[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            in_masks[v] |= (1 << u)
            m ^= lb
    return all(in_masks[v] != 0 for v in range(n)), in_masks

def is_qk(n, out_masks, Q_mask):
    # Check independence
    m = Q_mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if out_masks[u] & Q_mask:
            return False
        m ^= lb
    # Check 2-domination
    dom1 = Q_mask
    m = Q_mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        dom1 |= out_masks[u]
        m ^= lb
    dom2 = dom1
    m = dom1
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        dom2 |= out_masks[u]
        m ^= lb
    return dom2 == (1 << n) - 1

def enum_all_qks(n, out_masks):
    _, in_masks = is_source_free(n, out_masks)
    full = (1 << n) - 1
    n2in = [0] * n
    for v in range(n):
        s = (1 << v) | in_masks[v]
        t = in_masks[v]
        while t:
            lb = t & -t
            w = lb.bit_length() - 1
            s |= in_masks[w]
            t ^= lb
        n2in[v] = s
    qks = []
    def dfs(cur, avail, dom2):
        if dom2 == full:
            qks.append(cur)
        if avail == 0:
            return
        undom = full ^ dom2
        if undom:
            best_v, best_deg = -1, 10**9
            t = undom
            while t:
                lb = t & -t
                v = lb.bit_length() - 1
                c = (n2in[v] & avail).bit_count()
                if c == 0:
                    return
                if c < best_deg:
                    best_deg, best_v = c, v
                t ^= lb
            cands = n2in[best_v] & avail
            cur_avail = avail
            while cands:
                lb = cands & -cands
                u = lb.bit_length() - 1
                cands ^= lb
                cur_avail &= ~lb
                next_avail = cur_avail & ~(out_masks[u] | in_masks[u])
                d2 = dom2 | lb | out_masks[u]
                o = out_masks[u]
                while o:
                    olb = o & -o
                    d2 |= out_masks[olb.bit_length() - 1]
                    o ^= olb
                dfs(cur | lb, next_avail, d2)
        else:
            lb = avail & -avail
            u = lb.bit_length() - 1
            rest = avail ^ lb
            dfs(cur | lb, rest & ~(out_masks[u] | in_masks[u]), dom2)
            dfs(cur, rest, dom2)
    dfs(0, full, 0)
    return qks

def undir_masks(n, out_masks):
    u_m = [0] * n
    for u in range(n):
        m = out_masks[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            u_m[u] |= (1 << v)
            u_m[v] |= (1 << u)
            m ^= lb
    return u_m

def dist_k_masks(n, out_masks, k):
    u_m = undir_masks(n, out_masks)
    cur = [1 << u for u in range(n)]
    for _ in range(k):
        nxt = [0] * n
        for u in range(n):
            s = cur[u]
            t = cur[u]
            while t:
                lb = t & -t
                w = lb.bit_length() - 1
                s |= u_m[w]
                t ^= lb
            nxt[u] = s
        cur = nxt
    return cur

def max_bipartite_matching(n, Q_mask, adj_masks):
    qv = [i for i in range(n) if (Q_mask >> i) & 1]
    VmQ = ((1 << n) - 1) ^ Q_mask
    matchR = [-1] * n
    def dfs(u_idx, vis):
        cands = adj_masks[qv[u_idx]] & VmQ & ~vis
        while cands:
            lb = cands & -cands
            v = lb.bit_length() - 1
            cands ^= lb
            vis |= lb
            if matchR[v] == -1 or dfs(matchR[v], vis):
                matchR[v] = u_idx
                return True
        return False
    matched = 0
    for i in range(len(qv)):
        if dfs(i, 0):
            matched += 1
    return matched == len(qv), matched

# Exact Chvatal-Lovasz QK on induced subgraph (subset mask)
def cl_qk_subset(n, out_masks, in_masks, subset_mask):
    if subset_mask == 0:
        return 0
    lb = subset_mask & -subset_mask
    u = lb.bit_length() - 1
    rem = subset_mask & ~(lb | out_masks[u])
    q = cl_qk_subset(n, out_masks, in_masks, rem)
    if (q & in_masks[u]) == 0:
        q |= lb
    return q

# Exact Weighted Independent 1-Domination Lemma (Lane 56 Lemma 1, exact Fraction):
# Given H (subset_mask) and Fraction weights w[u] >= 0 with sum > 0,
# returns independent set S <= subset_mask with w(N^+_H[S]) > w(H)/2.
def weighted_is_1dom(n, out_masks, in_masks, subset_mask, w):
    verts = [u for u in range(n) if (subset_mask >> u) & 1 and w[u] > 0]
    if not verts:
        return 0
    # Quadratic identity guarantees exists u with w(N^+_H[u]) > w(N^-_H(u) \ N^+_H[u])
    chosen = None
    for u in verts:
        nplus = ((1 << u) | out_masks[u]) & subset_mask
        nminus_only = (in_masks[u] & ~nplus) & subset_mask
        w_plus = sum(w[v] for v in verts if (nplus >> v) & 1)
        w_minus = sum(w[v] for v in verts if (nminus_only >> v) & 1)
        if w_plus > w_minus:
            chosen = u
            break
    assert chosen is not None, "Quadratic identity failed!"
    rem = subset_mask & ~((1 << chosen) | out_masks[chosen] | in_masks[chosen])
    sub_S = weighted_is_1dom(n, out_masks, in_masks, rem, w)
    S = (1 << chosen) | sub_S
    # Verify exact inequality
    dom1 = S
    m = S
    while m:
        lb = m & -m
        dom1 |= out_masks[lb.bit_length() - 1]
        m ^= lb
    dom1 &= subset_mask
    lhs = sum(w[v] for v in verts if (dom1 >> v) & 1)
    rhs = sum(w[v] for v in verts)
    assert lhs * 2 > rhs, f"Weighted IS 1-dom failed: {lhs} vs {rhs}/2"
    return S

def local_in_kings(n, out_masks, in_masks):
    kings = 0
    for u in range(n):
        d2 = (1 << u) | out_masks[u]
        o = out_masks[u]
        while o:
            lb = o & -o
            d2 |= out_masks[lb.bit_length() - 1]
            o ^= lb
        if (in_masks[u] & ~d2) == 0:
            kings |= (1 << u)
    return kings

# ---------- SUITE 1: Strict Even-Order SQK (Bipartite 5-Line & Two-Disjoint-QK) ----------

def suite1_strict_even_bipartite_and_2disj():
    rng = random.Random(20261204)
    checked = 0
    even_cycles_seen = 0
    for n in [4, 6, 8, 10, 12]:
        k = n // 2
        for tr in range(60):
            a = rng.randint(1, n - 1) if tr % 4 == 0 else k
            b = n - a
            out_masks = [0] * n
            # Ensure source-free
            for i in range(a):
                out_masks[a + rng.randrange(b)] |= (1 << i)
            for j in range(a, n):
                out_masks[rng.randrange(a)] |= (1 << j)
            # Extra random arcs
            extra = rng.randint(0, n)
            for _ in range(extra):
                i = rng.randrange(a)
                j = a + rng.randrange(b)
                if rng.randrange(2):
                    out_masks[i] |= (1 << j)
                else:
                    out_masks[j] |= (1 << i)
            sf, in_masks = is_source_free(n, out_masks)
            assert sf
            X = (1 << a) - 1
            Y = ((1 << n) - 1) ^ X
            # Constructive 5-line proof
            found_q = None
            if a < b:
                found_q = X
            elif b < a:
                found_q = Y
            else:
                # Try Y \ {y}
                for y in range(a, n):
                    cand = Y ^ (1 << y)
                    if is_qk(n, out_masks, cand):
                        found_q = cand
                        break
                if found_q is None:
                    for x in range(a):
                        cand = X ^ (1 << x)
                        if is_qk(n, out_masks, cand):
                            found_q = cand
                            break
            if found_q is not None:
                assert is_qk(n, out_masks, found_q)
                assert found_q.bit_count() <= k - 1
            else:
                # Must be disjoint union of even cycles: d^+(v) == d^-(v) == 1 for all v
                for v in range(n):
                    assert out_masks[v].bit_count() == 1 and in_masks[v].bit_count() == 1
                even_cycles_seen += 1
            checked += 1
    print(f"[Suite 1 PASS] Constructive 5-line Bipartite Strict Even-Order SQK verified on {checked} instances (incl. {even_cycles_seen} even-cycle-unions).")

# ---------- SUITE 2: Unblocked / Local-In-King-Covered Strict Even-Order SQK + Sumner ----------

def suite2_unblocked_strict_even_and_sumner():
    # Part A: Exhaustive verification of Sumner's Theorem for connected even graphs n = 2, 4, 6
    for n in [2, 4, 6]:
        edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rm_graphs = 0
        for mask in range(1 << len(edges)):
            adj = [0] * n
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
            # Check connected
            seen = 1
            q = deque([0])
            while q:
                u = q.popleft()
                nb = adj[u] & ~seen
                while nb:
                    lb = nb & -nb
                    seen |= lb
                    q.append(lb.bit_length() - 1)
                    nb ^= lb
            if seen != (1 << n) - 1:
                continue
            # Check if every maximal matching is perfect
            # Equivalently, no matching leaves a non-empty independent set
            is_rm = True
            def check_matchings(used_mask):
                nonlocal is_rm
                if not is_rm:
                    return
                rem = ((1 << n) - 1) ^ used_mask
                if rem == 0:
                    return
                # Check if rem has any edge
                has_e = False
                t = rem
                while t:
                    lb = t & -t
                    u = lb.bit_length() - 1
                    if adj[u] & rem:
                        has_e = True
                        break
                    t ^= lb
                if not has_e:
                    is_rm = False
                    return
                # Branch on all edges in rem (to test all maximal matchings)
                lb = rem & -rem
                u = lb.bit_length() - 1
                # Try matching u with each neighbor in rem
                nb = adj[u] & rem
                while nb:
                    vlb = nb & -nb
                    check_matchings(used_mask | lb | vlb)
                    nb ^= vlb
                # Or leave u unmatched (if another edge exists in rem \ {u})
                # Only need to branch on edges not containing u
                rem2 = rem ^ lb
                t = rem2
                while t:
                    ulb = t & -t
                    u2 = ulb.bit_length() - 1
                    nb2 = adj[u2] & rem2
                    while nb2:
                        vlb = nb2 & -nb2
                        if vlb > ulb:
                            check_matchings(used_mask | ulb | vlb)
                        nb2 ^= vlb
                    t ^= ulb
            check_matchings(0)
            if is_rm:
                rm_graphs += 1
                # Assert graph is K_n or K_{n/2, n/2}
                is_kn = all(adj[u].bit_count() == n - 1 for u in range(n))
                is_krr = False
                if all(adj[u].bit_count() == n // 2 for u in range(n)):
                    # Check bipartite
                    side0 = adj[0]
                    side1 = ((1 << n) - 1) ^ side0
                    if side0.bit_count() == n // 2 and all(adj[u] == side1 for u in range(n) if (side0 >> u) & 1):
                        is_krr = True
                assert is_kn or is_krr, f"Sumner counterexample at n={n}!"
        assert (n == 2 and rm_graphs == 1) or (n == 4 and rm_graphs == 4) or (n == 6 and rm_graphs == 11)
    # Verify C4 has no local-in-kings
    c4 = [1 << 1, 1 << 2, 1 << 3, 1 << 0]
    _, c4_in = is_source_free(4, c4)
    assert local_in_kings(4, c4, c4_in) == 0, "C4 must have 0 local-in-kings!"

    # Part B: Constructive Theorem 1.2 verification (Maximal-Matching Peeling + Exact Fraction Lift)
    rng = random.Random(20261205)
    tested = 0
    peeled_lifts = 0
    for n in [4, 6, 8, 10, 12]:
        k = n // 2
        for tr in range(40):
            out_masks = [0] * n
            # Build local-in-king-covered digraph from C3s & digons + extra arcs
            i = 0
            while i < n:
                if i + 3 <= n and (n - i != 4) and rng.randrange(2) == 0:
                    out_masks[i] |= (1 << (i + 1))
                    out_masks[i + 1] |= (1 << (i + 2))
                    out_masks[i + 2] |= (1 << i)
                    i += 3
                elif i + 2 <= n:
                    out_masks[i] |= (1 << (i + 1))
                    out_masks[i + 1] |= (1 << i)
                    i += 2
                else:
                    out_masks[0] |= (1 << i)
                    out_masks[i] |= (1 << 0)
                    i += 1
            for _ in range(rng.randint(1, 2 * n)):
                u, v = rng.randrange(n), rng.randrange(n)
                if u == v or ((out_masks[u] >> v) & 1):
                    continue
                cand = out_masks[:]
                cand[u] |= (1 << v)
                sf, in_m = is_source_free(n, cand)
                kings = local_in_kings(n, cand, in_m)
                if sf and all((in_m[x] & kings) != 0 for x in range(n)):
                    out_masks = cand
            sf, in_masks = is_source_free(n, out_masks)
            assert sf
            kings = local_in_kings(n, out_masks, in_masks)
            assert all((in_masks[x] & kings) != 0 for x in range(n))
            # Skip k*C2
            if all(out_masks[v].bit_count() == 1 and in_masks[v].bit_count() == 1 for v in range(n)):
                continue
            tested += 1
            # Try to find a non-perfect maximal matching M in U(D)
            u_m = undir_masks(n, out_masks)
            # Greedy maximal matching in random vertex order
            best_I = 0
            for _ in range(10):
                order = list(range(n))
                rng.shuffle(order)
                used = 0
                for u in order:
                    if (used >> u) & 1:
                        continue
                    nb = u_m[u] & ~used
                    if nb:
                        v = (nb & -nb).bit_length() - 1
                        used |= (1 << u) | (1 << v)
                I = ((1 << n) - 1) ^ used
                if I != 0:
                    best_I = I
                    break
            if best_I != 0:
                # Execute EXACT Theorem 1.2 Step 1 lift!
                H_mask = kings & ~best_I
                w_H = [Fraction(0)] * n
                t = best_I
                while t:
                    lb = t & -t
                    q = lb.bit_length() - 1
                    f_q = (in_masks[q] & H_mask)
                    assert f_q != 0
                    u = (f_q & -f_q).bit_length() - 1
                    w_H[u] += Fraction(1)
                    t ^= lb
                S = weighted_is_1dom(n, out_masks, in_masks, H_mask, w_H)
                # Compute R2 = V \ (N^+[S] U N^{++}[S] U N^-(S))
                d1 = S
                m = S
                while m:
                    lb = m & -m
                    d1 |= out_masks[lb.bit_length() - 1]
                    m ^= lb
                d2 = d1
                m = d1
                while m:
                    lb = m & -m
                    d2 |= out_masks[lb.bit_length() - 1]
                    m ^= lb
                nminus = 0
                m = S
                while m:
                    lb = m & -m
                    nminus |= in_masks[lb.bit_length() - 1]
                    m ^= lb
                R2 = ((1 << n) - 1) & ~(d2 | nminus)
                Q_prime = cl_qk_subset(n, out_masks, in_masks, R2)
                Q = S | Q_prime
                assert is_qk(n, out_masks, Q), "2-step lift failed to produce QK!"
                assert Q.bit_count() <= k - 1, f"Theorem 1.2 bound failed: |Q|={Q.bit_count()} vs k-1={k-1}"
                peeled_lifts += 1
            else:
                # Randomly matchable U(D): verify gamma_QK <= k - 1 directly
                qks = enum_all_qks(n, out_masks)
                assert min(q.bit_count() for q in qks) <= k - 1
    print(f"[Suite 2 PASS] Sumner's Thm exhaustively verified (n=2,4,6); Thm 1.2 verified on {tested} even local-in-king-covered non-kC2 digraphs ({peeled_lifts} via exact Fraction matching-peel 2-step lift).")

# ---------- SUITE 3: Unconditional Hd2_any (Cographs, QT), Hd3_allmin (alpha<=3), & Obstruction ----------

def random_cograph_sf(n, rng):
    # Build a connected join cograph on n >= 2 vertices (source-free)
    def build_undir(verts):
        if len(verts) == 1:
            return []
        k = rng.randint(1, len(verts) - 1)
        left, right = verts[:k], verts[k:]
        edges = build_undir(left) + build_undir(right)
        if len(verts) == n or rng.randrange(2) == 0:  # top level is join
            for u in left:
                for v in right:
                    edges.append((u, v))
        return edges
    edges = build_undir(list(range(n)))
    out_masks = [0] * n
    for u, v in edges:
        r = rng.randrange(3)
        if r == 0:
            out_masks[u] |= (1 << v)
        elif r == 1:
            out_masks[v] |= (1 << u)
        else:
            out_masks[u] |= (1 << v)
            out_masks[v] |= (1 << u)
    # Ensure source-free by adding reverse arc if any vertex has in-degree 0
    sf, in_m = is_source_free(n, out_masks)
    u_m = undir_masks(n, out_masks)
    for v in range(n):
        if in_m[v] == 0:
            nb = u_m[v]
            assert nb != 0
            u = (nb & -nb).bit_length() - 1
            out_masks[u] |= (1 << v)
    return out_masks

def suite3_hd3_classes_and_obstruction():
    rng = random.Random(20261206)

    # 3A: Cographs Hd2_any (Theorem 2.1)
    cograph_ok = 0
    for _ in range(150):
        n = rng.randint(4, 11)
        out_masks = random_cograph_sf(n, rng)
        d2 = dist_k_masks(n, out_masks, 2)
        # Top-level join has diam(U(D)) <= 2
        assert all(d2[u] == (1 << n) - 1 for u in range(n))
        qks = enum_all_qks(n, out_masks)
        min_q = min(qks, key=lambda q: q.bit_count())
        ok, _ = max_bipartite_matching(n, min_q, d2)
        assert ok and min_q.bit_count() <= n // 2
        cograph_ok += 1

    # 3B: Quasi-Transitive Hd2_any (Theorem 2.2) — non-strong transitive poset substitution
    qt_ok = 0
    for _ in range(100):
        # Build transitive poset T on 3..5 nodes, sources get semicomplete blocks (size 2..3), non-sources get size 1..2
        # Sources of T: {0, 1}, non-sources: {2, 3} with 0->2, 1->2, 1->3, 2->3 (transitive!)
        blocks = [rng.randint(2, 3), rng.randint(2, 3), rng.randint(1, 2), rng.randint(1, 2)]
        n = sum(blocks)
        offs = [0]
        for b in blocks:
            offs.append(offs[-1] + b)
        out_masks = [0] * n
        # Make source blocks 0, 1 source-free semicomplete (diam <= 2)
        for bi in [0, 1]:
            s, e = offs[bi], offs[bi + 1]
            sz = e - s
            if sz == 2:
                out_masks[s] |= (1 << (s + 1))
                out_masks[s + 1] |= (1 << s)
            else:
                out_masks[s] |= (1 << (s + 1))
                out_masks[s + 1] |= (1 << (s + 2))
                out_masks[s + 2] |= (1 << s)
        # Add transitive poset arcs: 0->2, 1->2, 1->3, 2->3, 0->3 (transitive closure!)
        for bi, bj in [(0, 2), (1, 2), (1, 3), (2, 3), (0, 3)]:
            for u in range(offs[bi], offs[bi + 1]):
                for v in range(offs[bj], offs[bj + 1]):
                    out_masks[u] |= (1 << v)
        # Theorem 2.2 construction: Q = Q_0 U Q_1 (singleton from each source semicomplete block)
        Q = (1 << offs[0]) | (1 << offs[1])
        assert is_qk(n, out_masks, Q)
        d2 = dist_k_masks(n, out_masks, 2)
        ok, _ = max_bipartite_matching(n, Q, d2)
        assert ok
        qt_ok += 1

    # 3C: alpha(D) <= 3 Hd3_allmin (Theorem 2.3)
    alpha3_ok = 0
    for _ in range(150):
        n = rng.randint(6, 11)
        # Partition into 3 cliques (guarantees alpha(D) <= 3!)
        parts = [0] * n
        for i in range(n):
            parts[i] = i % 3
        out_masks = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if parts[u] == parts[v] or rng.randrange(5) == 0:
                    r = rng.randrange(3)
                    if r == 0: out_masks[u] |= (1 << v)
                    elif r == 1: out_masks[v] |= (1 << u)
                    else: out_masks[u] |= (1 << v); out_masks[v] |= (1 << u)
        sf, in_m = is_source_free(n, out_masks)
        for v in range(n):
            if in_m[v] == 0:
                u = (v + 1) % n
                out_masks[u] |= (1 << v)
        qks = enum_all_qks(n, out_masks)
        min_sz = min(q.bit_count() for q in qks)
        assert min_sz <= 3
        d3 = dist_k_masks(n, out_masks, 3)
        for q in qks:
            if q.bit_count() == min_sz:
                ok, _ = max_bipartite_matching(n, q, d3)
                assert ok, "Theorem 2.3 failed!"
        alpha3_ok += 1

    # 3D: Proposition 2.4 Obstruction — Exact 14v bipartite witness where BOTH X and Y fail Hd3
    bip14_out = [3456, 512, 0, 6144, 10368, 3072, 384, 16, 9, 6, 16, 104, 17, 65]
    sf, _ = is_source_free(14, bip14_out)
    assert sf
    X14 = (1 << 7) - 1
    Y14 = ((1 << 14) - 1) ^ X14
    assert is_qk(14, bip14_out, X14) and is_qk(14, bip14_out, Y14)
    d3_14 = dist_k_masks(14, bip14_out, 3)
    okX, mX = max_bipartite_matching(14, X14, d3_14)
    okY, mY = max_bipartite_matching(14, Y14, d3_14)
    assert (not okX) and (not okY), f"Expected both X and Y to fail Hd3, got {okX}, {okY}"

    # Also 12v 2-KP witness: two copies of (C3 + 3 sinks on vertex 2)
    out12 = [0] * 12
    for off in [0, 6]:
        out12[off + 0] |= (1 << (off + 1))
        out12[off + 1] |= (1 << (off + 2))
        out12[off + 2] |= (1 << (off + 0)) | (1 << (off + 3)) | (1 << (off + 4)) | (1 << (off + 5))
    Q1_12 = (1 << 0) | (1 << 3) | (1 << 4) | (1 << 5) | (1 << 8)   # size 5 <= 6
    Q2_12 = (1 << 2) | (1 << 6) | (1 << 9) | (1 << 10) | (1 << 11) # size 5 <= 6
    assert (Q1_12 & Q2_12) == 0
    assert is_qk(12, out12, Q1_12) and is_qk(12, out12, Q2_12)
    d3_12 = dist_k_masks(12, out12, 3)
    ok1, _ = max_bipartite_matching(12, Q1_12, d3_12)
    ok2, _ = max_bipartite_matching(12, Q2_12, d3_12)
    assert (not ok1) and (not ok2)

    print(f"[Suite 3 PASS] Thm 2.1 Cographs Hd2_any ({cograph_ok}), Thm 2.2 QT Hd2_any ({qt_ok}), Thm 2.3 alpha<=3 Hd3_allmin ({alpha3_ok}), Prop 2.4 Obstruction (14v bip match={mX},{mY} < 7 & 12v 2-KP disjoint QKs both fail Hd3).")

# ---------- SUITE 4: Exact Weighted-Hall-WLQK Verification on Non-OKP Cores ----------

def weighted_hall_check(n, out_masks, q_mask, weights):
    # Exact subset check for small n <= 12: for all A <= V \ N^+[Q], w(A) <= w(N_U(A) & N^+[Q])
    u_m = undir_masks(n, out_masks)
    d1 = q_mask
    m = q_mask
    while m:
        lb = m & -m
        d1 |= out_masks[lb.bit_length() - 1]
        m ^= lb
    U = [u for u in range(n) if not ((d1 >> u) & 1) and weights[u] > 0]
    for r in range(1, len(U) + 1):
        for A in itertools.combinations(U, r):
            wA = sum(weights[u] for u in A)
            nb = 0
            for u in A:
                nb |= (u_m[u] & d1)
            wN = sum(weights[v] for v in range(n) if (nb >> v) & 1)
            if wA > wN:
                return False
    return True

def suite4_nonokp_weighted_hall():
    # Test C3, C5, Paley-7, and the tightest constrained non-OKP n=7 & n=9 SA witnesses
    cases = [
        ("C3(1,1,10)", 3, [2, 4, 1], [1, 1, 10]),
        ("C5(1,1,1,1,20)", 5, [2, 4, 8, 16, 1], [1, 1, 1, 1, 20]),
        ("Paley-7(1..7)", 7, [sum(1 << ((i + d) % 7) for d in (1, 2, 4)) for i in range(7)], [1, 2, 3, 4, 5, 6, 7]),
        ("SA_NonOKP_n7", 7, [2, 73, 18, 64, 34, 6, 0], [25, 18, 12, 198, 26, 57, 5]),
        ("SA_NonOKP_n9", 9, [46, 324, 0, 16, 32, 2, 145, 281, 65], [13, 1, 61, 27, 1, 18, 159, 1, 26]),
    ]
    for name, n, out_m, w in cases:
        sf, _ = is_source_free(n, out_m)
        assert sf
        qks = enum_all_qks(n, out_m)
        # Verify NO QK 1-dominates supp(w)
        supp = sum(1 << i for i in range(n) if w[i] > 0)
        for q in qks:
            d1 = q
            m = q
            while m:
                lb = m & -m
                d1 |= out_m[lb.bit_length() - 1]
                m ^= lb
            assert (d1 & supp) != supp, f"{name} has a 1-dominating QK!"
        passing = [q for q in qks if weighted_hall_check(n, out_m, q, w)]
        assert len(passing) >= 2, f"{name} had only {len(passing)} passing QKs!"
    print(f"[Suite 4 PASS] Exact subset-enumeration Weighted-Hall-WLQK verified on all {len(cases)} strictly non-OKP cores (all have >= 2 passing QKs).")

if __name__ == "__main__":
    suite1_strict_even_bipartite_and_2disj()
    suite2_unblocked_strict_even_and_sumner()
    suite3_hd3_classes_and_obstruction()
    suite4_nonokp_weighted_hall()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
