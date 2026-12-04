#!/usr/bin/env python3
"""
SQK Lane 167 Exact Integer / fractions.Fraction Verification Suite.
Verifies:
  Suite 1: Independent Audit of Lane 163 (Repaired Thm W3 + W6_W3 catch,
           New Thm 2.A, New Thm 3.A sharpened to P(D), Prop 3.B P7^+ Fano plane).
  Suite 2: Target 2 — alpha(D) <= 2 Plain WLQK >= 1/2 (New Thm 2.B, Thm 2.C,
           exact S_ok=empty 3-reduction survivors W11_SOK0_R123 & W12_SOK0_R123,
           exact tight max(Phi_QK, B-QK) = 1/2 witnesses W8_tight_PB & W7_tight_PB).
  Suite 3: Target 3 — 2-Disjoint-QKs & Strong P(D) (Thm 3.1 Out-Neighborhood Avoidance,
           Thm 3.2 Sink-Deletion Preservation of P(D), Thm 3.3 Semicomplete + 3 Sinks,
           exhaustive n=3,4 Delta^-<=2 + bidirected odd cycles C_{2k+1}).
"""

import random
from fractions import Fraction
from itertools import product, combinations


def build_masks(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= 1 << v
        inn[v] |= 1 << u
    return out, inn


def out_mask(n, out, s):
    r = 0
    for i in range(n):
        if (s >> i) & 1:
            r |= out[i]
    return r


def in_mask(n, inn, s):
    r = 0
    for i in range(n):
        if (s >> i) & 1:
            r |= inn[i]
    return r


def is_independent(n, out, s):
    return (out_mask(n, out, s) & s) == 0


def reach2(n, out, s):
    r1 = s | out_mask(n, out, s)
    return r1 | out_mask(n, out, r1 & ~s)


def is_qk(n, out, s):
    if s == 0:
        return False
    if not is_independent(n, out, s):
        return False
    return reach2(n, out, s) == (1 << n) - 1


def is_sc(n, out):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        front = 1 << s
        while front:
            nxt = out_mask(n, out, front) & ~vis
            vis |= nxt
            front = nxt
        if vis != full:
            return False
    return True


def is_sf(n, inn):
    return all(inn[v] != 0 for v in range(n))


def compute_alpha(n, out, inn):
    best = 0
    def dfs(idx, sz, forb):
        nonlocal best
        if sz + (n - idx) <= best:
            return
        if idx == n:
            if sz > best:
                best = sz
            return
        if not ((forb >> idx) & 1):
            dfs(idx + 1, sz + 1, forb | out[idx] | inn[idx] | (1 << idx))
        dfs(idx + 1, sz, forb)
    dfs(0, 0, 0)
    return best


def enum_all_qks(n, out, inn):
    qks = []
    full = (1 << n) - 1
    def dfs(idx, cur, forb):
        if idx == n:
            if cur and reach2(n, out, cur) == full:
                qks.append(cur)
            return
        dfs(idx + 1, cur, forb)
        if not ((forb >> idx) & 1):
            dfs(idx + 1, cur | (1 << idx), forb | out[idx] | inn[idx] | (1 << idx))
    dfs(0, 0, 0)
    return qks


def mask_w(n, w, m):
    return sum(w[i] for i in range(n) if (m >> i) & 1)


def find_qk_cl(n, out, inn, sub_mask):
    """Chvatal-Lovasz QK on induced subdigraph sub_mask."""
    if sub_mask == 0:
        return 0
    v = (sub_mask & -sub_mask).bit_length() - 1
    rem = sub_mask & ~((1 << v) | (out[v] & sub_mask))
    q = find_qk_cl(n, out, inn, rem)
    if (inn[v] & q) == 0:
        q |= 1 << v
    return q


def find_min_weight_qk(n, out, inn, w, sub_mask):
    """Exact minimum-weight QK on induced subdigraph sub_mask (for small n)."""
    verts = [i for i in range(n) if (sub_mask >> i) & 1]
    m = len(verts)
    if m == 0:
        return 0, Fraction(0)
    best_q = None
    best_w = None
    # Restrict out/inn to sub_mask
    def dfs(idx, cur, forb):
        nonlocal best_q, best_w
        if idx == m:
            if cur == 0:
                return
            r1 = cur | (out_mask(n, out, cur) & sub_mask)
            r2 = r1 | (out_mask(n, out, r1 & ~cur) & sub_mask)
            if r2 == sub_mask:
                cw = mask_w(n, w, cur)
                if best_w is None or cw < best_w:
                    best_w = cw
                    best_q = cur
            return
        v = verts[idx]
        dfs(idx + 1, cur, forb)
        if not ((forb >> v) & 1):
            dfs(idx + 1, cur | (1 << v), forb | out[v] | inn[v] | (1 << v))
    dfs(0, 0, 0)
    assert best_q is not None
    return best_q, best_w


# ==============================================================================
# SUITE 1: INDEPENDENT AUDIT OF LANE 163 (sc_f7b800f9d7815085c72fff41e385d0e7841e885c1f6383cb5289fa9dbd560c62)
# ==============================================================================
def suite_1_audit_lane163():
    print("=== Suite 1: Independent Audit of Lane 163 (sc_f7b800f9d7815085c72fff41e385d0e7841e885c1f6383cb5289fa9dbd560c62) ===")
    rng = random.Random(167001)

    # 1.1 Lane 163 W6_W3 catch refuting Lane 161 W3 + Repaired Thm W3 (Locked-2-Reach Light-IS)
    n = 6
    arcs_w6 = [(0,1),(1,2),(2,4),(3,4),(4,5),(5,3),(3,0)]
    out, inn = build_masks(n, arcs_w6)
    w = [Fraction(x) for x in [1, 0, 10, 1, 1, 1]]
    W = sum(w)
    assert is_sf(n, inn)
    S = 1 << 0
    C = 1 << 2
    # S = {0}, N^+(S) = {1}, C = {2} <= N^+(N^+(0)) \ N^+[0], D'' = {3,4,5} = C3
    assert out_mask(n, out, S) == (1 << 1)
    assert (C & ~reach2(n, out, S)) == 0 and (C & (S | out_mask(n, out, S))) == 0
    assert mask_w(n, w, S) <= mask_w(n, w, out_mask(n, out, S)) + mask_w(n, w, C)  # 1 <= 0 + 10
    D2 = ((1 << n) - 1) & ~(S | out_mask(n, out, S) | C)
    assert D2 == ((1 << 3) | (1 << 4) | (1 << 5))
    # Q'' = {3} is a QK of D'' with w(Q'') = 1 <= 3/2 = w(D'')/2
    Q2 = 1 << 3
    assert mask_w(n, w, Q2) <= mask_w(n, w, D2) / 2
    # Lifting Q'' to Q = Q'' u {s in S : N^-(s) cap Q'' = empty} drops 0 since 3 -> 0!
    S_rem = 0 if (inn[0] & Q2) else S
    assert S_rem == 0
    Q_lift = Q2 | S_rem
    assert not is_qk(n, out, Q_lift), "Q_lift={3} must miss vertex 2 at dist 3"
    assert ((reach2(n, out, Q_lift) >> 2) & 1) == 0
    # Patching with {2} gives {2,3}, weight 11 > 7 = W/2
    Q_patch = Q_lift | (1 << 2)
    assert is_qk(n, out, Q_patch)
    assert mask_w(n, w, Q_patch) == Fraction(11) > W / 2
    # And 0 is NOT in S_locked because 3 -> 0 and 3 in V(D'')!
    assert (inn[0] & D2) != 0

    # Now independently verify Repaired Thm W3 across 300+ exact Fraction instances
    # including digons, sinks, zero weights, empty D'' and nonempty D''
    rep_w3_empty = 0
    rep_w3_nonempty = 0
    for trial in range(3000):
        tn = rng.randint(4, 7)
        full = (1 << tn) - 1
        tout = [0] * tn
        tinn = [0] * tn
        # Build random source-free digraph with digons and sinks
        sinks = rng.randint(0, tn // 3)
        non_sinks = tn - sinks
        for v in range(tn):
            u = rng.randrange(non_sinks)
            if u == v:
                u = (u + 1) % non_sinks
            tout[u] |= 1 << v
            tinn[v] |= 1 << u
        for u in range(non_sinks):
            for v in range(tn):
                if u != v and rng.random() < 0.25:
                    tout[u] |= 1 << v
                    tinn[v] |= 1 << u
        tw = [Fraction(0 if rng.random() < 0.25 else rng.randint(1, 9), rng.randint(1, 3)) for _ in range(tn)]
        tW = sum(tw)
        # Pick random nonempty IS S
        S_mask = 0
        forb = 0
        order = list(range(tn))
        rng.shuffle(order)
        for v in order:
            if not ((forb >> v) & 1) and (S_mask == 0 or rng.random() < 0.35):
                S_mask |= 1 << v
                forb |= tout[v] | tinn[v] | (1 << v)
        oS = out_mask(tn, tout, S_mask)
        cS = S_mask | oS
        # Choose a subset S0 <= S to lock, and let C_cand = reach2(S0) \ cS
        # For a valid Repaired W3: pick C <= reach2(S0) \ cS such that D'' = V \ (cS u C)
        # satisfies (1) N^-(S0) cap D'' = empty, (2) D'' is empty or source-free,
        # (3) w(S) <= w(oS) + w(C).
        S0 = S_mask
        r2_S0 = reach2(tn, tout, S0) & ~cS
        in_S0_out = in_mask(tn, tinn, S0) & ~cS
        if trial % 3 == 0:
            C_mask = 0
        elif (in_S0_out & ~r2_S0) != 0:
            C_mask = r2_S0
        else:
            C_mask = in_S0_out
            extra = r2_S0 & ~C_mask
            for v in range(tn):
                if ((extra >> v) & 1) and rng.random() < 0.5:
                    C_mask |= 1 << v
        D2_mask = full & ~(cS | C_mask)
        # Compute actual S_locked = {s in S : N^-(s) cap D2_mask = empty}
        S_locked = 0
        for s in range(tn):
            if ((S_mask >> s) & 1) and (tinn[s] & D2_mask) == 0:
                S_locked |= 1 << s
        # Restrict C_mask to reach2(S_locked) \ cS (iterate to fixpoint)
        for _ in range(tn):
            C_mask &= reach2(tn, tout, S_locked) & ~cS
            D2_mask = full & ~(cS | C_mask)
            S_locked = sum((1 << s) for s in range(tn) if ((S_mask >> s) & 1) and (tinn[s] & D2_mask) == 0)
        if (C_mask & ~(reach2(tn, tout, S_locked) & ~cS)) != 0:
            continue
        # Check D'' is empty or source-free
        d2_sf = True
        for v in range(tn):
            if ((D2_mask >> v) & 1) and (tinn[v] & D2_mask) == 0:
                d2_sf = False
                break
        if not d2_sf:
            continue
        if mask_w(tn, tw, S_mask) > mask_w(tn, tw, oS) + mask_w(tn, tw, C_mask):
            continue
        # Repaired W3 hypotheses hold! Verify lifting!
        if D2_mask == 0:
            rep_w3_empty += 1
            assert is_qk(tn, tout, S_mask)
            assert mask_w(tn, tw, S_mask) <= tW / 2
        else:
            Q2, wQ2 = find_min_weight_qk(tn, tout, tinn, tw, D2_mask)
            if wQ2 <= mask_w(tn, tw, D2_mask) / 2:
                rep_w3_nonempty += 1
                S_rem = 0
                for s in range(tn):
                    if ((S_mask >> s) & 1) and (tinn[s] & Q2) == 0:
                        S_rem |= 1 << s
                assert (S_locked & ~S_rem) == 0
                Q_lift = Q2 | S_rem
                assert is_qk(tn, tout, Q_lift)
                assert mask_w(tn, tw, Q_lift) <= tW / 2
    assert rep_w3_empty >= 10 and rep_w3_nonempty >= 30
    print(f"  [PASS] Repaired Thm W3: W6_W3 catch confirmed; {rep_w3_empty} empty-D'' + {rep_w3_nonempty} nonempty-D'' exact Fraction checks")

    # 1.2 New Theorem 2.A (Unconditional 2-IS B(I*)-Closure)
    # Construct explicit zero-weight + digon + sink instances where D[B(I*)] has a 2-QK
    thm2a_checks = 0
    for digon_flag in [False, True]:
        for zero_b in [False, True]:
            # n = 8: v* = 0, N^+[0] = {0,1,2,3,4} (weight 10 each -> 50), B = {5,6} non-adjacent,
            # 5 -> {0,1,2}, 6 -> {0,3,4}, plus 7 with 1->7->0, 5->7, 6->7 so 7 in R_2(0) \ N^+[0].
            # Wait: to keep alpha <= 2, make {0,1,2,3,4,7} semicomplete and 5,6 adjacent to all of {0..4,7}
            # except 5,6 non-adjacent to each other!
            # Actually: 5 -> {0,1,2,3,4,7}? Even better: 5 -> {0,1,2}, 6 -> {0,3,4},
            # and {1,2} non-adjacent to 6, {3,4} non-adjacent to 5 — NO, {5,6,1} would need 1 adj to 5 or 6, which it IS (5->1)!
            # Check alpha <= 2: {0,1,2,3,4,7} is a tournament (plus optional digon 1<->2),
            # 5 -> {0,1,2,7}, 6 -> {0,3,4,7}, and 5,6 non-adjacent.
            # Any IS of size 3 can have at most 1 vertex in {0,1,2,3,4,7}, so it must be {5,6,x}.
            # Since 5 -> {0,1,2,7} and 6 -> {0,3,4,7}, EVERY x in {0,1,2,3,4,7} is adjacent to 5 or 6!
            # Thus alpha(D) = 2!
            arcs = [
                (0,1),(0,2),(0,3),(0,4),
                (1,2),(1,3),(1,4),(2,3),(2,4),(3,4), # tournament on 1..4
                (1,7),(2,7),(3,7),(4,7),(7,0),       # 7 in R_2(0) \ N^+[0]
                (5,0),(5,1),(5,2),(5,7),             # 5 -> 0,1,2,7 (no arc from N^+[0] to 5)
                (6,0),(6,3),(6,4),(6,7),             # 6 -> 0,3,4,7 (no arc from N^+[0] to 6)
            ]
            if digon_flag:
                arcs.append((2,1))  # digon inside N^+(0)
            o, i = build_masks(8, arcs)
            assert compute_alpha(8, o, i) == 2
            w_ex = [Fraction(10), Fraction(10), Fraction(10), Fraction(10), Fraction(10),
                    Fraction(0 if zero_b else 3), Fraction(0 if zero_b else 4), Fraction(2)]
            W_ex = sum(w_ex)
            full = (1 << 8) - 1
            # Compute v*, I*, B(I*)
            def phi_of(v):
                Mv = full & ~(o[v] | i[v] | (1 << v))
                return mask_w(8, w_ex, (1 << v) | o[v]) + mask_w(8, w_ex, Mv) / 2
            vs = max(range(8), key=lambda v: phi_of(v))
            assert vs == 0 and phi_of(0) > W_ex / 2
            Mv = full & ~(o[vs] | i[vs] | (1 << vs))
            assert Mv == 0
            Is = 1 << vs
            B = full & ~reach2(8, o, Is)
            assert B == ((1 << 5) | (1 << 6))
            QB = (1 << 5) | (1 << 6)
            # Verify all 3 conclusions of Thm 2.A
            assert ((Is | out_mask(8, o, Is)) & ~out_mask(8, o, QB)) == 0
            assert is_qk(8, o, QB)
            assert mask_w(8, w_ex, QB | out_mask(8, o, QB)) >= w_ex[5] + w_ex[6] + phi_of(vs) > W_ex / 2
            thm2a_checks += 1

    # Also test random alpha<=2 instances (with M(v*) nonempty as well!)
    for _ in range(300):
        tn = rng.randint(6, 9)
        full = (1 << tn) - 1
        a = tn // 2
        arcs = []
        for u in range(tn):
            for v in range(u + 1, tn):
                if u < a and v >= a and rng.random() < 0.4:
                    continue
                if rng.random() < 0.5:
                    arcs.append((u, v))
                else:
                    arcs.append((v, u))
        o, i = build_masks(tn, arcs)
        if compute_alpha(tn, o, i) > 2:
            continue
        tw = [Fraction(0 if rng.random() < 0.2 else rng.randint(1, 15)) for _ in range(tn)]
        tW = sum(tw)
        if tW == 0:
            tw[0] = Fraction(1); tW = Fraction(1)
        phi = lambda v: mask_w(tn, tw, (1 << v) | o[v]) + mask_w(tn, tw, full & ~(o[v] | i[v] | (1 << v))) / 2
        vs = max(range(tn), key=phi)
        assert phi(vs) > tW / 2
        Mv = full & ~(o[vs] | i[vs] | (1 << vs))
        if Mv:
            us = max([u for u in range(tn) if (Mv >> u) & 1],
                     key=lambda u: (mask_w(tn, tw, ((1 << u) | o[u]) & Mv), bin(((1 << u) | o[u]) & Mv).count('1')))
            Is = (1 << vs) | (1 << us)
        else:
            Is = 1 << vs
        B = full & ~reach2(tn, o, Is)
        if B == 0:
            continue
        for b1 in range(tn):
            if not ((B >> b1) & 1): continue
            for b2 in range(b1 + 1, tn):
                if not ((B >> b2) & 1): continue
                if not ((o[b1] >> b2) & 1) and not ((o[b2] >> b1) & 1):
                    p = (1 << b1) | (1 << b2)
                    ob = (o[b1] | o[b2]) & B
                    if (p | ob | (out_mask(tn, o, ob) & B)) == B:
                        thm2a_checks += 1
                        assert ((Is | out_mask(tn, o, Is)) & ~out_mask(tn, o, p)) == 0
                        assert is_qk(tn, o, p)
                        assert mask_w(tn, tw, p | out_mask(tn, o, p)) >= tw[b1] + tw[b2] + phi(vs) > tW / 2
    assert thm2a_checks >= 4
    print(f"  [PASS] New Thm 2.A: {thm2a_checks} exact checks (incl. zero-weight B, digons, M(v*)!=empty)")

    # 1.3 New Theorem 3.A (Delta^- <= 1 and Delta^+ <= 1 constructive 2-disjoint-QKs + Strong P(D))
    def construct_dminus1_P(n, out, inn):
        # Every vertex has unique in-neighbor p[v]
        p = [inn[v].bit_length() - 1 for v in range(n)]
        # Find cycles and depths
        state = [0] * n  # 0=unvisited, 1=visiting, 2=done
        on_cycle = [False] * n
        cycles = []
        for v in range(n):
            if state[v] != 0:
                continue
            path = []
            idx_map = {}
            cur = v
            while state[cur] == 0:
                state[cur] = 1
                idx_map[cur] = len(path)
                path.append(cur)
                cur = p[cur]
            if state[cur] == 1:
                cyc = path[idx_map[cur]:]
                # cyc is in REVERSE arc order (cur <- p[cur] <- ...), reverse it to follow forward arcs!
                cyc.reverse()
                for x in cyc:
                    on_cycle[x] = True
                cycles.append(cyc)
            for x in path:
                state[x] = 2
        depth = [-1] * n
        for cyc in cycles:
            for x in cyc:
                depth[x] = 0
        def get_depth(v):
            if depth[v] != -1:
                return depth[v]
            depth[v] = get_depth(p[v]) + 1
            return depth[v]
        for v in range(n):
            get_depth(v)
        Q1 = 0
        Q2 = 0
        for cyc in cycles:
            k = len(cyc)
            assert k >= 2
            if k % 2 == 0:
                for idx in range(0, k, 2): Q1 |= 1 << cyc[idx]
                for idx in range(1, k, 2): Q2 |= 1 << cyc[idx]
            else:
                for idx in range(0, k - 2, 2): Q1 |= 1 << cyc[idx]
                for idx in range(1, k - 1, 2): Q2 |= 1 << cyc[idx]
        # Extend by increasing depth
        by_depth = sorted([v for v in range(n) if depth[v] > 0], key=lambda v: depth[v])
        for v in by_depth:
            u = p[v]
            pu = p[u]
            if not ((Q1 >> u) & 1) and not ((Q1 >> pu) & 1):
                Q1 |= 1 << v
            if not ((Q2 >> u) & 1) and not ((Q2 >> pu) & 1):
                Q2 |= 1 << v
        return Q1, Q2

    dminus1_cnt = 0
    for _ in range(200):
        tn = rng.randint(2, 16)
        arcs = []
        for v in range(tn):
            u = rng.randrange(tn - 1)
            if u >= v: u += 1
            arcs.append((u, v))
        o, i = build_masks(tn, arcs)
        Q1, Q2 = construct_dminus1_P(tn, o, i)
        assert (Q1 & Q2) == 0
        assert is_qk(tn, o, Q1) and is_qk(tn, o, Q2)
        assert ((Q1 | out_mask(tn, o, Q1)) | (Q2 | out_mask(tn, o, Q2))) == (1 << tn) - 1
        dminus1_cnt += 1

    # Delta^+ <= 1 source-free => permutation (disjoint union of cycles of length >= 2)
    dplus1_cnt = 0
    for _ in range(50):
        tn = rng.randint(2, 14)
        # Random derangement
        while True:
            perm = list(range(tn))
            rng.shuffle(perm)
            if all(perm[v] != v for v in range(tn)):
                break
        arcs = [(v, perm[v]) for v in range(tn)]
        o, i = build_masks(tn, arcs)
        assert all(bin(o[v]).count('1') == 1 and bin(i[v]).count('1') == 1 for v in range(tn))
        Q1, Q2 = construct_dminus1_P(tn, o, i)
        assert (Q1 & Q2) == 0 and is_qk(tn, o, Q1) and is_qk(tn, o, Q2)
        assert ((Q1 | out_mask(tn, o, Q1)) | (Q2 | out_mask(tn, o, Q2))) == (1 << tn) - 1
        dplus1_cnt += 1
    print(f"  [PASS] New Thm 3.A (sharpened to Strong P(D)): {dminus1_cnt} Delta^-<=1 + {dplus1_cnt} Delta^+<=1 constructive checks")

    # 1.4 Proposition 3.B (P7^+ Fano plane PG(2,2) & exact gamma(P7^+) = 3/7)
    arcs_p7p = []
    qr = {1, 2, 4}
    for x in range(7):
        arcs_p7p.append((x, x + 7))  # pendant sink
        for r in qr:
            arcs_p7p.append((x, (x + r) % 7))
    o, i = build_masks(14, arcs_p7p)
    qks = enum_all_qks(14, o, i)
    min_qks = [q for q in qks if not any((q2 != q and (q2 & q) == q2) for q2 in qks)]
    assert len(qks) == 56 and len(min_qks) == 7
    sink_sets = [frozenset(s - 7 for s in range(7, 14) if (q >> s) & 1) for q in min_qks]
    # Check Fano plane axioms: 7 lines of size 3, every pair of points in a unique line, every two lines meet in 1 point
    assert all(len(L) == 3 for L in sink_sets)
    for a, b in combinations(range(7), 2):
        hits = [L for L in sink_sets if a in L and b in L]
        assert len(hits) == 1
    for L1, L2 in combinations(sink_sets, 2):
        assert len(L1 & L2) == 1
    # 0 disjoint pairs
    assert all((q1 & q2) != 0 for q1, q2 in combinations(qks, 2))
    # Exact primal = dual gamma(P7^+) = 3/7:
    # Primal w = 1 on sinks, 0 on P7 => W = 7, every QK has weight 3 => min w(Q)/W = 3/7
    w_primal = [Fraction(0)] * 7 + [Fraction(1)] * 7
    assert min(mask_w(14, w_primal, q) for q in qks) / sum(w_primal) == Fraction(3, 7)
    # Dual: uniform p_Q = 1/7 on the 7 QKs hits every sink with prob 3/7 and every P7 vertex with prob 1/7 <= 3/7
    for v in range(14):
        prob_v = sum(Fraction(1, 7) for q in min_qks if (q >> v) & 1)
        assert prob_v <= Fraction(3, 7)
    print("  [PASS] Prop 3.B: P7^+ (n=14) has 56 QKs (7 minimal forming PG(2,2)), 0 disjoint pairs, exact primal=dual gamma=3/7")


# ==============================================================================
# SUITE 2: TARGET 2 — alpha(D) <= 2 PLAIN WLQK >= 1/2
# ==============================================================================
def check_3_reductions_exact(n, out, inn, w):
    """Check strict survival of R1 (Heavy-IS), R2 (Safe-Out-Heavy-IS), and proper non-QK R3 (Locked-2-Reach)."""
    full = (1 << n) - 1
    is_list = []
    for i in range(n):
        is_list.append(1 << i)
        for j in range(i + 1, n):
            if not ((out[i] >> j) & 1) and not ((out[j] >> i) & 1):
                is_list.append((1 << i) | (1 << j))
    min_r1 = None
    min_r2 = None
    min_r3 = None
    for S in is_list:
        oS = out_mask(n, out, S)
        cS = S | oS
        wS = mask_w(n, w, S)
        woS = mask_w(n, w, oS)
        m1 = woS - wS
        if min_r1 is None or m1 < min_r1:
            min_r1 = m1
        rem = full & ~cS
        S_lock = 0
        for s in range(n):
            if ((S >> s) & 1) and (inn[s] & rem) == 0:
                S_lock |= 1 << s
        so = out_mask(n, out, S_lock)
        m2 = mask_w(n, w, oS & ~so) - (wS + mask_w(n, w, so))
        if min_r2 is None or m2 < min_r2:
            min_r2 = m2
        if not is_qk(n, out, S):
            # All nonempty subsets S0 <= S
            bits = [s for s in range(n) if (S >> s) & 1]
            for r in range(1, len(bits) + 1):
                for comb in combinations(bits, r):
                    S0 = 0
                    for s in comb: S0 |= 1 << s
                    need_C = in_mask(n, inn, S0) & ~cS
                    r2_S0 = reach2(n, out, S0) & ~cS
                    if (need_C & ~r2_S0) == 0:
                        rem2 = full & ~(cS | need_C)
                        if rem2 == 0:
                            continue
                        rl = 0
                        for s in bits:
                            if (inn[s] & rem2) == 0:
                                rl |= 1 << s
                        s2 = out_mask(n, out, rl)
                        m3 = mask_w(n, w, oS & ~s2) + mask_w(n, w, need_C) - (wS + mask_w(n, w, s2))
                        if min_r3 is None or m3 < min_r3:
                            min_r3 = m3
    return min_r1, min_r2, min_r3


def analyze_alpha2_exact(n, out, inn, w):
    full = (1 << n) - 1
    W = sum(w)
    qks = enum_all_qks(n, out, inn)
    in_qk = 0
    qkp = [0] * n
    max_qk = Fraction(0)
    for q in qks:
        in_qk |= q
        max_qk = max(max_qk, mask_w(n, w, q | out_mask(n, out, q)))
        bits = [i for i in range(n) if (q >> i) & 1]
        if len(bits) == 2:
            qkp[bits[0]] |= 1 << bits[1]
            qkp[bits[1]] |= 1 << bits[0]
    sok = 0
    max_phi_qk = Fraction(0)
    for i in range(n):
        Mv = full & ~(out[i] | inn[i] | (1 << i))
        if (Mv == 0 and is_qk(n, out, 1 << i)) or (Mv != 0 and qkp[i] == Mv):
            sok += 1
        if (in_qk >> i) & 1:
            p = mask_w(n, w, (1 << i) | out[i]) + mask_w(n, w, qkp[i]) / 2
            if p > max_phi_qk:
                max_phi_qk = p
    phi = lambda v: mask_w(n, w, (1 << v) | out[v]) + mask_w(n, w, full & ~(out[v] | inn[v] | (1 << v))) / 2
    vs = max(range(n), key=phi)
    Mv = full & ~(out[vs] | inn[vs] | (1 << vs))
    if Mv:
        us = max([u for u in range(n) if (Mv >> u) & 1],
                 key=lambda u: (mask_w(n, w, ((1 << u) | out[u]) & Mv), bin(((1 << u) | out[u]) & Mv).count('1')))
        Is = (1 << vs) | (1 << us)
    else:
        Is = 1 << vs
    B = full & ~reach2(n, out, Is)
    bqks = [mask_w(n, w, q | out_mask(n, out, q)) for q in qks if q & B]
    max_bqk = max(bqks) if bqks else Fraction(0)
    return {
        "W": W, "sok": sok, "phi_qk_ratio": max_phi_qk / W,
        "bqk_ratio": max_bqk / W, "qk_ratio": max_qk / W, "B": B
    }


def suite_2_target2_alpha2():
    print("\n=== Suite 2: Target 2 — alpha(D) <= 2 Plain WLQK >= 1/2 ===")
    # 2.1 Thm 2.B: non-semicomplete 1-QK-only H_3 (acyclic) & H_5 (strongly connected)
    o3, i3 = build_masks(3, [(0,1),(0,2)])
    assert compute_alpha(3, o3, i3) == 2
    assert enum_all_qks(3, o3, i3) == [1 << 0]
    # H_5: 0 -> 1,2,3; 1 -> 3; 2 -> 3; 3 -> 4; 4 -> 0,1,2? Wait: check 4 -> 0,1 and 2 -> 4?
    # Let's check: 0 -> {1,2,3}, 1 -> 3, 2 -> 3, 3 -> 4, 4 -> {0, 1}, 2 -> 4 (so {1,2} non-adj, 0..4 SC)
    o5, i5 = build_masks(5, [(0,1),(0,2),(0,3),(1,3),(2,3),(3,4),(4,0),(4,1),(2,4),(0,4)])
    # Wait: if 2 -> 4 -> 0 then {1,2} reaches 0 in 2 steps! To make {1,2} miss 0:
    # Need NO 2-path from {1,2} to 0: so 1,2 -> 3 -> 4 -> 0 (dist 3!), and 4 -> 1, 4 -> 2 (not 2->4!), and 0 -> 1,2,3,4!
    o5, i5 = build_masks(5, [(0,1),(0,2),(0,3),(0,4),(1,3),(2,3),(3,4),(4,0),(4,1),(4,2)])
    assert is_sc(5, o5) and compute_alpha(5, o5, i5) == 2
    qks5 = enum_all_qks(5, o5, i5)
    assert all(bin(q).count('1') == 1 for q in qks5) and len(qks5) >= 1
    print(f"  [PASS] New Thm 2.B: non-semicomplete 1-QK-only H_3 (n=3) & SC H_5 (n=5, QKs={[q.bit_length()-1 for q in qks5]}) verified")

    # 2.2 Exact S_ok = empty 3-reduction-surviving witnesses W11_SOK0_R123 & W12_SOK0_R123
    w11_arcs = [(0,1),(0,2),(0,3),(0,10),(1,3),(1,4),(1,5),(1,6),(1,7),(2,1),(2,3),(2,5),(2,6),(2,8),
                (3,6),(3,7),(4,2),(4,6),(4,7),(4,8),(4,10),(5,4),(5,6),(5,7),(5,9),(6,7),(6,10),(7,8),
                (8,3),(8,5),(8,6),(9,0),(9,3),(9,7),(9,8),(9,10),(10,1),(10,5),(10,7),(10,8)]
    w11_w = [Fraction(x) for x in [2,1103,0,1,15197,42921,7535,9287,11291,12662,0]]
    o11, i11 = build_masks(11, w11_arcs)
    assert is_sc(11, o11) and compute_alpha(11, o11, i11) == 2
    # Check oriented (0 digons)
    assert all((o11[u] & i11[u]) == 0 for u in range(11))
    m1, m2, m3 = check_3_reductions_exact(11, o11, i11, w11_w)
    assert m1 > 0 and m2 > 0 and (m3 is None or m3 > 0)
    an11 = analyze_alpha2_exact(11, o11, i11, w11_w)
    assert an11["sok"] == 0
    print(f"  [PASS] W11_SOK0_R123 (n=11 SC ori alpha=2, S_ok=empty): margins R1={m1}, R2={m2}, R3={m3}; "
          f"Phi_QK/W={an11['phi_qk_ratio']} (~{float(an11['phi_qk_ratio']):.6f}), QK/W={an11['qk_ratio']}")

    w12_arcs = [(0,1),(0,2),(0,3),(0,5),(0,9),(0,11),(1,6),(1,11),(2,1),(2,5),(3,1),(3,2),(3,4),(3,5),
                (3,7),(3,9),(4,2),(4,6),(4,7),(4,8),(5,1),(5,4),(5,7),(5,10),(6,5),(6,7),(6,9),(6,11),
                (7,1),(7,9),(7,10),(7,11),(8,0),(8,2),(8,6),(8,9),(8,11),(9,1),(9,2),(9,10),(10,1),
                (10,4),(10,6),(10,8),(11,5),(11,9),(11,10)]
    w12_w = [Fraction(x) for x in [83,13,0,4,5708,238,29959,31098,15,2939,14125,15819]]
    o12, i12 = build_masks(12, w12_arcs)
    assert is_sc(12, o12) and compute_alpha(12, o12, i12) == 2
    assert all((o12[u] & i12[u]) == 0 for u in range(12))
    m1, m2, m3 = check_3_reductions_exact(12, o12, i12, w12_w)
    assert m1 > 0 and m2 > 0 and (m3 is None or m3 > 0)
    an12 = analyze_alpha2_exact(12, o12, i12, w12_w)
    assert an12["sok"] == 0
    print(f"  [PASS] W12_SOK0_R123 (n=12 SC ori alpha=2, S_ok=empty): margins R1={m1}, R2={m2}, R3={m3}; "
          f"Phi_QK/W={an12['phi_qk_ratio']} (~{float(an12['phi_qk_ratio']):.6f}), QK/W={an12['qk_ratio']}")

    # 2.3 Exact tight max(Phi_QK, B-QK) = 1/2 witnesses
    w8_arcs = [(0,4),(0,5),(0,6),(1,2),(1,4),(2,3),(2,7),(3,0),(3,1),(4,5),(4,6),(4,7),(5,6),(6,1),(6,2),(6,3),(7,0),(7,5),(7,6)]
    w8_w = [Fraction(x) for x in [0, 1, 1, 1, 0, 1, 0, 0]]
    o8, i8 = build_masks(8, w8_arcs)
    assert is_sc(8, o8) and compute_alpha(8, o8, i8) == 2
    an8 = analyze_alpha2_exact(8, o8, i8, w8_w)
    assert an8["phi_qk_ratio"] == Fraction(1, 2) and an8["bqk_ratio"] == 0 and an8["qk_ratio"] == Fraction(3, 4)
    print(f"  [PASS] W8_tight_PB (n=8 SC ori alpha=2): Phi_QK/W={an8['phi_qk_ratio']}, B-QK/W={an8['bqk_ratio']}, QK/W={an8['qk_ratio']}")

    w7_arcs = [(0,3),(1,0),(1,3),(2,5),(2,6),(3,2),(4,1),(4,2),(4,3),(5,0),(5,6),(6,4)]
    w7_w = [Fraction(x) for x in [0, 0, 0, 1, 0, 0, 1]]
    o7, i7 = build_masks(7, w7_arcs)
    assert compute_alpha(7, o7, i7) == 2
    an7 = analyze_alpha2_exact(7, o7, i7, w7_w)
    assert an7["phi_qk_ratio"] == Fraction(1, 2)
    # For tied maximizer (v*=3, u*=6), B(I*) = {0}, and every QK intersecting {0} has weight <= 1/2
    full7 = (1 << 7) - 1
    Is7 = (1 << 3) | (1 << 6)
    B7 = full7 & ~reach2(7, o7, Is7)
    assert B7 == (1 << 0)
    qks7 = enum_all_qks(7, o7, i7)
    mb7 = max(mask_w(7, w7_w, q | out_mask(7, o7, q)) for q in qks7 if q & B7) / sum(w7_w)
    assert mb7 == Fraction(1, 2)
    print(f"  [PASS] W7_tight_PB (n=7 ori alpha=2): Phi_QK/W={an7['phi_qk_ratio']}, B-QK(3,6)/W={mb7}, QK/W={an7['qk_ratio']}")


# ==============================================================================
# SUITE 3: TARGET 3 — 2-DISJOINT-QKS & STRONG P(D)
# ==============================================================================
def suite_3_target3_2okp():
    print("\n=== Suite 3: Target 3 — 2-Disjoint-QKs & Strong P(D) ===")
    rng = random.Random(167003)

    # 3.1 Thm 3.1: Out-Neighborhood Avoidance
    for _ in range(200):
        n = rng.randint(4, 10)
        full = (1 << n) - 1
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.3]
        o, i = build_masks(n, arcs)
        # Random nonempty IS S
        S = 0; forb = 0
        order = list(range(n)); rng.shuffle(order)
        for v in order:
            if not ((forb >> v) & 1) and (S == 0 or rng.random() < 0.4):
                S |= 1 << v; forb |= o[v] | i[v] | (1 << v)
        oS = out_mask(n, o, S)
        rem = full & ~(S | oS)
        Q_rem = find_qk_cl(n, o, i, rem)
        S_rem = 0
        for s in range(n):
            if ((S >> s) & 1) and (i[s] & Q_rem) == 0:
                S_rem |= 1 << s
        Q = Q_rem | S_rem
        assert is_qk(n, o, Q) and (Q & oS) == 0
    print("  [PASS] New Thm 3.1 (Out-Neighborhood Avoidance): 200/200 constructive checks")

    # 3.2 Thm 3.2: Universal Sink-Deletion Preservation of P(D)
    sink_checks = 0
    for _ in range(200):
        n0 = rng.randint(3, 7)
        # Build a graph D' on n0 vertices that satisfies P(D') (e.g. Delta^-<=1 or random)
        arcs = []
        for v in range(n0):
            u = rng.randrange(n0 - 1)
            if u >= v: u += 1
            arcs.append((u, v))
            if rng.random() < 0.35:
                u2 = rng.randrange(n0)
                if u2 != v and u2 != u:
                    arcs.append((u2, v))
        o0, i0 = build_masks(n0, arcs)
        qks0 = enum_all_qks(n0, o0, i0)
        full0 = (1 << n0) - 1
        pair_p = None
        for a in range(len(qks0)):
            for b in range(a + 1, len(qks0)):
                if (qks0[a] & qks0[b]) == 0 and ((qks0[a] | out_mask(n0, o0, qks0[a])) | (qks0[b] | out_mask(n0, o0, qks0[b]))) == full0:
                    pair_p = (qks0[a], qks0[b])
                    break
            if pair_p: break
        assert pair_p is not None
        Q1, Q2 = pair_p
        # Attach a new sink z = n0 with nonempty random in-neighbors in 0..n0-1
        z = n0
        n = n0 + 1
        in_z = [u for u in range(n0) if rng.random() < 0.4]
        if not in_z:
            in_z = [rng.randrange(n0)]
        arcs_new = arcs + [(u, z) for u in in_z]
        o, i = build_masks(n, arcs_new)
        # Apply 6-line constructive lift!
        # Find u in in_z belonging to N^+[Q1] or N^+[Q2]
        n1 = Q1 | out_mask(n0, o0, Q1)
        n2 = Q2 | out_mask(n0, o0, Q2)
        u = in_z[0]
        if (n1 >> u) & 1:
            # z is 2-reached by Q1
            if (Q1 >> u) & 1:
                # z is 1-reached by Q1; add z to Q2 only if z not 2-reached by Q2
                if not ((reach2(n, o, Q2) >> z) & 1):
                    Q2 |= 1 << z
            else:
                # z is 2-reached by Q1; if z not 1-reached by Q2, add z to Q2
                if (i[z] & Q2) == 0:
                    Q2 |= 1 << z
        else:
            assert (n2 >> u) & 1
            if (Q2 >> u) & 1:
                if not ((reach2(n, o, Q1) >> z) & 1):
                    Q1 |= 1 << z
            else:
                if (i[z] & Q1) == 0:
                    Q1 |= 1 << z
        assert (Q1 & Q2) == 0 and is_qk(n, o, Q1) and is_qk(n, o, Q2)
        assert ((Q1 | out_mask(n, o, Q1)) | (Q2 | out_mask(n, o, Q2))) == (1 << n) - 1
        sink_checks += 1
    print(f"  [PASS] New Thm 3.2 (Universal Sink-Deletion Preservation of P(D)): {sink_checks}/200 constructive checks")

    # 3.3 Thm 3.3: All Semicomplete + 3 Sinks with alpha(D) <= 3 have 2 disjoint QKs
    semi3_cnt = 0
    for _ in range(200):
        k = rng.randint(3, 8)
        n = k + 3
        arcs = []
        for u in range(k):
            for v in range(u + 1, k):
                r = rng.randrange(5)
                if r == 0:
                    arcs.append((u, v)); arcs.append((v, u))
                elif r % 2 == 1:
                    arcs.append((u, v))
                else:
                    arcs.append((v, u))
        # Every vertex u in 0..k-1 has >= 1 arc to {k, k+1, k+2} so alpha(D) = 3, and each sink has >= 1 in-neighbor
        for u in range(k):
            s = k + rng.randrange(3)
            arcs.append((u, s))
            for s2 in range(k, n):
                if s2 != s and rng.random() < 0.25:
                    arcs.append((u, s2))
        o, i = build_masks(n, arcs)
        if not is_sf(n, i):
            continue
        assert compute_alpha(n, o, i) == 3
        qks = enum_all_qks(n, o, i)
        assert any((q1 & q2) == 0 for q1, q2 in combinations(qks, 2))
        semi3_cnt += 1
    assert semi3_cnt >= 150
    print(f"  [PASS] New Thm 3.3 (Semicomplete + 3 Sinks, alpha=3, w/ digons): {semi3_cnt}/{semi3_cnt} have 2 disjoint QKs")

    # 3.4 Exhaustive verification of Strong P(D) on ALL labeled source-free Delta^- <= 2 digraphs for n=3 (64) & n=4 (1296),
    # plus bidirected odd cycles C_{2k+1} (k=1..10)
    def exhaustive_dminus2(n):
        full = (1 << n) - 1
        choices = []
        for v in range(n):
            others = [u for u in range(n) if u != v]
            c = [(1 << u) for u in others] + [(1 << u1) | (1 << u2) for u1, u2 in combinations(others, 2)]
            choices.append(c)
        cnt = 0
        for inn_tuple in product(*choices):
            cnt += 1
            out = [0] * n
            for v in range(n):
                m = inn_tuple[v]
                for u in range(n):
                    if (m >> u) & 1:
                        out[u] |= 1 << v
            qks = enum_all_qks(n, out, list(inn_tuple))
            ok = False
            for a in range(len(qks)):
                for b in range(a + 1, len(qks)):
                    if (qks[a] & qks[b]) == 0 and ((qks[a] | out_mask(n, out, qks[a])) | (qks[b] | out_mask(n, out, qks[b]))) == full:
                        ok = True
                        break
                if ok: break
            assert ok, f"Failed P(D) on n={n}"
        return cnt

    c3 = exhaustive_dminus2(3)
    c4 = exhaustive_dminus2(4)
    # Bidirected odd cycles C_{2k+1}, k=1..10
    for k in range(1, 11):
        m = 2 * k + 1
        arcs = []
        for u in range(m):
            arcs.append((u, (u + 1) % m))
            arcs.append(((u + 1) % m, u))
        o, i = build_masks(m, arcs)
        Q1 = sum(1 << u for u in range(0, m - 1, 2))
        Q2 = sum(1 << u for u in range(1, m, 2))
        assert (Q1 & Q2) == 0 and is_qk(m, o, Q1) and is_qk(m, o, Q2)
        assert (Q1 | out_mask(m, o, Q1)) == (1 << m) - 1 and (Q2 | out_mask(m, o, Q2)) == (1 << m) - 1
    print(f"  [PASS] Exhaustive Delta^-<=2 Strong P(D): n=3 ({c3}/{c3}) & n=4 ({c4}/{c4}) + bidirected odd cycles C_{{2k+1}} (k=1..10)")


if __name__ == "__main__":
    suite_1_audit_lane163()
    suite_2_target2_alpha2()
    suite_3_target3_2okp()
    print("\nALL 3 SUITES PASSED (0 failures).")
