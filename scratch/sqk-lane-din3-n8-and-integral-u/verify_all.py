#!/usr/bin/env python3
"""Exact integer / fractions.Fraction verification suite for:
  - Audit of Lane 133 Theorem 1 (Out-Kernel Absorption Upgrade to 2-Disjoint-QK N^+-Cover & StrongSim)
  - Audit of Lane 133 Theorem 2 (Triangle-Out-Degree-1 Universal StrongSim Min-CE Reduction)
  - New Theorem A (All-d d-Regular Oriented n=2d+2 StrongSim & d=3 2-Disjoint-QK N^+-Cover)
  - New Theorem B (Complete n=8 Oriented SC Delta^-<=3 Classification & 2-Disjoint-QK N^+-Cover Closure)
  - New Theorem D (Target 2: Clean k-Seed Source-Free Reduction for Full Integral SQK on Delta^+<=6 witnesses)
Zero floating-point arithmetic is used in any theorem, audit, or certificate check.
"""

from fractions import Fraction
import random

# ---------------------------------------------------------------------------
# Basic exact digraph helpers (bitmask-based for speed & exactness)
# ---------------------------------------------------------------------------

def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert u != v, "Loopless required"
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    return n, out, inn

def is_source_free(n, inn):
    return all(inn[v] != 0 for v in range(n))

def is_sc(n, out, inn):
    full = (1 << n) - 1
    def reach(adj):
        vis = 1
        q = 1
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        return vis == full
    return reach(out) and reach(inn)

def is_acyclic(n, inn, mask):
    rem = mask
    while rem:
        srcs = 0
        m = rem
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (inn[v] & rem) == 0:
                srcs |= (1 << v)
        if srcs == 0:
            return False
        rem &= ~srcs
    return True

def ok_acyclic(n, out, inn, mask):
    rem = mask
    K = 0
    while rem:
        m = rem
        found = False
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (inn[v] & rem) == 0:
                K |= (1 << v)
                rem &= ~((1 << v) | out[v])
                found = True
                break
        assert found, "Subdigraph is not acyclic"
    return K

def nplus_open(out, S):
    res = 0
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        res |= out[u]
    return res

def nplus_closed(out, S):
    return S | nplus_open(out, S)

def is_indep(out, S):
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if out[u] & S:
            return False
    return True

def is_qk(n, out, S):
    if not is_indep(out, S):
        return False
    full = (1 << n) - 1
    c1 = nplus_closed(out, S)
    c2 = nplus_closed(out, c1)
    return c2 == full

def verify_strongsim(n, out, dist):
    """Exact Fraction verification of StrongSim(D) for dist = [(Q_mask, Fraction_prob), ...]."""
    total = sum(p for _, p in dist)
    assert total == Fraction(1), f"Probabilities sum to {total} != 1"
    for Q, p in dist:
        assert p >= 0, f"Negative probability {p}"
        assert is_qk(n, out, Q), f"Set {bin(Q)} is not a QK"
    for v in range(n):
        p_in = sum(p for Q, p in dist if (Q >> v) & 1)
        p_cov = sum(p for Q, p in dist if (nplus_closed(out, Q) >> v) & 1)
        assert p_in <= Fraction(1, 2), f"Vertex {v}: Pr[v in Q] = {p_in} > 1/2"
        assert p_cov >= Fraction(1, 2), f"Vertex {v}: Pr[v in N^+[Q]] = {p_cov} < 1/2"
    return True

# ---------------------------------------------------------------------------
# SUITE 1: Independent Audit of Lane 133 Theorem 1 (Out-Kernel Absorption)
# ---------------------------------------------------------------------------

def run_lane133_thm1(n, out, inn, A1, A2, A3):
    """Construct (Q1_hat, Q2_hat) via Lane 129 Thm 2 + Lane 133 Thm 1."""
    full = (1 << n) - 1
    assert (A1 | A2 | A3) == full and (A1 & A2) == 0 and (A1 & A3) == 0 and (A2 & A3) == 0
    assert is_acyclic(n, inn, A1) and is_acyclic(n, inn, A2) and is_acyclic(n, inn, A3)
    H = A1 | A2
    # Verify H source-free and A3 <= N^+(H)
    for v in range(n):
        if (H >> v) & 1:
            assert (inn[v] & H) != 0, "H must be source-free"
        else:
            assert (inn[v] & H) != 0, "A3 must lie in N^+(H)"

    # Shift X = A2 \ N^+_H(A1)
    X = A2 & ~nplus_open(out, A1)
    tA1 = A1 | X
    tA2 = A2 & ~X
    assert is_acyclic(n, inn, tA1) and is_acyclic(n, inn, tA2)

    U = tA1 & ~nplus_open(out, tA2)
    W1 = 0
    for r in range(n):
        if ((A3 >> r) & 1) and (inn[r] & (U | tA2)) == 0:
            W1 |= (1 << r)
    R1 = ok_acyclic(n, out, inn, W1)
    KUstar = ok_acyclic(n, out, inn, U & ~nplus_open(out, R1))
    K2star = ok_acyclic(n, out, inn, tA2 & ~(nplus_open(out, R1) | nplus_open(out, KUstar)))
    Q1star = R1 | KUstar | K2star

    B1 = tA1 & ~KUstar
    Y0 = tA2 & ~nplus_open(out, B1)
    W2 = 0
    for r in range(n):
        if (((A3 & ~R1) >> r) & 1) and (inn[r] & (Y0 | B1)) == 0:
            W2 |= (1 << r)
    R2 = ok_acyclic(n, out, inn, W2)
    KY0 = ok_acyclic(n, out, inn, Y0 & ~nplus_open(out, R2))
    KB1 = ok_acyclic(n, out, inn, B1 & ~(nplus_open(out, R2) | nplus_open(out, KY0)))
    Q2star = R2 | KY0 | KB1

    # Verify Lane 129 Thm 2 + Half-Cover Corollary
    assert (Q1star & Q2star) == 0
    assert is_qk(n, out, Q1star) and is_qk(n, out, Q2star)
    cov_base = nplus_closed(out, Q1star) | nplus_closed(out, Q2star)
    assert ((H | R1 | R2) & ~cov_base) == 0, "Half-Cover Corollary failed!"

    # Lane 133 Theorem 1 absorption
    U3 = A3 & ~cov_base
    K3 = ok_acyclic(n, out, inn, U3) if U3 else 0
    S1 = 0
    S2 = 0
    m = K3
    while m:
        r = (m & -m).bit_length() - 1
        m &= m - 1
        if (out[r] & Q1star) == 0:
            S1 |= (1 << r)
        elif (out[r] & Q2star) == 0:
            S2 |= (1 << r)
        else:
            return None  # Hypothesis violated
    Q1_hat = Q1star | S1
    Q2_hat = Q2star | S2
    assert (Q1_hat & Q2_hat) == 0
    assert is_qk(n, out, Q1_hat) and is_qk(n, out, Q2_hat)
    assert (nplus_closed(out, Q1_hat) | nplus_closed(out, Q2_hat)) == full
    verify_strongsim(n, out, [(Q1_hat, Fraction(1, 2)), (Q2_hat, Fraction(1, 2))])
    return Q1_hat, Q2_hat, U3, S1, S2

def suite1_audit_lane133_thm1():
    rng = random.Random(13301)
    tested = 0
    cnt_u3_empty = 0
    cnt_u3_nonempty = 0
    cnt_both_s1_s2 = 0
    cnt_digons = 0
    cnt_sinks = 0
    while tested < 250:
        n = rng.randint(6, 12)
        # Partition into 3 acyclic parts A1, A2, A3
        parts = [0, 0, 0]
        # Ensure A1, A2, A3 nonempty
        verts = list(range(n))
        rng.shuffle(verts)
        for i, v in enumerate(verts):
            parts[i % 3] |= (1 << v)
        A1, A2, A3 = parts
        # Build digraph: acyclic within each part (topological order), arbitrary cross arcs (including digons!),
        # and enforce d^+(r) <= 1 for all r in A3 (including sinks d^+(r) = 0!)
        arcs = set()
        for P in parts:
            pv = [v for v in range(n) if (P >> v) & 1]
            for i in range(len(pv)):
                for j in range(i + 1, len(pv)):
                    if P != A3 and rng.random() < 0.35:
                        arcs.add((pv[i], pv[j]))
        # Cross arcs between A1 and A2 (with digons!)
        v1 = [v for v in range(n) if (A1 >> v) & 1]
        v2 = [v for v in range(n) if (A2 >> v) & 1]
        v3 = [v for v in range(n) if (A3 >> v) & 1]
        for u in v1:
            for w in v2:
                if rng.random() < 0.45:
                    arcs.add((u, w))
                if rng.random() < 0.45:
                    arcs.add((w, u))
        # Arcs from H = A1 u A2 to A3 (ensure A3 <= N^+(H))
        vH = v1 + v2
        for r in v3:
            for h in vH:
                if rng.random() < 0.25:
                    arcs.add((h, r))
            if not any((h, r) in arcs for h in vH):
                arcs.add((rng.choice(vH), r))
        # Arcs OUT of A3: d^+(r) <= 1 (either sink 0, or 1 arc to H or A3)
        for idx_r, r in enumerate(v3):
            mode = rng.random()
            if mode < 0.3:
                pass  # sink!
            elif mode < 0.8:
                arcs.add((r, rng.choice(vH)))
            else:
                if idx_r + 1 < len(v3):
                    arcs.add((r, v3[idx_r + 1]))
        _, out, inn = make_digraph(n, arcs)
        H = A1 | A2
        if not all((inn[v] & H) != 0 for v in vH):
            continue
        res = run_lane133_thm1(n, out, inn, A1, A2, A3)
        assert res is not None, "Lane 133 Thm 1 failed when d^+(r) <= 1!"
        _, _, U3, S1, S2 = res
        tested += 1
        if U3 == 0:
            cnt_u3_empty += 1
        else:
            cnt_u3_nonempty += 1
        if S1 != 0 and S2 != 0:
            cnt_both_s1_s2 += 1
        if any((out[u] >> v) & 1 and (out[v] >> u) & 1 for u in range(n) for v in range(u + 1, n)):
            cnt_digons += 1
        if any(out[v] == 0 for v in range(n)):
            cnt_sinks += 1
    print(f"[PASS] Suite 1 (Audit Lane 133 Thm 1): {tested}/{tested} exact Fraction passes "
          f"(U3=empty:{cnt_u3_empty}, U3!=empty:{cnt_u3_nonempty}, both S1&S2:{cnt_both_s1_s2}, "
          f"digons:{cnt_digons}, sinks:{cnt_sinks})")

# ---------------------------------------------------------------------------
# SUITE 2: Independent Audit of Lane 133 Theorem 2 (Triangle-Out-Degree-1)
# ---------------------------------------------------------------------------

def lift_lane133_thm2(n, out, inn, v, dist_Cprime):
    """Exact Fraction alpha-mixing lift of StrongSim(C - v) to StrongSim(C) under Lane 133 Thm 2."""
    # Verify hypotheses: N^+(v) = {x}, d^-(x) >= 2, N^+[x] cap N^-(v) != empty
    assert out[v].bit_count() == 1, "Need d^+(v) == 1"
    x = out[v].bit_length() - 1
    assert inn[x].bit_count() >= 2, "Need d^-(x) >= 2"
    witness_mask = ((1 << x) | out[x]) & inn[v]
    assert witness_mask != 0, "Need N^+[x] cap N^-(v) != empty"
    w0 = (witness_mask & -witness_mask).bit_length() - 1

    # Partition support of dist_Cprime into E_in, E_out, E_free2, E_free3
    E_in, E_out, E_free2, E_free3 = [], [], [], []
    for Qp, p in dist_Cprime:
        assert ((Qp >> v) & 1) == 0
        if Qp & inn[v]:
            E_in.append((Qp, p))
        elif (Qp >> x) & 1:
            E_out.append((Qp, p))
        else:
            # E_free: check if w0 in N^+_{C'}[Qp]
            if (nplus_closed(out, Qp) >> w0) & 1:
                E_free2.append((Qp, p))
            else:
                E_free3.append((Qp, p))

    p_in = sum(p for _, p in E_in)
    p_out = sum(p for _, p in E_out)
    p_f2 = sum(p for _, p in E_free2)
    p_f3 = sum(p for _, p in E_free3)
    p_free = p_f2 + p_f3
    assert p_in + p_out + p_free == Fraction(1)
    assert p_out <= Fraction(1, 2)
    assert p_f3 <= Fraction(1, 2)

    if p_free <= Fraction(1, 2):
        alpha = Fraction(1)
    else:
        assert p_f2 > 0
        alpha = (Fraction(1, 2) - p_f3) / p_f2
        assert Fraction(0) <= alpha < Fraction(1)

    lifted = {}
    def add_mass(Q, m):
        if m > 0:
            lifted[Q] = lifted.get(Q, Fraction(0)) + m

    for Qp, p in E_in + E_out:
        add_mass(Qp, p)
    for Qp, p in E_free3:
        add_mass(Qp | (1 << v), p)
    for Qp, p in E_free2:
        add_mass(Qp | (1 << v), alpha * p)
        add_mass(Qp, (Fraction(1) - alpha) * p)

    dist_C = list(lifted.items())
    verify_strongsim(n, out, dist_C)
    return dist_C, alpha, (w0 == x)

def build_2okp_strongsim(n, out, inn, A1, A2):
    """Exact 2-Disjoint-QK N^+-Cover StrongSim on 2-acyclic source-free digraph (Lane 104 Thm 2)."""
    X = A2 & ~nplus_open(out, A1)
    tA1 = A1 | X
    tA2 = A2 & ~X
    U = tA1 & ~nplus_open(out, tA2)
    KU = ok_acyclic(n, out, inn, U)
    K2 = ok_acyclic(n, out, inn, tA2 & ~nplus_open(out, KU))
    Q1 = KU | K2
    B1 = tA1 & ~KU
    Y0 = tA2 & ~nplus_open(out, B1)
    KY0 = ok_acyclic(n, out, inn, Y0)
    KB1 = ok_acyclic(n, out, inn, B1 & ~nplus_open(out, KY0))
    Q2 = KY0 | KB1
    return [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))]

def suite2_audit_lane133_thm2():
    rng = random.Random(13302)
    tested = 0
    cnt_digon_case = 0
    cnt_tri_case = 0
    cnt_alpha_strict = 0
    cnt_alpha_one = 0
    cnt_sinks = 0
    while tested < 200:
        m = rng.randint(5, 9)  # order of C' = C - v (2-acyclic source-free, with digons & sinks)
        A1 = 0
        A2 = 0
        for i in range(m):
            if i % 2 == 0:
                A1 |= (1 << i)
            else:
                A2 |= (1 << i)
        arcs = set()
        v1 = [i for i in range(m) if (A1 >> i) & 1]
        v2 = [i for i in range(m) if (A2 >> i) & 1]
        for pv in (v1, v2):
            for i in range(len(pv)):
                for j in range(i + 1, len(pv)):
                    if rng.random() < 0.35:
                        arcs.add((pv[i], pv[j]))
        for u in v1:
            for w in v2:
                if rng.random() < 0.45:
                    arcs.add((u, w))
                if rng.random() < 0.45:
                    arcs.add((w, u))
        # Allow an explicit sink in C' sometimes
        if rng.random() < 0.3:
            sink = m - 1
            arcs = {(a, b) for (a, b) in arcs if a != sink}
        _, out_p, inn_p = make_digraph(m, arcs)
        if not is_source_free(m, inn_p):
            continue
        dist_Cp = build_2okp_strongsim(m, out_p, inn_p, A1, A2)
        verify_strongsim(m, out_p, dist_Cp)

        # Attach new vertex v = m with N^+(v) = {x}, d^-_C(x) >= 2 (automatic since C' is sf!),
        # and N^+_C[x] cap N^-_C(v) != empty (either digon x->v or triangle v->x->u->v).
        v = m
        n = m + 1
        x = rng.randrange(m)
        arcs_C = set(arcs)
        arcs_C.add((v, x))
        if rng.random() < 0.4 or out_p[x] == 0:
            arcs_C.add((x, v))  # digon case!
        else:
            outs_x = [u for u in range(m) if (out_p[x] >> u) & 1]
            u = rng.choice(outs_x)
            arcs_C.add((u, v))  # triangle case!
        # Optionally add extra in-neighbors to v
        for w in range(m):
            if w != x and rng.random() < 0.15:
                arcs_C.add((w, v))
        _, out_C, inn_C = make_digraph(n, arcs_C)
        _, alpha, is_dig = lift_lane133_thm2(n, out_C, inn_C, v, dist_Cp)
        tested += 1
        if is_dig:
            cnt_digon_case += 1
        else:
            cnt_tri_case += 1
        if alpha < Fraction(1):
            cnt_alpha_strict += 1
        else:
            cnt_alpha_one += 1
        if any(out_C[u] == 0 for u in range(n)):
            cnt_sinks += 1

    # Also test a deliberate adversarial case where p_free > 1/2 so alpha* in (0, 1) is strictly forced!
    # C' = directed 4-cycle 0->1->2->3->0 with dist_Cp = 1/2 {0,2} + 1/2 {1,3};
    # Actually if dist_Cp puts 1/3 on {0,2}, 1/3 on {1,3}, 1/3 on {0,2}?
    # Let C' = C_6 (0->1->2->3->4->5->0), QKs {0,2,4}, {1,3,5}, {0,3}, {1,4}, {2,5}:
    # Dist: 1/3 {0,3} + 1/3 {1,4} + 1/3 {2,5} -> Pr[u in Q']=1/3 <= 1/2, Pr[u in N^+[Q']]=2/3 >= 1/2!
    # Attach v = 6 with N^+(6) = {0}, N^-(6) = {1} (triangle 6->0->1->6):
    # E_in = {{1,4}} (1/3), E_out = {{0,3}} (1/3), E_free = {{2,5}} (1/3) -> p_free = 1/3.
    # To force p_free > 1/2: use C' = C_5 (0->1->2->3->4->0), uniform over 5 QKs {i, i+2} (weight 1/5 each):
    # Pr[u in Q']=2/5 <= 1/2, Pr[u in N^+[Q']]=4/5 >= 1/2!
    # Attach v=5 with N^+(5)={0}, N^-(5)={1} (triangle 5->0->1->5):
    # {0,2},{0,3} in E_out (2/5); {1,3},{1,4} in E_in (2/5); {2,4} in E_free (1/5).
    # What about C' = C_7 (0->1->2->3->4->5->6->0) with uniform over 7 QKs {i, i+2, i+4}? No, let's take
    # C' = P_7 (0..6, steps {1,2,4}), uniform over 7 singletons {i} (weight 1/7 each):
    # Attach v=7 with N^+(7)={0}, N^-(7)={1} (triangle 7->0->1->7):
    # E_in = {{1}} (1/7), E_out = {{0}} (1/7), E_free = {{2},{3},{4},{5},{6}} (5/7 > 1/2!!)!
    # Among E_free, w0 = 1 has in-neighbors {0, 4, 6, 7}, so in C'=P_7, N^-(1) = {0, 4, 6} ->
    # E_free2 = {{4}, {6}} (2/7), E_free3 = {{2}, {3}, {5}} (3/7 <= 1/2)!
    # Exact alpha* = (1/2 - 3/7) / (2/7) = (1/14) / (2/7) = 1/4!
    arcs_p7 = [(i, (i + s) % 7) for i in range(7) for s in (1, 2, 4)]
    _, out_p7, inn_p7 = make_digraph(7, arcs_p7)
    dist_p7 = [(1 << i, Fraction(1, 7)) for i in range(7)]
    verify_strongsim(7, out_p7, dist_p7)
    arcs_p7_v = arcs_p7 + [(7, 0), (1, 7)]
    _, out_p7v, inn_p7v = make_digraph(8, arcs_p7_v)
    _, alpha_adv, is_dig_adv = lift_lane133_thm2(8, out_p7v, inn_p7v, 7, dist_p7)
    assert not is_dig_adv and alpha_adv == Fraction(1, 4), f"Expected alpha*=1/4, got {alpha_adv}"

    print(f"[PASS] Suite 2 (Audit Lane 133 Thm 2): {tested}/{tested} random + P7+v adversarial exact Fraction passes "
          f"(digon:{cnt_digon_case}, tri:{cnt_tri_case}, alpha<1:{cnt_alpha_strict}, alpha=1:{cnt_alpha_one}, "
          f"sinks:{cnt_sinks}; P7+v exact alpha*={alpha_adv})")

# ---------------------------------------------------------------------------
# SUITE 3: New Theorem A (d-Regular n=2d+2) & Theorem B (n=8 Closure)
# ---------------------------------------------------------------------------

def suite3_theorem_A_and_B():
    # Part 3A: Verify Theorem A on random d-regular oriented digraphs on n = 2d+2 for d = 1, 2, 3, 4
    rng = random.Random(2026)
    checked_A = 0
    for d in (1, 2, 3, 4):
        n = 2 * d + 2
        # Build d-regular oriented circulant on n = 2d+2 (avoiding step d+1 so matched pairs are {i, i+d+1})
        # Also test random orientations of K_{2d+2} - (d+1)K_2 with all d^- = d^+ = d!
        # Constructive: start from circulant with steps {1, 2, ..., d} (d-regular, avoids d+1!)
        steps = list(range(1, d + 1))
        arcs = [(i, (i + s) % n) for i in range(n) for s in steps]
        # Perform random 3-cycle reversals to get non-circulant d-regular oriented digraphs on K_{2d+2}-(d+1)K_2!
        for trial in range(15):
            n_, out, inn = make_digraph(n, arcs)
            # Verify d-regular
            assert all(out[v].bit_count() == d and inn[v].bit_count() == d for v in range(n))
            pairs = [(1 << i) | (1 << (i + d + 1)) for i in range(d + 1)]
            for P in pairs:
                assert is_qk(n, out, P), f"Matched pair {bin(P)} not QK!"
            dist = [(P, Fraction(1, d + 1)) for P in pairs]
            verify_strongsim(n, out, dist)
            if d <= 3:
                for i in range(d + 1):
                    for j in range(i + 1, d + 1):
                        assert (pairs[i] & pairs[j]) == 0
                        assert (nplus_closed(out, pairs[i]) | nplus_closed(out, pairs[j])) == (1 << n) - 1
            checked_A += 1
            # Reorient a random directed 3-cycle to generate a new d-regular digraph
            for _ in range(10):
                a = rng.randrange(n)
                outs_a = [b for b in range(n) if (out[a] >> b) & 1]
                if not outs_a:
                    continue
                b = rng.choice(outs_a)
                cands_c = [c for c in range(n) if ((out[b] >> c) & 1) and ((out[c] >> a) & 1)]
                if cands_c:
                    c = rng.choice(cands_c)
                    arc_set = set(arcs)
                    arc_set.remove((a, b)); arc_set.remove((b, c)); arc_set.remove((c, a))
                    arc_set.add((b, a)); arc_set.add((c, b)); arc_set.add((a, c))
                    arcs = list(arc_set)
                    break

    # Part 3B: Verify ALL 41 Type I extensions Core_C7_20arcs + 1v (N^+(7) = {0}, 1 <= d^-(7) <= 3, 0 not in N^-(7))
    core_c7_arcs = [
        (0, 1), (0, 5), (0, 6),
        (1, 2), (1, 5), (1, 6),
        (2, 0), (2, 3), (2, 6),
        (3, 0), (3, 1), (3, 4),
        (4, 1), (4, 2),
        (5, 2), (5, 3), (5, 4),
        (6, 3), (6, 4), (6, 5),
    ]
    _, c7_out, c7_inn = make_digraph(7, core_c7_arcs)
    assert len(core_c7_arcs) == 20
    assert c7_inn[0].bit_count() == 2 and all(c7_inn[v].bit_count() == 3 for v in range(1, 7))
    # Confirm Core_C7_20arcs is NOT 2-acyclic
    assert not any(
        is_acyclic(7, c7_inn, (s << 1) | 1) and is_acyclic(7, c7_inn, 127 & ~((s << 1) | 1))
        for s in range(64)
    ), "Core_C7_20arcs must be non-2-acyclic"

    ext_count = 0
    for in7 in range(1, 128):
        if in7 & 1:
            continue  # 7 -> 0 so not 0 -> 7
        pc = in7.bit_count()
        if pc < 1 or pc > 3:
            continue
        arcs8 = list(core_c7_arcs) + [(7, 0)] + [(u, 7) for u in range(1, 7) if (in7 >> u) & 1]
        _, out8, inn8 = make_digraph(8, arcs8)
        assert is_sc(8, out8, inn8)
        # Find an explicit 2-Disjoint-QK N^+-Cover
        qks = []
        for mask in range(1, 256):
            if is_qk(8, out8, mask):
                qks.append(mask)
        found_pair = None
        for i in range(len(qks)):
            c1 = nplus_closed(out8, qks[i])
            for j in range(i + 1, len(qks)):
                if (qks[i] & qks[j]) == 0 and (c1 | nplus_closed(out8, qks[j])) == 255:
                    found_pair = (qks[i], qks[j])
                    break
            if found_pair:
                break
        assert found_pair is not None, f"Type I extension {bin(in7)} has no 2-cover!"
        verify_strongsim(8, out8, [(found_pair[0], Fraction(1, 2)), (found_pair[1], Fraction(1, 2))])
        ext_count += 1
    assert ext_count == 41
    print(f"[PASS] Suite 3 (Thm A d-reg n=2d+2 & Thm B Type I): {checked_A}/60 d-regular (d=1..4) StrongSim + "
          f"{ext_count}/41 Core_C7_20arcs+1v exact 2-Disjoint-QK N^+-Cover & StrongSim passes")

# ---------------------------------------------------------------------------
# SUITE 4: Target 2 — Clean k-Seed Reduction Lemma & Delta^+<=6 Witnesses
# ---------------------------------------------------------------------------

def verify_clean_kseed(n, out, inn, A):
    full = (1 << n) - 1
    assert is_indep(out, A)
    k = A.bit_count()
    W = nplus_closed(out, A)
    H0 = full & ~W
    S = 0
    for w in range(n):
        if ((H0 >> w) & 1) and (inn[w] & H0) == 0:
            S |= (1 << w)
    H1 = H0 & ~S
    # Condition 1: H1 source-free
    for w in range(n):
        if ((H1 >> w) & 1) and (inn[w] & H1) == 0:
            return False
    # Condition 2: N^-(A) cap H1 == empty
    inA = 0
    for a in range(n):
        if (A >> a) & 1:
            inA |= inn[a]
    if (inA & H1) != 0:
        return False
    # Condition 3: |W| + |S| >= 2k
    if (W | S).bit_count() < 2 * k:
        return False
    return True

def suite4_target2_clean_2seed():
    # Witness 1: Bip3reg(side=4, digons) + 3p(matched-hub), n = 32, sink-free Delta^+ = 6
    arcs_B = []
    for i in range(4):
        for j in range(4):
            if i != j:
                arcs_B.append((i, 4 + j))
                arcs_B.append((4 + j, i))
    for h in range(8):
        for k in range(3):
            arcs_B.append((h, 8 + 3 * h + k))
    for i in range(4):
        for k in range(3):
            arcs_B.append((8 + 3 * i + k, 4 + i))
            arcs_B.append((8 + 3 * (4 + i) + k, i))
    nB, outB, innB = make_digraph(32, arcs_B)
    assert is_sc(nB, outB, innB)
    assert max(outB[v].bit_count() for v in range(nB)) == 6
    assert min(outB[v].bit_count() for v in range(nB)) == 1
    # Verify A = {0, 4} is a clean 2-seed AND in fact a QK of size 2 <= 16!
    A04 = (1 << 0) | (1 << 4)
    assert verify_clean_kseed(nB, outB, innB, A04)
    assert is_qk(nB, outB, A04)
    clean_B = sum(
        1 for u in range(nB) for v in range(u + 1, nB)
        if not (((outB[u] >> v) & 1) or ((outB[v] >> u) & 1))
        and verify_clean_kseed(nB, outB, innB, (1 << u) | (1 << v))
    )
    assert clean_B == 40

    # Witness 2: Cay(Z_12, {1, 3, 7}) + 3p, n = 48, sink-free Delta^+ = 6
    arcs_C = []
    for i in range(12):
        for s in (1, 3, 7):
            arcs_C.append((i, (i + s) % 12))
        for k in range(3):
            p = 12 + 3 * i + k
            arcs_C.append((i, p))
            arcs_C.append((p, (i + 2 + 2 * k) % 12))
    nC, outC, innC = make_digraph(48, arcs_C)
    assert is_sc(nC, outC, innC)
    assert max(outC[v].bit_count() for v in range(nC)) == 6
    clean_C = sum(
        1 for u in range(nC) for v in range(u + 1, nC)
        if not (((outC[u] >> v) & 1) or ((outC[v] >> u) & 1))
        and verify_clean_kseed(nC, outC, innC, (1 << u) | (1 << v))
    )
    assert clean_C == 6
    print(f"[PASS] Suite 4 (Target 2 Clean 2-Seed Lemma): Bip3reg(4)+3p(matched) n=32 has {clean_B} clean 2-seeds "
          f"({{0,4}} is QK of size 2<=16); Cay(Z_12,{{1,3,7}})+3p n=48 has {clean_C} clean 2-seeds")

if __name__ == "__main__":
    suite1_audit_lane133_thm1()
    suite2_audit_lane133_thm2()
    suite3_theorem_A_and_B()
    suite4_target2_clean_2seed()
    print("ALL 4 EXACT VERIFICATION SUITES PASSED (exit 0).")
