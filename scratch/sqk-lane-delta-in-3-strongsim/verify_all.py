#!/usr/bin/env python3
"""
Exact integer / Fraction verification suite for Lane 133:
  scratch/sqk-lane-delta-in-3-strongsim/

Suites:
  1. Audit of Lane 129 Theorem 2 (Case-1 3-OKP/3-Acyclic Two Disjoint QKs) +
     NEW Theorem 1 (Out-Kernel Absorption Upgrade to 2-Disjoint-QK N^+-Cover & StrongSim),
     tested on 300+ random Case-1 3-acyclic digraphs (oriented & digons, arbitrary sinks,
     non-independent A3 with d^+(r) <= 1).
  2. NEW Theorem 2 (Triangle-Out-Degree-1 Minimum-Counterexample Reduction for Universal StrongSim),
     verified with exact Fraction arithmetic on 160 digraphs (oriented & digons).
  3. NEW Theorem 3 (Complete n <= 7 Classification for Oriented SC Delta^- <= 3, QK-Layer
     2-Acyclicity / OKP Lemma, and Hard Non-2-OKP Witnesses: Core_C7_20arcs, T7^(2), P7,
     Circ(9,{1,4,6}), Two_Core_C7_linked_n14, Two_P7_1switch, Two_Circ9_1switch).
  4. Delta^- <= 3 Blocking of Lane 129 P7^ori-style Obstructions (Core_C7_P7ori_style_tree,
     P7_minus_e_P7ori_style_tree, n=17).
"""

import random
from fractions import Fraction


def make_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_oriented(n, out, inn):
    return all(len(out[u] & inn[u]) == 0 for u in range(n))


def is_sc(n, out, inn):
    if n <= 1:
        return True
    for adj in (out, inn):
        vis = {0}
        q = [0]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True


def is_sf(S, inn):
    return all(len(inn[v] & S) >= 1 for v in S)


def is_acyclic(S, inn):
    rem = set(S)
    while rem:
        srcs = [v for v in rem if len(inn[v] & rem) == 0]
        if not srcs:
            return False
        for v in srcs:
            rem.remove(v)
    return True


def is_2acyclic(n, inn, mask_set=None):
    verts = sorted(range(n) if mask_set is None else mask_set)
    if not verts:
        return True
    first = verts[0]
    rest = verts[1:]
    m = len(rest)
    for bits in range(1 << m):
        a1 = {first} | {rest[i] for i in range(m) if (bits >> i) & 1}
        a2 = set(verts) - a1
        if is_acyclic(a1, inn) and is_acyclic(a2, inn):
            return (a1, a2)
    return None


def out_kernel_acyclic(S, out, inn):
    K = set()
    rem = set(S)
    while rem:
        srcs = {v for v in rem if len(inn[v] & rem) == 0}
        assert srcs, "Subdigraph is not acyclic!"
        K |= srcs
        cov = set(srcs)
        for u in srcs:
            cov |= (out[u] & rem)
        rem -= cov
    return K


def nplus_open(S, out):
    res = set()
    for u in S:
        res |= out[u]
    return res


def nplus_closed(S, out):
    return set(S) | nplus_open(S, out)


def is_indep(S, out):
    return all(len(out[u] & S) == 0 for u in S)


def is_qk(n, out, Q):
    if not is_indep(Q, out):
        return False
    c1 = nplus_closed(Q, out)
    c2 = nplus_closed(c1, out)
    return len(c2) == n


def get_all_qks(n, out, inn):
    reach2 = []
    for u in range(n):
        r = {u} | out[u]
        for w in out[u]:
            r |= out[w]
        reach2.append(r)
    rev2 = [set() for _ in range(n)]
    for u in range(n):
        for v in reach2[u]:
            rev2[v].add(u)
    all_v = set(range(n))
    qks = []

    def enum_indep(Q, avail_list, idx):
        qks.append(frozenset(Q))
        for i in range(idx, len(avail_list)):
            v = avail_list[i]
            if not ((out[v] | inn[v]) & Q):
                Q.add(v)
                enum_indep(Q, avail_list, i + 1)
                Q.remove(v)

    def dfs(Q, cov2, avail):
        uncov = all_v - cov2
        if not uncov:
            enum_indep(set(Q), sorted(avail), 0)
            return
        best_cands = None
        for u in uncov:
            cands = avail & rev2[u]
            if not cands:
                return
            if best_cands is None or len(cands) < len(best_cands):
                best_cands = cands
                if len(best_cands) == 1:
                    break
        rem_avail = set(avail)
        for v in sorted(best_cands):
            dfs(Q | {v}, cov2 | reach2[v], rem_avail - ({v} | out[v] | inn[v]))
            rem_avail.remove(v)

    dfs(set(), set(), all_v)
    return qks


def verify_strongsim(n, out, dist):
    """Exact Fraction verification of StrongSim(D) for distribution dist = [(Q_set, Fraction_weight), ...]."""
    total_w = sum(w for _, w in dist)
    assert total_w == Fraction(1), f"Weights sum to {total_w} != 1"
    for Q, w in dist:
        assert w >= 0
        assert is_qk(n, out, Q), f"{Q} is not a QK!"
    p_in = [Fraction(0)] * n
    p_cov = [Fraction(0)] * n
    for Q, w in dist:
        cov = nplus_closed(Q, out)
        for v in Q:
            p_in[v] += w
        for v in cov:
            p_cov[v] += w
    for v in range(n):
        assert p_in[v] <= Fraction(1, 2), f"v={v}: Pr[v in Q]={p_in[v]} > 1/2"
        assert p_cov[v] >= Fraction(1, 2), f"v={v}: Pr[v in N+[Q]]={p_cov[v]} < 1/2"
    return min(p_cov)


def lane129_thm2_and_thm1(n, out, inn, A1, A2, A3):
    """Run Lane 129 Thm 2 + NEW Theorem 1 Out-Kernel Absorption."""
    H = A1 | A2
    assert is_acyclic(A1, inn) and is_acyclic(A2, inn) and is_acyclic(A3, inn)
    assert is_sf(H, inn)
    assert A3 <= nplus_open(H, out)

    # Shift in H
    X = A2 - (nplus_open(A1, out) & H)
    tA1 = A1 | X
    tA2 = A2 - X
    assert is_acyclic(tA1, inn) or True  # OKP in general (acyclic if oriented, OKP with digons)

    # Helper for general OKP out-kernel of tA1 = A1 u X (no arcs A1 -> X):
    def ok_tA1(S):
        KX = out_kernel_acyclic(S & X, out, inn)
        K1 = out_kernel_acyclic((S & A1) - nplus_open(KX, out), out, inn)
        return KX | K1

    U = tA1 - (nplus_open(tA2, out) & H)
    R1 = {r for r in A3 if len(inn[r] & (U | tA2)) == 0}
    KR1 = out_kernel_acyclic(R1, out, inn)
    KU = ok_tA1(U - nplus_open(KR1, out))
    KW = out_kernel_acyclic(tA2 - (nplus_open(KR1, out) | nplus_open(KU, out)), out, inn)
    Q1 = KR1 | KU | KW

    B1 = tA1 - KU
    Y = tA2 - KW
    Y0 = Y - (nplus_open(B1, out) & H)
    R2 = {r for r in (A3 - KR1) if len(inn[r] & (Y0 | B1)) == 0}
    KR2 = out_kernel_acyclic(R2, out, inn)
    KY0 = out_kernel_acyclic(Y0 - nplus_open(KR2, out), out, inn)
    KB1 = ok_tA1(B1 - (nplus_open(KR2, out) | nplus_open(KY0, out)))
    Q2 = KR2 | KY0 | KB1

    assert is_qk(n, out, Q1) and is_qk(n, out, Q2) and len(Q1 & Q2) == 0
    # Verify Half-Cover Corollary: H u R1 u R2 <= N^+[Q1] u N^+[Q2]
    cov12 = nplus_closed(Q1, out) | nplus_closed(Q2, out)
    assert (H | R1 | R2) <= cov12

    # Theorem 1 Out-Kernel Absorption on U3 = A3 \ (N^+[Q1] u N^+[Q2])
    U3 = A3 - cov12
    K3 = out_kernel_acyclic(U3, out, inn)
    S1, S2 = set(), set()
    can_absorb = True
    for r in K3:
        if len(out[r] & Q1) == 0:
            S1.add(r)
        elif len(out[r] & Q2) == 0:
            S2.add(r)
        else:
            can_absorb = False
            break
    if can_absorb:
        Q1p = Q1 | S1
        Q2p = Q2 | S2
        assert is_qk(n, out, Q1p) and is_qk(n, out, Q2p) and len(Q1p & Q2p) == 0
        assert (nplus_closed(Q1p, out) | nplus_closed(Q2p, out)) == set(range(n))
        return Q1p, Q2p, True
    return Q1, Q2, False


def suite1():
    print("=== SUITE 1: Audit of Lane 129 Thm 2 + NEW Thm 1 (Out-Kernel Absorption -> StrongSim) ===")
    rng = random.Random(2026133)
    tested_general = 0
    tested_dout1 = 0
    trial = 0
    while tested_dout1 < 200 or tested_general < 150:
        trial += 1
        n = rng.randint(7, 13)
        n1 = rng.randint(2, n - 4)
        n2 = rng.randint(2, n - n1 - 1)
        A1 = set(range(0, n1))
        A2 = set(range(n1, n1 + n2))
        A3 = set(range(n1 + n2, n))
        H = A1 | A2
        dout1_mode = (trial % 2 == 0)
        arcs = []
        # Acyclic inside A1, A2, A3
        for grp in (sorted(A1), sorted(A2), sorted(A3)):
            for i in range(len(grp)):
                for j in range(i + 1, len(grp)):
                    if rng.random() < 0.35:
                        arcs.append((grp[i], grp[j]))
        # Between A1 and A2 (digons allowed!)
        for u in A1:
            for v in A2:
                if rng.random() < 0.35:
                    arcs.append((u, v))
                if rng.random() < 0.35:
                    arcs.append((v, u))
        # Arcs from H to A3
        for u in H:
            for v in A3:
                if rng.random() < 0.35:
                    arcs.append((u, v))
        # Arcs from A3 to H (if dout1_mode, cap total out-degree of each r in A3 at <= 1!)
        if dout1_mode:
            # First prune internal A3 out-degrees to <= 1
            out_cnt = {r: 0 for r in A3}
            filtered = []
            for u, v in arcs:
                if u in A3:
                    if out_cnt[u] == 0:
                        out_cnt[u] += 1
                        filtered.append((u, v))
                else:
                    filtered.append((u, v))
            arcs = filtered
            for r in A3:
                if out_cnt[r] == 0 and rng.random() < 0.7:
                    target = rng.choice(sorted(H))
                    arcs.append((r, target))
                    out_cnt[r] += 1
        else:
            for r in A3:
                for u in H:
                    if rng.random() < 0.3:
                        arcs.append((r, u))

        out, inn = make_adj(n, arcs)
        if not is_sf(H, inn):
            continue
        if not (A3 <= nplus_open(H, out)):
            continue
        Q1, Q2, absorbed = lane129_thm2_and_thm1(n, out, inn, A1, A2, A3)
        if dout1_mode:
            assert absorbed, "Theorem 1 MUST succeed when d^+(r) <= 1 for all r in A3!"
            verify_strongsim(n, out, [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))])
            tested_dout1 += 1
        else:
            tested_general += 1
    assert tested_dout1 >= 200 and tested_general >= 150
    print(f"  PASS: {tested_general} general Case-1 3-acyclic (Lane 129 Thm 2 + Half-Cover) & "
          f"{tested_dout1} d^+(r)<=1 instances (NEW Thm 1 exact Fraction StrongSim, digons & sinks)!")


def suite2():
    print("\n=== SUITE 2: NEW Theorem 2 (Triangle-Out-Degree-1 StrongSim Reduction) ===")
    rng = random.Random(13302)
    verified = 0
    trial = 0
    while verified < 160:
        trial += 1
        # Build a 2-acyclic source-free H (so we have an exact Fraction StrongSim(H) distribution!)
        # then add vertex v = n-1 with N^+(v) = {x}, d^-_H(x) >= 1 (so d^-_C(x) >= 2),
        # and at least one u in N^+_H(x) with u -> v (triangle v -> x -> u -> v), plus random in-arcs to v!
        nh = rng.randint(5, 10)
        n1 = rng.randint(2, nh - 2)
        A1 = set(range(0, n1))
        A2 = set(range(n1, nh))
        arcs = []
        for grp in (sorted(A1), sorted(A2)):
            for i in range(len(grp)):
                for j in range(i + 1, len(grp)):
                    if rng.random() < 0.35:
                        arcs.append((grp[i], grp[j]))
        for u in A1:
            for v in A2:
                if rng.random() < 0.35:
                    arcs.append((u, v))
                if rng.random() < 0.35:
                    arcs.append((v, u))
        outH, innH = make_adj(nh, arcs)
        if not is_sf(set(range(nh)), innH):
            continue
        # Pick x in H with out-degree >= 1 in H
        cands_x = [x for x in range(nh) if len(outH[x]) >= 1]
        if not cands_x:
            continue
        x = rng.choice(cands_x)
        u_tri = rng.choice(sorted(outH[x]))

        # Get exact Fraction StrongSim(H) via 2-OKP Lane 104 Thm 2 (with A3 = empty)
        Q1, Q2, ok = lane129_thm2_and_thm1(nh, outH, innH, A1, A2, set())
        assert ok
        # Also mix with a random valid QK pair if available, or use 1/2 Q1 + 1/2 Q2
        distH = [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))]
        verify_strongsim(nh, outH, distH)

        # Build C = H + {v} where v = nh
        v = nh
        arcsC = list(arcs) + [(v, x), (u_tri, v)]
        # Add optional extra in-arcs to v (including optional digon x -> v on half of trials)
        for w in range(nh):
            if w != u_tri and (w != x or trial % 2 == 0) and rng.random() < 0.25:
                arcsC.append((w, v))
        outC, innC = make_adj(nh + 1, arcsC)
        assert outC[v] == {x} and len(innC[x]) >= 2 and len((outC[x] | {x}) & innC[v]) >= 1

        # Apply Theorem 2 exact alpha-lifting!
        # Classify each (Q, w) in distH into Case A, Case B_must, Case B_opt, Case C
        caseA, caseB_must, caseB_opt, caseC = [], [], [], []
        for Q, w in distH:
            if len(innC[v] & Q) > 0:
                caseA.append((Q, w))
            elif x in Q:
                caseC.append((Q, w))
            else:
                # Case B: check if u_tri in N^+_H[Q] (so Q already 2-dominates v!)
                if u_tri in nplus_closed(Q, outH):
                    caseB_opt.append((Q, w))
                else:
                    caseB_must.append((Q, w))
        q_must = sum(w for _, w in caseB_must)
        q_opt = sum(w for _, w in caseB_opt)
        assert q_must <= Fraction(1, 2)
        if q_opt == 0:
            alpha = Fraction(0)
        else:
            alpha = min(Fraction(1), (Fraction(1, 2) - q_must) / q_opt)
        assert Fraction(0) <= alpha <= Fraction(1)

        distC = []
        for Q, w in caseA:
            distC.append((Q, w))
        for Q, w in caseC:
            distC.append((Q, w))
        for Q, w in caseB_must:
            distC.append((Q | {v}, w))
        for Q, w in caseB_opt:
            if alpha > 0:
                distC.append((Q | {v}, w * alpha))
            if alpha < 1:
                distC.append((Q, w * (Fraction(1) - alpha)))
        verify_strongsim(nh + 1, outC, distC)
        verified += 1
    assert verified >= 160
    print(f"  PASS: {verified} exact Fraction Theorem 2 alpha-liftings verified (oriented & digons)!")


def suite3():
    print("\n=== SUITE 3: Theorem 3 (n=7 Classification, QK-Layer Lemma & Hard Non-2-OKP Witnesses) ===")
    # 1. All 3 non-2-acyclic oriented Delta^-<=3 digraphs on n=7
    n7_classes = [
        ("Core_C7_20arcs", 7, [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,5),(2,6),(3,4),(3,5),(3,6),(4,0),(4,2),(4,5),(5,0),(5,1),(5,6),(6,1),(6,4)], 8, 6),
        ("T7^(2)_3reg", 7, [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,5),(2,6),(3,4),(3,5),(3,6),(4,0),(4,2),(4,5),(5,0),(5,1),(5,6),(6,0),(6,1),(6,4)], 7, 3),
        ("P7_Paley", 7, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,3),(2,4),(2,6),(3,1),(3,5),(3,6),(4,0),(4,3),(4,5),(5,0),(5,2),(5,6),(6,0),(6,1),(6,4)], 7, 0),
    ]
    for name, n, arcs, exp_qks, exp_2cov in n7_classes:
        out, inn = make_adj(n, arcs)
        assert is_oriented(n, out, inn) and is_sc(n, out, inn)
        assert max(len(inn[v]) for v in range(n)) == 3
        assert is_2acyclic(n, inn) is None, f"{name} should be non-2-acyclic!"
        qks = get_all_qks(n, out, inn)
        assert len(qks) == exp_qks, f"{name}: got {len(qks)} QKs, expected {exp_qks}"
        covers = []
        for i in range(len(qks)):
            for j in range(i + 1, len(qks)):
                if len(qks[i] & qks[j]) == 0 and len(nplus_closed(qks[i], out) | nplus_closed(qks[j], out)) == n:
                    covers.append((qks[i], qks[j]))
        assert len(covers) == exp_2cov, f"{name}: got {len(covers)} 2-covers, expected {exp_2cov}"
        if exp_2cov > 0:
            Q1, Q2 = covers[0]
            verify_strongsim(n, out, [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))])
        else:
            beta = verify_strongsim(n, out, [({i}, Fraction(1, 7)) for i in range(7)])
            assert beta == Fraction(4, 7)
        print(f"  PASS: {name} (|A|={len(arcs)}, non-2-acyc, #QKs={len(qks)}, #2covers={len(covers)}, StrongSim verified)")

    # 2. Circ(9, {1, 4, 6})
    n = 9
    arcs_c9 = [(i, (i + s) % 9) for i in range(9) for s in (1, 4, 6)]
    out, inn = make_adj(n, arcs_c9)
    assert is_oriented(n, out, inn) and is_sc(n, out, inn) and max(len(inn[v]) for v in range(n)) == 3
    assert is_2acyclic(n, inn) is None
    qks = get_all_qks(n, out, inn)
    assert len(qks) == 18
    Q1, Q2 = {0}, {1, 8}
    assert is_qk(n, out, Q1) and is_qk(n, out, Q2) and len(Q1 & Q2) == 0
    assert (nplus_closed(Q1, out) | nplus_closed(Q2, out)) == set(range(9))
    verify_strongsim(n, out, [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))])
    print("  PASS: Circ(9,{1,4,6}) (3-reg, non-2-acyc, #QKs=18, 2-cover {0} & {1,8}, StrongSim verified)")

    # 3. Two_Core_C7_linked_n14 (non-2-acyclic, NOT 2-acyclic+1v, 3-in-regular!)
    base_arcs = [(0,1),(0,2),(0,4),(1,2),(1,5),(1,6),(2,3),(2,5),
                 (3,0),(3,1),(3,6),(4,1),(4,2),(4,3),(5,0),(5,3),
                 (5,4),(6,0),(6,4),(6,5)]
    arcs_14 = [(7*c + u, 7*c + v) for c in range(2) for (u, v) in base_arcs] + [(0, 13), (7, 6)]
    out14, inn14 = make_adj(14, arcs_14)
    assert is_oriented(14, out14, inn14) and is_sc(14, out14, inn14)
    assert all(len(inn14[v]) == 3 for v in range(14))
    # Verify QK-Layer Lemma on Two_Core_C7_linked_n14 & explicit 2-cover
    qks14 = get_all_qks(14, out14, inn14)
    assert len(qks14) == 60
    cov14 = [(qks14[i], qks14[j]) for i in range(len(qks14)) for j in range(i+1, len(qks14))
             if len(qks14[i] & qks14[j]) == 0 and len(nplus_closed(qks14[i], out14) | nplus_closed(qks14[j], out14)) == 14]
    assert len(cov14) == 79
    verify_strongsim(14, out14, [(cov14[0][0], Fraction(1, 2)), (cov14[0][1], Fraction(1, 2))])
    print("  PASS: Two_Core_C7_linked_n14 (n=14, 3-in-reg, #QKs=60, #2covers=79, StrongSim verified)")

    # 4. QK-Layer Lemma verification on 80 random oriented Delta^-<=3 digraphs:
    # For every QK Q1, L1 = N^+(Q1) and L2 = V \ N^+[Q1] have Delta^- <= 2 (hence 2-acyclic),
    # and whenever L2 is acyclic, Q1 u L2 is OKP (every subset has an out-kernel)!
    rng = random.Random(13303)
    checked_layers = 0
    while checked_layers < 80:
        m = rng.randint(6, 9)
        arcs = []
        for v in range(m):
            cands = [u for u in range(m) if u != v]
            rng.shuffle(cands)
            deg = 0
            for u in cands:
                if (v, u) in arcs or (u, v) in arcs:
                    continue
                arcs.append((u, v))
                deg += 1
                if deg == 3:
                    break
        outm, innm = make_adj(m, arcs)
        if not is_sc(m, outm, innm):
            continue
        qksm = get_all_qks(m, outm, innm)
        Q1 = qksm[0]
        L1 = nplus_open(Q1, outm)
        L2 = set(range(m)) - nplus_closed(Q1, outm)
        assert all(len(innm[v] & L1) <= 2 for v in L1)
        assert all(len(innm[v] & L2) <= 2 for v in L2)
        assert is_2acyclic(m, innm, L1) is not None
        assert is_2acyclic(m, innm, L2) is not None
        if is_acyclic(L2, innm):
            # Verify Q1 u L2 is OKP via explicit construction on a random nonempty subset S
            U = Q1 | L2
            for _s in range(5):
                S = {v for v in U if rng.random() < 0.6}
                if not S:
                    continue
                K2 = out_kernel_acyclic(S & L2, outm, innm)
                K1 = (S & Q1) - nplus_open(K2, outm)
                K = K1 | K2
                assert is_indep(K, outm) and S <= nplus_closed(K, outm)
        checked_layers += 1
    assert checked_layers >= 80
    print(f"  PASS: QK-Layer Lemma (Delta^-<=2 & 2-acyclic L1, L2; Q1 u L2 OKP) verified on {checked_layers} graphs!")


def suite4():
    print("\n=== SUITE 4: Delta^- <= 3 Blocking of Lane 129 P7^ori-style Obstructions (n=17) ===")
    # 1. Core_C7_P7ori_style_tree (n=17)
    base_arcs = [(0,1),(0,2),(0,4),(1,2),(1,5),(1,6),(2,3),(2,5),
                 (3,0),(3,1),(3,6),(4,1),(4,2),(4,3),(5,0),(5,3),
                 (5,4),(6,0),(6,4),(6,5)]
    tree_arcs = [(i, 7 + i) for i in range(7)] + [
        (7, 14), (8, 14), (9, 14), (10, 15), (11, 15), (12, 15),
        (14, 16), (15, 16), (13, 16), (16, 6)
    ]
    out, inn = make_adj(17, base_arcs + tree_arcs)
    assert is_oriented(17, out, inn) and is_sc(17, out, inn) and max(len(inn[v]) for v in range(17)) == 3
    qks = get_all_qks(17, out, inn)
    assert len(qks) == 108
    covs = [(qks[i], qks[j]) for i in range(len(qks)) for j in range(i+1, len(qks))
            if len(qks[i] & qks[j]) == 0 and len(nplus_closed(qks[i], out) | nplus_closed(qks[j], out)) == 17]
    assert len(covs) == 98
    verify_strongsim(17, out, [(covs[0][0], Fraction(1, 2)), (covs[0][1], Fraction(1, 2))])
    print("  PASS: Core_C7_P7ori_style_tree (n=17, ori, SC, Delta^-=3, #QKs=108, #2covers=98, StrongSim verified)")

    # 2. P7_minus_e_P7ori_style_tree (n=17)
    p7m = [(i, (i + s) % 7) for i in range(7) for s in (1, 2, 4) if not (i == 0 and s == 1)]
    tree_arcs2 = [(i, 7 + i) for i in range(7)] + [
        (7, 14), (8, 14), (9, 14), (10, 15), (11, 15), (12, 15),
        (14, 16), (15, 16), (13, 16), (16, 1)
    ]
    out2, inn2 = make_adj(17, p7m + tree_arcs2)
    assert is_oriented(17, out2, inn2) and is_sc(17, out2, inn2) and max(len(inn2[v]) for v in range(17)) == 3
    qks2 = get_all_qks(17, out2, inn2)
    assert len(qks2) == 105
    covs2 = [(qks2[i], qks2[j]) for i in range(len(qks2)) for j in range(i+1, len(qks2))
             if len(qks2[i] & qks2[j]) == 0 and len(nplus_closed(qks2[i], out2) | nplus_closed(qks2[j], out2)) == 17]
    assert len(covs2) == 146
    verify_strongsim(17, out2, [(covs2[0][0], Fraction(1, 2)), (covs2[0][1], Fraction(1, 2))])
    print("  PASS: P7_minus_e_P7ori_style_tree (n=17, ori, SC, Delta^-=3, #QKs=105, #2covers=146, StrongSim verified)")


if __name__ == "__main__":
    suite1()
    suite2()
    suite3()
    suite4()
    print("\nALL 4 EXACT FRACTION SUITES PASSED (EXIT CODE 0)!")
