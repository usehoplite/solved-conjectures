#!/usr/bin/env python3
"""Exact integer / Fraction verification for Lane 119: Universal Sim(D) & StrongSim(D)."""

from fractions import Fraction
import random


def check_is_qk(n, out_adj, Q):
    """Verify Q is an independent set and every vertex is within distance <= 2 of Q."""
    Qset = set(Q)
    for u in Qset:
        for v in out_adj[u]:
            if v in Qset:
                return False, f"Not independent: {u}->{v}"
    d1 = set(Qset)
    for u in Qset:
        d1.update(out_adj[u])
    d2 = set(d1)
    for u in d1:
        d2.update(out_adj[u])
    if len(d2) != n:
        return False, f"Uncovered vertices: {set(range(n)) - d2}"
    return True, d1


def verify_strong_sim_dist(name, n, out_adj, dist, min_beta_expected=Fraction(1, 2)):
    """Verify exact Fraction distribution over QKs satisfies StrongSim(D) with margin >= min_beta_expected."""
    assert sum(p for _, p in dist) == Fraction(1), f"{name}: probs do not sum to 1"
    p_in = [Fraction(0)] * n
    p_cov = [Fraction(0)] * n
    exp_sz = Fraction(0)
    for Q, p in dist:
        assert p > 0
        ok, d1 = check_is_qk(n, out_adj, Q)
        assert ok, f"{name}: invalid QK {Q}: {d1}"
        exp_sz += p * len(Q)
        for v in Q:
            p_in[v] += p
        for v in d1:
            p_cov[v] += p
    min_not_in = min(Fraction(1) - x for x in p_in)
    min_cov = min(p_cov)
    beta_strong = min(min_not_in, min_cov)
    beta_sim = min(Fraction(1) - exp_sz / n, min_cov)
    assert beta_strong >= min_beta_expected, (
        f"{name}: beta_strong={beta_strong} < {min_beta_expected}"
    )
    assert beta_sim >= min_beta_expected, (
        f"{name}: beta_sim={beta_sim} < {min_beta_expected}"
    )
    return beta_sim, beta_strong


def make_C(k):
    return k, [{(i + 1) % k} for i in range(k)]


def make_T5():
    return 5, [{(i + 1) % 5, (i + 2) % 5} for i in range(5)]


def make_P7():
    return 7, [{(i + 1) % 7, (i + 2) % 7, (i + 4) % 7} for i in range(7)]


def make_Km_dig(m):
    return m, [{j for j in range(m) if j != i} for i in range(m)]


def make_T_circ(k):
    n = 2 * k + 1
    return n, [{(i + d) % n for d in range(1, k + 1)} for i in range(n)]


def suite_1_extremals():
    print("=== Suite 1: Exact Extremal Digraphs (C_4, P_7, T_9^circ, T_9^ext) ===")
    # 1. C_4: exact beta_sim = beta_strong = 1/2
    n, adj = make_C(4)
    dist_c4 = [({0, 2}, Fraction(1, 2)), ({1, 3}, Fraction(1, 2))]
    bs, bst = verify_strong_sim_dist("C_4", n, adj, dist_c4, Fraction(1, 2))
    assert bs == Fraction(1, 2) and bst == Fraction(1, 2)
    # Dual certificate for C_4: every QK has size 2, so 1 - |Q|/4 = 1/2 (dual weight 1 on size row)
    print(f"  C_4 (n=4, ori, SC, sink-free): exact beta_sim={bs}, beta_strong={bst} [PASS]")

    # 2. P_7: exact beta_sim = beta_strong = 4/7
    n, adj = make_P7()
    dist_p7 = [({i}, Fraction(1, 7)) for i in range(7)]
    bs, bst = verify_strong_sim_dist("P_7", n, adj, dist_p7, Fraction(4, 7))
    assert bs == Fraction(4, 7) and bst == Fraction(4, 7)
    print(f"  P_7 (n=7, ori, SC, sink-free): exact beta_sim={bs}, beta_strong={bst} [PASS]")

    # 3. T_{2k+1}^circ for k=4 (n=9): exact beta = 5/9
    n, adj = make_T_circ(4)
    dist_t9 = [({i}, Fraction(1, 9)) for i in range(9)]
    bs, bst = verify_strong_sim_dist("T_9^circ", n, adj, dist_t9, Fraction(5, 9))
    assert bs == Fraction(5, 9) and bst == Fraction(5, 9)
    print(f"  T_9^circ (n=9, ori, SC, sink-free): exact beta_sim={bs}, beta_strong={bst} [PASS]")

    # 4. SA-discovered extremal 9-vertex tournament T_9^ext: exact beta = 9/16 < 4/7
    arcs_t9ext = [
        (0,3),(0,4),(0,5),(0,6),
        (1,0),(1,4),(1,5),(1,7),
        (2,0),(2,1),(2,6),(2,7),(2,8),
        (3,1),(3,2),(3,6),(3,8),
        (4,2),(4,3),(4,7),(4,8),
        (5,2),(5,3),(5,4),
        (6,1),(6,4),(6,5),(6,8),
        (7,0),(7,3),(7,5),(7,6),
        (8,0),(8,1),(8,5),(8,7),
    ]
    n = 9
    adj = [set() for _ in range(n)]
    for u, v in arcs_t9ext:
        adj[u].add(v)
    assert len(arcs_t9ext) == 36
    # Verify exact dual w* proving max_{k in K} w*(N^+[k]) = 9/16!
    w_star = [Fraction(x, 32) for x in [2, 4, 4, 5, 3, 6, 2, 3, 3]]
    assert sum(w_star) == Fraction(1)
    kings = []
    for k in range(n):
        ok, d1 = check_is_qk(n, adj, {k})
        if ok:
            kings.append((k, d1))
            val = sum(w_star[v] for v in d1)
            assert val <= Fraction(9, 16), f"king {k} has val {val} > 9/16"
    assert len(kings) == 9
    # Primal distribution achieving exact 9/16 (solve via exact rational Gaussian elimination on active kings)
    # Active kings with w*(N^+[k]) == 9/16:
    tight_kings = [k for k, d1 in kings if sum(w_star[v] for v in d1) == Fraction(9, 16)]
    # Verify exact primal weights found by rational linear algebra:
    # Let's solve M x = 1 over Q using exact Fraction Gaussian elimination on tight_kings
    # Here all 9 vertices are tight with all 9 kings!
    A = [[Fraction(1 if (v == k or v in adj[k]) else 0) for k in range(n)] for v in range(n)]
    b = [Fraction(1) for _ in range(n)]
    # Solve A x = b
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(n + 1)]
    x = [M[r][n] for r in range(n)]
    assert all(xi >= 0 for xi in x)
    tot = sum(x)
    assert Fraction(1) / tot == Fraction(9, 16)
    dist_t9ext = [({k}, x[k] / tot) for k in range(n) if x[k] > 0]
    bs, bst = verify_strong_sim_dist("T_9^ext", n, adj, dist_t9ext, Fraction(9, 16))
    assert bs == Fraction(9, 16) and bst == Fraction(9, 16)
    print(f"  T_9^ext (n=9, ori, SC, tournament): exact primal=dual={bs} < 4/7 [PASS]")


def lift_partner_theorem3(n0, adj0, dist0, partners_spec):
    """
    Construct exact Fraction StrongSim distribution for Theorem 3(b):
    partners_spec: list of (in_neighbors_set, out_neighbors_set) for each new partner l in L.
    Assumes for every Q0 in supp(dist0), if l not in N^+(Q0) then out_neighbors_set & Q0 == empty.
    """
    n = n0 + len(partners_spec)
    adj = [set(s) for s in adj0] + [set() for _ in partners_spec]
    for idx, (in_s, out_s) in enumerate(partners_spec):
        l = n0 + idx
        for u in in_s:
            adj[u].add(l)
        for v in out_s:
            adj[l].add(v)

    # Compute (p1, p2, p3) for each partner l
    # To keep support small, group partners with identical (in_s, out_s) or randomize independently/coupled!
    # Even cleaner: coupled threshold U ~ Uniform[0, 1] on E_2(l)!
    # For each Q0, l is in E_1 if Q0 & in_s != empty;
    # in E_2 if l not in E_1 and N^+(Q0) & in_s != empty;
    # in E_3 otherwise.
    p1 = [Fraction(0)] * len(partners_spec)
    p2 = [Fraction(0)] * len(partners_spec)
    p3 = [Fraction(0)] * len(partners_spec)
    states = []  # per Q0: list of 1, 2, 3 per partner
    for Q0, prob in dist0:
        d1 = set(Q0)
        for u in Q0:
            d1.update(adj0[u])
        st = []
        for idx, (in_s, out_s) in enumerate(partners_spec):
            if Q0 & in_s:
                st.append(1)
                p1[idx] += prob
            elif d1 & in_s:
                assert not (out_s & Q0), "Theorem 3(b) hypothesis violated!"
                st.append(2)
                p2[idx] += prob
            else:
                assert not (out_s & Q0), "Theorem 3(b) hypothesis violated!"
                st.append(3)
                p3[idx] += prob
        states.append(st)

    # Compute exact 1 - alpha_l = inclusion probability on E_2(l)
    inc_prob = []
    for idx in range(len(partners_spec)):
        if p1[idx] + p3[idx] >= Fraction(1, 2):
            inc_prob.append(Fraction(0))
        else:
            assert p2[idx] > 0
            inc_prob.append((Fraction(1, 2) - p1[idx] - p3[idx]) / p2[idx])

    # Couple all partners with a single uniform variable U in [0, 1]:
    # partner idx in E_2 is included iff U < inc_prob[idx].
    cuts = sorted({Fraction(0), Fraction(1)} | set(inc_prob))
    dist = []
    for (Q0, prob), st in zip(dist0, states):
        for a, b in zip(cuts[:-1], cuts[1:]):
            if b == a:
                continue
            mid = (a + b) / 2
            Q = set(Q0)
            for idx, s in enumerate(st):
                if s == 3 or (s == 2 and mid < inc_prob[idx]):
                    Q.add(n0 + idx)
            dist.append((Q, prob * (b - a)))
    return n, adj, dist


def lift_kernel_blowup_theorem2(n0, adj0, dist0, blocks):
    """
    Construct exact Fraction StrongSim distribution for Theorem 2:
    blocks[v] = (r_v, block_out_adj, kernel_set) where kernel_set is a kernel of H_v.
    """
    offsets = []
    tot = 0
    for r_v, _, _ in blocks:
        offsets.append(tot)
        tot += r_v
    adj = [set() for _ in range(tot)]
    for u in range(n0):
        r_u, h_adj, _ = blocks[u]
        for a in range(r_u):
            for b in h_adj[a]:
                adj[offsets[u] + a].add(offsets[u] + b)
        for v in adj0[u]:
            r_v = blocks[v][0]
            for a in range(r_u):
                for b in range(r_v):
                    adj[offsets[u] + a].add(offsets[v] + b)
    dist = []
    for Q0, prob in dist0:
        Q = set()
        for u in Q0:
            for a in blocks[u][2]:
                Q.add(offsets[u] + a)
        dist.append((Q, prob))
    return tot, adj, dist


def suite_2_blowups_and_partners():
    print("\n=== Suite 2: Exact Fraction Verification of Theorems 2 & 3 on ALL Blowup Families ===")
    # 1. G_{m,q}^{dig} = K_m^{<->} + q-leaves via Theorem 3(b)
    for m, q in [(3, 2), (3, 3), (4, 2), (4, 3)]:
        n0, adj0 = make_Km_dig(m)
        dist0 = [({i}, Fraction(1, m)) for i in range(m)]
        partners = [({i}, {i}) for i in range(m) for _ in range(q)]
        n, adj, dist = lift_partner_theorem3(n0, adj0, dist0, partners)
        bs, bst = verify_strong_sim_dist(f"G_{{{m},{q}}}^dig", n, adj, dist)
        print(f"  G_{{{m},{q}}}^dig (n={n}): beta_sim={bs}, beta_strong={bst} [PASS]")

    # 2. H_q^{ori} = T_5 + q-partners via explicit 5-element uniform distribution
    for q in [1, 2, 3, 5]:
        n = 5 * (q + 1)
        adj = [set() for _ in range(n)]
        for i in range(5):
            adj[i].add((i + 1) % 5)
            adj[i].add((i + 2) % 5)
            for t in range(q):
                l = 5 + i * q + t
                adj[i].add(l)
                adj[l].add((i + 1) % 5)
        dist = []
        for i in range(5):
            Q = {i}
            for off in (2, 3):
                j = (i + off) % 5
                for t in range(q):
                    Q.add(5 + j * q + t)
            dist.append((Q, Fraction(1, 5)))
        bs, bst = verify_strong_sim_dist(f"H_{q}^ori", n, adj, dist, Fraction(3, 5))
        print(f"  H_{q}^ori (n={n}): beta_sim={bs}, beta_strong={bst} [PASS]")

    # 3. SL-B[I_r] + q*pA via Theorem 2 (I_r blowup) + Theorem 3(b) (same-layer partners)
    for bname, (nb, adjb, distb), r, q in [
        ("SL-C3[I2]+2pA", (*make_C(3), [({i}, Fraction(1, 3)) for i in range(3)]), 2, 2),
        ("SL-C3[I3]+2pA", (*make_C(3), [({i}, Fraction(1, 3)) for i in range(3)]), 3, 2),
        ("SL-C3[I3]+3pA", (*make_C(3), [({i}, Fraction(1, 3)) for i in range(3)]), 3, 3),
        ("SL-T5[I2]+2pA", (*make_T5(), [({i}, Fraction(1, 5)) for i in range(5)]), 2, 2),
        ("SL-T5[I3]+2pA", (*make_T5(), [({i}, Fraction(1, 5)) for i in range(5)]), 3, 2),
        ("SL-T5[I3]+3pA", (*make_T5(), [({i}, Fraction(1, 5)) for i in range(5)]), 3, 3),
        ("SL-P7[I2]+2pA", (*make_P7(), [({i}, Fraction(1, 7)) for i in range(7)]), 2, 2),
    ]:
        blocks = [(r, [set() for _ in range(r)], set(range(r))) for _ in range(nb)]
        n1, adj1, dist1 = lift_kernel_blowup_theorem2(nb, adjb, distb, blocks)
        partners = []
        for i in range(nb):
            layer = {i * r + a for a in range(r)}
            for a in range(r):
                u = i * r + a
                for _ in range(q):
                    partners.append(({u}, layer - {u}))
        n, adj, dist = lift_partner_theorem3(n1, adj1, dist1, partners)
        bs, bst = verify_strong_sim_dist(bname, n, adj, dist)
        print(f"  {bname} (n={n}): beta_sim={bs}, beta_strong={bst} [PASS]")

    # 4. Unbalanced mixed kernel blowups (I_r, K_r^{<->}, transitive tournament)
    nb, adjb = make_P7()
    distb = [({i}, Fraction(1, 7)) for i in range(7)]
    blocks = [
        (1, [set()], {0}),
        (2, [set(), set()], {0, 1}),  # I_2
        (3, [{1, 2}, {0, 2}, {0, 1}], {0}),  # K_3^{<->}
        (3, [{1, 2}, {2}, set()], {0}),  # transitive TT_3 (kernel {0})
        (4, [set() for _ in range(4)], {0, 1, 2, 3}),  # I_4
        (2, [{1}, {0}], {1}),  # K_2^{<->}
        (5, [set() for _ in range(5)], {0, 1, 2, 3, 4}),  # I_5
    ]
    n, adj, dist = lift_kernel_blowup_theorem2(nb, adjb, distb, blocks)
    bs, bst = verify_strong_sim_dist("P_7[mixed_kernels]", n, adj, dist, Fraction(4, 7))
    print(f"  P_7[mixed_kernels] (n={n}): beta_sim={bs}, beta_strong={bst} [PASS]")


def suite_3_semicomplete_dual_proof():
    print("\n=== Suite 3: Exact Fraction Verification of Theorem 1 (Semicomplete StrongSim Dual) ===")
    rng = random.Random(20261204)
    checked = 0
    for trial in range(400):
        n = rng.randint(4, 11)
        adj = [set() for _ in range(n)]
        p_dig = rng.choice([0.0, 0.2, 0.5])
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    adj[i].add(j)
                else:
                    adj[j].add(i)
                if rng.random() < p_dig:
                    adj[i].add(j)
                    adj[j].add(i)
        # Ensure source-free
        indeg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
        if any(d == 0 for d in indeg):
            continue
        w = [Fraction(rng.randint(0, 10)) for _ in range(n)]
        c = [Fraction(rng.randint(0, 10)) for _ in range(n)]
        # Bias c heavily on one vertex to stress-test the c_{k*} > c(V)/2 regime
        if trial % 2 == 0:
            c[rng.randrange(n)] += sum(c) + 5
        W = sum(w)
        C = sum(c)

        def np_set(u):
            return {u} | adj[u]

        # Step 1: heavy king k*
        k_star = max(range(n), key=lambda u: (sum(w[v] for v in np_set(u)), len(np_set(u))))
        ok, _ = check_is_qk(n, adj, {k_star})
        assert ok, "k* must be a king!"
        assert sum(w[v] for v in np_set(k_star)) * 2 >= W

        def psi(k):
            return (2 * sum(w[v] for v in np_set(k)) - W) + (C - 2 * c[k])

        if psi(k_star) >= 0:
            checked += 1
            continue

        # Step 2-4: construct k_2 in R = {v != k* : dist(v, k*) <= 2}
        R = set()
        for v in range(n):
            if v == k_star:
                continue
            if k_star in adj[v] or any(k_star in adj[y] for y in adj[v]):
                R.add(v)
        assert R, "R must be nonempty for source-free semicomplete D!"
        k2 = max(R, key=lambda u: (sum(w[v] for v in np_set(u)), len(np_set(u))))
        ok2, _ = check_is_qk(n, adj, {k2})
        assert ok2, "k2 must be a king!"
        U = set(range(n)) - np_set(k_star)
        assert sum(w[v] for v in np_set(k2)) >= sum(w[v] for v in U)
        assert psi(k2) >= 0, f"Theorem 1 failed: psi(k*)={psi(k_star)}, psi(k2)={psi(k2)}"
        checked += 1
    print(f"  Verified Theorem 1 constructive Farkas-dual witness (k*, k2) on {checked}/400 random instances [PASS]")


def suite_4_sink_lifting_strongsim():
    print("\n=== Suite 4: Exact Fraction Verification of Theorem 3(a) (Downstream-DAG StrongSim Lifting) ===")
    rng = random.Random(119)
    for trial in range(60):
        # Base core: C_3, C_4, T_5, or P_7
        choice = trial % 4
        if choice == 0:
            n, adj = make_C(3)
            dist = [({i}, Fraction(1, 3)) for i in range(3)]
        elif choice == 1:
            n, adj = make_C(4)
            dist = [({0, 2}, Fraction(1, 2)), ({1, 3}, Fraction(1, 2))]
        elif choice == 2:
            n, adj = make_T5()
            dist = [({i}, Fraction(1, 5)) for i in range(5)]
        else:
            n, adj = make_P7()
            dist = [({i}, Fraction(1, 7)) for i in range(7)]
        # Iteratively attach 4 layers of sinks (a downstream DAG)
        for _ in range(4):
            k_in = rng.randint(1, min(3, n))
            in_s = set(rng.sample(range(n), k_in))
            n, adj, dist = lift_partner_theorem3(n, adj, dist, [(in_s, set())])
        verify_strong_sim_dist(f"DAG_lift_{trial}", n, adj, dist)
    print("  Verified 60/60 multi-layer downstream-DAG StrongSim lifts in exact Fraction [PASS]")


if __name__ == "__main__":
    suite_1_extremals()
    suite_2_blowups_and_partners()
    suite_3_semicomplete_dual_proof()
    suite_4_sink_lifting_strongsim()
    print("\nALL 4 EXACT FRACTION VERIFICATION SUITES PASSED!")
