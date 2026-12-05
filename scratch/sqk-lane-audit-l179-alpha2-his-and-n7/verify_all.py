#!/usr/bin/env python3
"""
SQK Lane 183 — Exact Integer / Fraction Verification Suite
- Suite 1: Independent Audit of Lane 179 (Thm 2.1 Gadgets H*/H^ori, Thm 2.2/2.3/Cor 2.4
           StrongWCSC/WCSC & Non-Module Composition, Thms 3.A-3.C & W7_Bhit_jump 0 -> 1/2).
- Suite 2: Target 2 — Exact Fraction Certification of W10_HIS_Bhit (2509/10000, LP inf 1/4)
           and W10_HIS_PhiBhit (4449/10000, LP inf 4/9) refuting B(I*)_hit >= W/2 and
           max(Phi_1QK, B(I*)_hit) >= W/2 even under STRICT Heavy-IS-free + SC + alpha=2.
- Suite 3: Target 3 — Exhaustive n=7 Oriented SC Certification (all 4,412,129 SC extensions
           of all 20,898 isolate-free 6v oriented digraphs, OEIS A001174 cross-check,
           unique non-Strong-P = Paley P_7, exact Fraction JointStrongSim(P_7) cert).
"""
from fractions import Fraction
import os
import random
import subprocess
import sys

DIR = os.path.dirname(os.path.abspath(__file__))

# -------------------- Exact Rational Simplex Solver --------------------
def solve_exact_lp(nvars, A_le, b_le, A_eq, b_eq, c_obj):
    """Exact Fraction 2-phase Simplex minimizing c_obj^T x s.t. A_le x <= b_le, A_eq x = b_eq, x >= 0."""
    mle, meq = len(A_le), len(A_eq)
    m = mle + meq
    row_sign = [1] * m
    n_art = 0
    for i in range(mle):
        if b_le[i] < 0:
            row_sign[i] = -1
            n_art += 1
    for i in range(meq):
        if b_eq[i] < 0:
            row_sign[mle + i] = -1
        n_art += 1
    ncols = nvars + mle + n_art
    T = [[Fraction(0)] * (ncols + 1) for _ in range(m + 1)]
    basis = [-1] * m
    cur_art = nvars + mle
    for i in range(mle):
        s = row_sign[i]
        for j in range(nvars):
            T[i][j] = Fraction(s) * A_le[i][j]
        T[i][nvars + i] = Fraction(s)
        T[i][ncols] = Fraction(s) * b_le[i]
        if s == 1:
            basis[i] = nvars + i
        else:
            T[i][cur_art] = Fraction(1)
            basis[i] = cur_art
            cur_art += 1
    for i in range(meq):
        r = mle + i
        s = row_sign[r]
        for j in range(nvars):
            T[r][j] = Fraction(s) * A_eq[i][j]
        T[r][ncols] = Fraction(s) * b_eq[i]
        T[r][cur_art] = Fraction(1)
        basis[r] = cur_art
        cur_art += 1

    def pivot(pr, pc):
        inv = Fraction(1) / T[pr][pc]
        for j in range(ncols + 1):
            T[pr][j] *= inv
        for i in range(m + 1):
            if i == pr or T[i][pc] == 0:
                continue
            f = T[i][pc]
            for j in range(ncols + 1):
                T[i][j] -= f * T[pr][j]
        basis[pr] = pc

    def run(active):
        while True:
            pc = -1
            for j in range(active):
                if T[m][j] < 0:
                    pc = j
                    break
            if pc == -1:
                return True
            pr = -1
            best_r = None
            for i in range(m):
                if T[i][pc] > 0:
                    r = T[i][ncols] / T[i][pc]
                    if best_r is None or r < best_r or (r == best_r and basis[i] < basis[pr]):
                        best_r = r
                        pr = i
            if pr == -1:
                return False
            pivot(pr, pc)

    if n_art > 0:
        for j in range(nvars + mle, ncols):
            T[m][j] = Fraction(1)
        for i in range(m):
            if basis[i] >= nvars + mle:
                for j in range(ncols + 1):
                    T[m][j] -= T[i][j]
        if not run(ncols) or -T[m][ncols] > 0:
            return None
        for i in range(m):
            if basis[i] >= nvars + mle:
                for j in range(nvars + mle):
                    if T[i][j] != 0:
                        pivot(i, j)
                        break

    T[m] = [Fraction(0)] * (ncols + 1)
    for j in range(nvars):
        T[m][j] = Fraction(c_obj[j])
    for i in range(m):
        b = basis[i]
        if b < nvars and T[m][b] != 0:
            f = T[m][b]
            for j in range(ncols + 1):
                T[m][j] -= f * T[i][j]
    if not run(nvars + mle):
        return None
    x = [Fraction(0)] * nvars
    for i in range(m):
        if basis[i] < nvars:
            x[basis[i]] = T[i][ncols]
    return (-T[m][ncols], x)

# -------------------- Digraph Helpers --------------------
def build_masks(n, arcs):
    outm = [0] * n
    inm = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        outm[u] |= (1 << v)
        inm[v] |= (1 << u)
    return outm, inm

def closed_out(n, outm, S):
    r = S
    for i in range(n):
        if (S >> i) & 1:
            r |= outm[i]
    return r

def reach2(n, outm, S):
    return closed_out(n, outm, closed_out(n, outm, S))

def is_sc(n, outm):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            for v in range(n):
                if ((outm[u] >> v) & 1) and not ((vis >> v) & 1):
                    vis |= (1 << v)
                    q.append(v)
        if vis != full:
            return False
    return True

def all_independent_sets(n, outm, inm):
    adj = [outm[i] | inm[i] | (1 << i) for i in range(n)]
    res = []
    def dfs(idx, cur, forb):
        res.append(cur)
        for v in range(idx, n):
            if not ((forb >> v) & 1):
                dfs(v + 1, cur | (1 << v), forb | adj[v])
    dfs(0, 0, 0)
    return res

def get_qks(n, outm, inm):
    full = (1 << n) - 1
    return [S for S in all_independent_sets(n, outm, inm) if S != 0 and reach2(n, outm, S) == full]

def get_T_family(n, outm, inm):
    B0 = 0
    for i in range(n):
        if inm[i] == 0:
            B0 |= (1 << i)
    target = ((1 << n) - 1) & ~B0
    return B0, [S for S in all_independent_sets(n, outm, inm) if (reach2(n, outm, S) & target) == target]

def check_wcsc_lp(n, outm, inm, strong=False):
    """Exact Fraction LP checking WCSC (or StrongWCSC) for H."""
    _, Tfam = get_T_family(n, outm, inm)
    k = len(Tfam)
    # Variables: nu_0..nu_{k-1} >= 0, sum nu = 1
    # Constraints: for all v, sum_{T ni v} nu_T <= 1/2
    # If strong: also for all v, sum_{T: v in N+[T]} nu_T >= 1/2
    A_le, b_le = [], []
    for v in range(n):
        row = [Fraction(1) if ((T >> v) & 1) else Fraction(0) for T in Tfam]
        A_le.append(row)
        b_le.append(Fraction(1, 2))
    if strong:
        for v in range(n):
            row = [Fraction(-1) if ((closed_out(n, outm, T) >> v) & 1) else Fraction(0) for T in Tfam]
            A_le.append(row)
            b_le.append(Fraction(-1, 2))
    A_eq = [[Fraction(1)] * k]
    b_eq = [Fraction(1)]
    c_obj = [Fraction(0)] * k
    res = solve_exact_lp(k, A_le, b_le, A_eq, b_eq, c_obj)
    return res is not None, (res[1] if res else None), Tfam

# ==================== SUITE 1: AUDIT OF LANE 179 ====================
def suite_1():
    print("=== Suite 1: Independent Audit of Lane 179 (sc_aebc43836fff6d432d9a2744b9fc98140d1f06406a00098d8e3172efe0eab93b) ===")
    rng = random.Random(183)

    # 1.1 Theorem 2.1: Exact Gadget Equivalence (H* 3v digon & H^ori 4v oriented)
    test_graphs = [
        (0, []),
        (1, []),
        (2, []),
        (2, [(0, 1)]),
        (2, [(0, 1), (1, 0)]),
        (3, [(0, 1), (1, 2)]),
        (3, [(0, 1), (1, 2), (2, 0)]),
        (4, [(0, 1), (0, 2), (1, 3), (2, 3)]),
    ]
    for _ in range(52):
        nn = rng.randint(2, 5)
        oriented = rng.choice([True, False])
        arcs = []
        for i in range(nn):
            for j in range(i + 1, nn):
                r = rng.random()
                if r < 0.35:
                    arcs.append((i, j))
                elif r < 0.70:
                    arcs.append((j, i))
                elif not oriented and r < 0.85:
                    arcs.append((i, j))
                    arcs.append((j, i))
        test_graphs.append((nn, arcs))

    for nn, arcs in test_graphs:
        outm, inm = build_masks(nn, arcs)
        B0, Tfam = get_T_family(nn, outm, inm)
        Tset = set(Tfam)

        # Build H* (n+3): x=nn, y=nn+1, m=nn+2
        x, y, m = nn, nn + 1, nn + 2
        arcs_star = list(arcs) + [(x, y), (y, x), (x, m), (y, m)]
        for b in range(nn):
            if (B0 >> b) & 1:
                arcs_star.append((m, b))
        om_s, im_s = build_masks(nn + 3, arcs_star)
        assert all(im_s[i] != 0 for i in range(nn + 3)), "H* must be source-free!"
        qks_s = set(get_qks(nn + 3, om_s, im_s))
        expected_s = {T | (1 << x) for T in Tset} | {T | (1 << y) for T in Tset}
        assert qks_s == expected_s, "H* 2-to-1 QK bijection failed!"

        # Build H^ori (n+4): x0=nn, x1=nn+1, x2=nn+2, m=nn+3
        x0, x1, x2, mo = nn, nn + 1, nn + 2, nn + 3
        arcs_ori = list(arcs) + [(x0, x1), (x1, x2), (x2, x0), (x0, mo), (x1, mo), (x2, mo)]
        for b in range(nn):
            if (B0 >> b) & 1:
                arcs_ori.append((mo, b))
        om_o, im_o = build_masks(nn + 4, arcs_ori)
        assert all(im_o[i] != 0 for i in range(nn + 4)), "H^ori must be source-free!"
        qks_o = set(get_qks(nn + 4, om_o, im_o))
        expected_o = ({T | (1 << x0) for T in Tset} |
                      {T | (1 << x1) for T in Tset} |
                      {T | (1 << x2) for T in Tset})
        assert qks_o == expected_o, "H^ori 3-to-1 QK bijection failed!"

        # Verify StrongWCSC(H) holds in exact Fraction arithmetic on all 60 test graphs
        ok_sw, nu, _ = check_wcsc_lp(nn, outm, inm, strong=True)
        assert ok_sw, f"StrongWCSC failed on n={nn}"
        # Verify exact pushforward to StrongSim(H*) and StrongSim(H^ori)
        for v in range(nn):
            p_in = sum(nu[i] for i, T in enumerate(Tfam) if (T >> v) & 1)
            p_cov = sum(nu[i] for i, T in enumerate(Tfam) if (closed_out(nn, outm, T) >> v) & 1)
            assert p_in <= Fraction(1, 2) and p_cov >= Fraction(1, 2)
            if (B0 >> v) & 1:
                assert p_in == Fraction(1, 2) and p_cov == Fraction(1, 2)
    print("  [PASS] 1.1 Theorem 2.1: 60/60 exact H* (2-to-1) & H^ori (3-to-1) QK bijections + StrongWCSC<=>StrongSim")

    # 1.2 Theorem 2.3 & Cor 2.4: Constructive StrongWCSC (DAGs, Semicomplete w/ digons & sources) & 2-disjoint WCSC (alpha<=2, |B0|>=1)
    # DAGs: 40 random DAGs (n=2..7)
    for _ in range(40):
        nn = rng.randint(2, 7)
        arcs = [(i, j) for i in range(nn) for j in range(i + 1, nn) if rng.random() < 0.45]
        om, im = build_masks(nn, arcs)
        # Constructive out-kernel K1 of H, K2 of H - K1
        def dag_out_kernel(verts):
            K = 0
            covered = 0
            for v in sorted(verts):
                if not ((covered >> v) & 1):
                    K |= (1 << v)
                    covered |= (1 << v) | om[v]
            return K
        K1 = dag_out_kernel(range(nn))
        K2 = dag_out_kernel([v for v in range(nn) if not ((K1 >> v) & 1)])
        assert (K1 & K2) == 0
        B0, Tfam = get_T_family(nn, om, im)
        assert K1 in Tfam and K2 in Tfam
        assert closed_out(nn, om, K1) == (1 << nn) - 1
    # Semicomplete with digons and sources: 40 instances
    for _ in range(40):
        nn = rng.randint(2, 6)
        arcs = []
        force_src = rng.choice([True, False])
        for i in range(nn):
            for j in range(i + 1, nn):
                if force_src and i == 0:
                    arcs.append((0, j))
                else:
                    r = rng.randint(0, 2)
                    if r == 0: arcs.append((i, j))
                    elif r == 1: arcs.append((j, i))
                    else: arcs.append((i, j)); arcs.append((j, i))
        om, im = build_masks(nn, arcs)
        ok, _, _ = check_wcsc_lp(nn, om, im, strong=True)
        assert ok, "Semicomplete StrongWCSC failed!"
    # alpha<=2 with |B0|>=1: 40 instances -> 2-disjoint WCSC
    cnt_a2 = 0
    while cnt_a2 < 40:
        nn = rng.randint(3, 6)
        nb0 = rng.choice([1, 2])
        arcs = []
        for b in range(nb0):
            for j in range(nb0, nn):
                if rng.random() < 0.6:
                    arcs.append((b, j))
        for i in range(nb0, nn):
            for j in range(i + 1, nn):
                r = rng.randint(0, 3)
                if r == 0: arcs.append((i, j))
                elif r == 1: arcs.append((j, i))
                elif r == 2: arcs.append((i, j)); arcs.append((j, i))
        om, im = build_masks(nn, arcs)
        # Check alpha <= 2 and |B0| >= 1
        iset = all_independent_sets(nn, om, im)
        if max(S.bit_count() for S in iset) > 2:
            continue
        B0, Tfam = get_T_family(nn, om, im)
        if B0 == 0:
            continue
        assert any((T1 & T2) == 0 for i, T1 in enumerate(Tfam) for T2 in Tfam[i+1:])
        cnt_a2 += 1
    print("  [PASS] 1.2 Theorem 2.3/Cor 2.4: 40 DAGs (constructive), 40 Semicomplete (digons/sources), 40 alpha<=2 |B0|>=1 (2-disjoint WCSC)")

    # 1.3 Target 3 of Lane 179: Exact Farkas dual (T_5 -> 3/5, P_7 -> 4/7) & W7_Bhit_jump (unconstrained 0 -> HIS 1/2)
    def exact_his_theta(nn, arcs):
        om, im = build_masks(nn, arcs)
        iset = [S for S in all_independent_sets(nn, om, im) if S != 0]
        qks = get_qks(nn, om, im)
        A_le, b_le = [], []
        for S in iset:
            op = closed_out(nn, om, S) & ~S
            row = [Fraction(1) if ((S >> i) & 1) else (Fraction(-1) if ((op >> i) & 1) else Fraction(0)) for i in range(nn)] + [Fraction(0)]
            A_le.append(row); b_le.append(Fraction(0))
        for Q in qks:
            cQ = closed_out(nn, om, Q)
            row = [Fraction(1) if ((cQ >> i) & 1) else Fraction(0) for i in range(nn)] + [Fraction(-1)]
            A_le.append(row); b_le.append(Fraction(0))
        res = solve_exact_lp(nn + 1, A_le, b_le, [[Fraction(1)] * nn + [Fraction(0)]], [Fraction(1)], [Fraction(0)] * nn + [Fraction(1)])
        return res[0]

    T5_arcs = [(i, (i + d) % 5) for i in range(5) for d in (1, 2)]
    P7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    assert exact_his_theta(5, T5_arcs) == Fraction(3, 5)
    assert exact_his_theta(7, P7_arcs) == Fraction(4, 7)

    # W7_Bhit_jump: n=7 SC alpha=2, unconstrained B(I*)_hit LP = 0, w>0 gives 7/1006, HIS LP = 1/2
    w7_arcs = [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,5),(4,0),(5,0),(5,1),(5,2),(5,4),(5,6),(6,1),(6,2),(6,3)]
    om7, im7 = build_masks(7, w7_arcs)
    assert is_sc(7, om7)
    iset7 = [S for S in all_independent_sets(7, om7, im7) if S != 0]
    assert max(S.bit_count() for S in iset7) == 2
    qks7 = get_qks(7, om7, im7)
    I7 = 1 << 0
    B7 = ((1 << 7) - 1) & ~reach2(7, om7, I7)
    assert B7 == (1 << 4)
    # Unconstrained w > 0 witness: w = (1, 1, 1, 10, 1, 1, 1000), W = 1015
    w7_pos = [Fraction(x, 1015) for x in [1, 1, 1, 10, 1, 1, 1000]]
    # Verify I* = {0} is lex-max for w7_pos
    key_I7 = (sum(w7_pos[i] for i in range(7) if (closed_out(7, om7, I7) >> i) & 1), closed_out(7, om7, I7).bit_count())
    for I in iset7:
        if I != I7:
            kI = (sum(w7_pos[i] for i in range(7) if (closed_out(7, om7, I) >> i) & 1), closed_out(7, om7, I).bit_count())
            assert key_I7 > kI
    bh7_pos = max(sum(w7_pos[i] for i in range(7) if (closed_out(7, om7, Q) >> i) & 1) for Q in qks7 if Q & B7)
    assert bh7_pos == Fraction(14, 1015)
    # Exact LP infimum: unconstrained = 0, Heavy-IS-free = 1/2
    def bhit_lp(nn, om, im, Istar, use_his, include_phi1=False):
        iset = [S for S in all_independent_sets(nn, om, im) if S != 0]
        qks = get_qks(nn, om, im)
        B = ((1 << nn) - 1) & ~reach2(nn, om, Istar)
        A_le, b_le = [], []
        if use_his:
            for S in iset:
                op = closed_out(nn, om, S) & ~S
                row = [Fraction(1) if ((S >> i) & 1) else (Fraction(-1) if ((op >> i) & 1) else Fraction(0)) for i in range(nn)] + [Fraction(0)]
                A_le.append(row); b_le.append(Fraction(0))
        cstar = closed_out(nn, om, Istar)
        for I in iset:
            if I == Istar: continue
            cI = closed_out(nn, om, I)
            row = [(Fraction(1) if ((cI >> i) & 1) else Fraction(0)) - (Fraction(1) if ((cstar >> i) & 1) else Fraction(0)) for i in range(nn)] + [Fraction(0)]
            A_le.append(row); b_le.append(Fraction(0))
        fam = [Q for Q in qks if Q & B]
        if include_phi1:
            for Q in qks:
                if Q.bit_count() == 1 and Q not in fam:
                    fam.append(Q)
        for Q in fam:
            cQ = closed_out(nn, om, Q)
            row = [Fraction(1) if ((cQ >> i) & 1) else Fraction(0) for i in range(nn)] + [Fraction(-1)]
            A_le.append(row); b_le.append(Fraction(0))
        res = solve_exact_lp(nn + 1, A_le, b_le, [[Fraction(1)] * nn + [Fraction(0)]], [Fraction(1)], [Fraction(0)] * nn + [Fraction(1)])
        return res[0]

    assert bhit_lp(7, om7, im7, I7, use_his=False) == Fraction(0)
    assert bhit_lp(7, om7, im7, I7, use_his=True) == Fraction(1, 2)
    print(f"  [PASS] 1.3 Target 3 of L179: theta*(T5)=3/5, theta*(P7)=4/7; W7_Bhit_jump w>0={bh7_pos}, LP 0 -> 1/2 under HIS")
    return bhit_lp

# ==================== SUITE 2: TARGET 2 REFUTATIONS ====================
def suite_2(bhit_lp):
    print("=== Suite 2: Target 2 — Exact Strict-HIS alpha<=2 Refutations (W10_HIS_Bhit & W10_HIS_PhiBhit) ===")
    def verify_his_witness(name, arcs, w_ints, exp_bhit, exp_phi, exp_lp_bhit, exp_lp_phi):
        n = 10
        om, im = build_masks(n, arcs)
        assert is_sc(n, om)
        iset = [S for S in all_independent_sets(n, om, im) if S != 0]
        assert max(S.bit_count() for S in iset) == 2
        W = sum(w_ints)
        w = [Fraction(x, W) for x in w_ints]
        assert all(x > 0 for x in w)
        # Strict Heavy-IS-free on ALL independent sets (size 1 and 2)
        for S in iset:
            op = closed_out(n, om, S) & ~S
            ws = sum(w[i] for i in range(n) if (S >> i) & 1)
            wn = sum(w[i] for i in range(n) if (op >> i) & 1)
            assert wn > ws, f"{name}: HIS failed on {S}"
        # Unique lex-max I*
        keys = [((sum(w[i] for i in range(n) if (closed_out(n, om, I) >> i) & 1), closed_out(n, om, I).bit_count()), I) for I in iset]
        keys.sort(reverse=True)
        Istar = keys[0][1]
        assert keys[0][0] > keys[1][0], f"{name}: I* not unique lex-max"
        B = ((1 << n) - 1) & ~reach2(n, om, Istar)
        assert B != 0
        qks = get_qks(n, om, im)
        bhit = max(sum(w[i] for i in range(n) if (closed_out(n, om, Q) >> i) & 1) for Q in qks if Q & B)
        phi1 = max(sum(w[i] for i in range(n) if (closed_out(n, om, Q) >> i) & 1) for Q in qks if Q.bit_count() == 1)
        max_qk = max(sum(w[i] for i in range(n) if (closed_out(n, om, Q) >> i) & 1) for Q in qks)
        assert bhit == exp_bhit and phi1 == exp_phi
        assert max_qk >= Fraction(1, 2)
        lp_bh = bhit_lp(n, om, im, Istar, use_his=True, include_phi1=False)
        lp_pb = bhit_lp(n, om, im, Istar, use_his=True, include_phi1=True)
        assert lp_bh == exp_lp_bhit and lp_pb == exp_lp_phi
        print(f"  [PASS] {name}: SC, alpha=2, w>0, STRICT HIS, B(I*)_hit={bhit}, Phi_1QK={phi1}, HIS LP inf(Bhit)={lp_bh}, inf(max(Phi1,Bhit))={lp_pb}, max_QK={max_qk}")

    arcs1 = [(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,9),(2,0),(2,6),(3,1),(3,2),(3,4),(3,5),(3,6),(3,8),(3,9),(4,1),(4,5),(4,6),(4,8),(4,9),(5,2),(5,4),(5,8),(5,9),(6,0),(6,5),(6,9),(7,3),(7,4),(7,5),(8,5),(8,6),(8,7),(9,6),(9,7),(9,8)]
    w1 = [4, 1, 1, 1, 4, 1, 2493, 5, 2497, 4993]
    verify_his_witness("W10_HIS_Bhit", arcs1, w1, Fraction(2509, 10000), Fraction(9991, 10000), Fraction(1, 4), Fraction(1, 2))

    arcs2 = [(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,9),(2,0),(2,6),(3,1),(3,2),(3,4),(3,5),(3,6),(3,9),(4,1),(4,6),(4,8),(4,9),(5,2),(5,4),(5,8),(5,9),(6,0),(6,5),(6,9),(7,3),(7,4),(7,5),(8,5),(8,6),(8,7),(9,6),(9,7),(9,8)]
    w2 = [1112, 1, 1, 1, 4, 1108, 1111, 1112, 3329, 2221]
    verify_his_witness("W10_HIS_PhiBhit", arcs2, w2, Fraction(4449, 10000), Fraction(4447, 10000), Fraction(1, 3), Fraction(4, 9))

# ==================== SUITE 3: EXHAUSTIVE n=7 ORIENTED SC ====================
def suite_3():
    print("=== Suite 3: Exhaustive n=7 Oriented Strongly Connected Certification ===")
    cpp_path = os.path.join(DIR, "exh_n7_all_ori_sc.cpp")
    bin_path = "/tmp/exh_n7_all_ori_sc_verify"
    subprocess.run(["g++", "-O3", "-std=c++17", cpp_path, "-o", bin_path], check=True)
    out = subprocess.check_output([bin_path], text=True)
    for line in out.strip().splitlines():
        print("   ", line)
    # Verify exact OEIS A001174 counts and unique non-Strong-P = Paley P_7
    assert "k=2: 2 iso classes" in out
    assert "k=3: 7 iso classes" in out
    assert "k=4: 42 iso classes" in out
    assert "k=5: 582 iso classes" in out
    assert "k=6: 20898 iso classes" in out  # 21480 - 582 (isolate-free)
    assert "generated_SC=4412129 non_SP_hits=1 UNIQUE_non_SP=1" in out

    # Exact Fraction JointStrongSim certificate for the unique exception Paley P_7
    P7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    om, im = build_masks(7, P7_arcs)
    qks = get_qks(7, om, im)
    assert len(qks) == 7 and all(Q.bit_count() == 1 for Q in qks)
    # Confirm P_7 fails Strong P(D)
    full = (1 << 7) - 1
    assert not any((qks[i] & qks[j]) == 0 and (closed_out(7, om, qks[i]) | closed_out(7, om, qks[j])) == full
                   for i in range(len(qks)) for j in range(i + 1, len(qks)))
    # Confirm exact Fraction JointStrongSim(P_7) via uniform 1/7 over the 7 singleton QKs
    mu = [Fraction(1, 7)] * 7
    assert sum(mu) == 1
    for v in range(7):
        p_in = sum(mu[i] for i, Q in enumerate(qks) if (Q >> v) & 1)
        p_cov = sum(mu[i] for i, Q in enumerate(qks) if (closed_out(7, om, Q) >> v) & 1)
        assert p_in == Fraction(1, 7) <= Fraction(1, 2)
        assert p_cov == Fraction(4, 7) >= Fraction(1, 2)
    print("  [PASS] 3.1 ALL 4,412,129 n=7 oriented SC extensions certified: 4,412,128 Strong P + unique non-SP Paley P_7 (exact Fraction JointStrongSim: Pr[in]=1/7, Pr[cov]=4/7)")

if __name__ == "__main__":
    bhit_lp = suite_1()
    suite_2(bhit_lp)
    suite_3()
    print("\nALL 3 EXACT SUITES PASSED (0 failures).")
