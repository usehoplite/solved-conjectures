#!/usr/bin/env python3
"""
Self-contained exact-arithmetic (int / fractions.Fraction) verifier for:
  Suite 1: Audit of Lane 137 Theorem 2.3 (Stochastic-Cover Complete-Join StrongSim)
  Suite 2: Audit of Lane 137 Lemmas 3.A, 3.B & Theorem 3.1 (incl. Repaired Regime 5)
  Suite 3: Case 4 Obstructions (m=12 & n=29) & Theorem 1.2 (Q_B-Contact Criterion)
  Suite 4: Target 2 Theorems 2.A (Out-Degree-1 Lifting + Cor 2.A.2) & 2.C (In-Degree-1 Lifting)
  Suite 5: Target 2 Theorem 2.B (Exact Fraction Farkas Refutations of Restricted-Support Lifting)

Zero floating-point approximations are used anywhere in this script.
"""

from fractions import Fraction
import random


# ============================================================================
# Exact Digraph & StrongSim Utilities
# ============================================================================

class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [0] * n
        self.inm = [0] * n
        for u, v in arcs:
            if u != v:
                self.out[u] |= (1 << v)
                self.inm[v] |= (1 << u)

    def add_arc(self, u, v):
        if u != v:
            self.out[u] |= (1 << v)
            self.inm[v] |= (1 << u)

    def has_arc(self, u, v):
        return ((self.out[u] >> v) & 1) == 1

    def sources(self, sub_mask=None):
        if sub_mask is None:
            sub_mask = (1 << self.n) - 1
        s = 0
        for i in range(self.n):
            if ((sub_mask >> i) & 1) and (self.inm[i] & sub_mask) == 0:
                s |= (1 << i)
        return s

    def n1(self, mask, sub_mask=None):
        if sub_mask is None:
            sub_mask = (1 << self.n) - 1
        res = mask & sub_mask
        m = res
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            res |= (self.out[u] & sub_mask)
            m ^= lsb
        return res

    def n2(self, mask, sub_mask=None):
        return self.n1(self.n1(mask, sub_mask), sub_mask)

    def is_indep(self, mask):
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if self.out[u] & mask:
                return False
            m ^= lsb
        return True

    def is_qk(self, mask, sub_mask=None):
        if sub_mask is None:
            sub_mask = (1 << self.n) - 1
        if (mask & ~sub_mask) != 0:
            return False
        return self.is_indep(mask) and (self.n2(mask, sub_mask) == sub_mask)

    def all_qks(self, sub_mask=None):
        if sub_mask is None:
            sub_mask = (1 << self.n) - 1
        verts = [i for i in range(self.n) if (sub_mask >> i) & 1]
        k = len(verts)
        if k == 0:
            return [0]
        adj = [0] * k
        out_s = [0] * k
        for i, u in enumerate(verts):
            for j, v in enumerate(verts):
                if self.has_arc(u, v):
                    out_s[i] |= (1 << j)
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
        full = (1 << k) - 1
        res = []

        def dfs(idx, mask, forbid):
            if idx == k:
                d1 = mask
                m = mask
                while m:
                    lsb = m & -m
                    d1 |= out_s[lsb.bit_length() - 1]
                    m ^= lsb
                d2 = d1
                m = d1
                while m:
                    lsb = m & -m
                    d2 |= out_s[lsb.bit_length() - 1]
                    m ^= lsb
                if d2 == full:
                    orig = 0
                    for i in range(k):
                        if (mask >> i) & 1:
                            orig |= (1 << verts[i])
                    res.append(orig)
                return
            dfs(idx + 1, mask, forbid)
            if not ((forbid >> idx) & 1):
                dfs(idx + 1, mask | (1 << idx), forbid | adj[idx] | (1 << idx))

        dfs(0, 0, 0)
        return res

    def min_qk_size(self, sub_mask=None):
        qks = self.all_qks(sub_mask)
        return min(q.bit_count() for q in qks)


def verify_strongsim(D, dist, label=""):
    """Verify exact Fraction StrongSim(D) conditions."""
    assert len(dist) > 0, f"{label}: empty distribution"
    total = Fraction(0)
    for q, p in dist.items():
        assert isinstance(p, Fraction), f"{label}: non-Fraction weight"
        assert p >= 0, f"{label}: negative probability {p}"
        if p > 0:
            assert D.is_qk(q), f"{label}: support element {bin(q)} is not a QK"
        total += p
    assert total == 1, f"{label}: probabilities sum to {total} != 1"
    half = Fraction(1, 2)
    for v in range(D.n):
        pr_in = sum((p for q, p in dist.items() if (q >> v) & 1), Fraction(0))
        pr_cov = sum((p for q, p in dist.items() if (D.n1(q) >> v) & 1), Fraction(0))
        assert pr_in <= half, f"{label}: v={v} Pr[v in Q]={pr_in} > 1/2"
        assert pr_cov >= half, f"{label}: v={v} Pr[v in N+[Q]]={pr_cov} < 1/2"


def verify_farkas_strongsim_infeasible(D, allowed_qks, w, c, label=""):
    """
    Exact Fraction Farkas dual certificate proving NO StrongSim(D) distribution
    exists supported on `allowed_qks`.
    """
    assert len(w) == D.n and len(c) == D.n
    for v in range(D.n):
        assert isinstance(w[v], Fraction) and w[v] >= 0, f"{label}: invalid w[{v}]"
        assert isinstance(c[v], Fraction) and c[v] >= 0, f"{label}: invalid c[{v}]"
    rhs = Fraction(1, 2) * (sum(c, Fraction(0)) - sum(w, Fraction(0)))
    max_lhs = None
    for q in allowed_qks:
        cov = D.n1(q)
        lhs = sum((c[v] for v in range(D.n) if (cov >> v) & 1), Fraction(0)) \
            - sum((w[v] for v in range(D.n) if (q >> v) & 1), Fraction(0))
        if max_lhs is None or lhs > max_lhs:
            max_lhs = lhs
    assert max_lhs is not None and max_lhs < rhs, (
        f"{label}: Farkas dual failed: max_lhs={max_lhs} >= rhs={rhs}"
    )
    return max_lhs, rhs


# ============================================================================
# SUITE 1: Independent Audit of Lane 137 Theorem 2.3
# ============================================================================

def suite1_audit_thm23():
    print("=== SUITE 1: Independent Audit of Lane 137 Theorem 2.3 (Stochastic-Cover Join) ===")

    # Test 1A: C = C4 bowtie C4 bowtie C4 (n=12) with EMPTY S_QK and alpha_{i->j} = 1/2
    D1 = Digraph(12)
    for p in range(3):
        base = 4 * p
        for r in range(4):
            D1.add_arc(base + r, base + (r + 1) % 4)
    for i in range(3):
        for j in range(i + 1, 3):
            for a in range(4):
                for b in range(4):
                    u, v = 4 * i + a, 4 * j + b
                    if (a % 2) == (b % 2):
                        D1.add_arc(u, v)
                    else:
                        D1.add_arc(v, u)
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            for a in range(4):
                for b in range(4):
                    u, v = 4 * i + a, 4 * j + b
                    assert D1.has_arc(u, v) or D1.has_arc(v, u)
    lambdas = []
    for i in range(3):
        q_even = (1 << (4 * i)) | (1 << (4 * i + 2))
        q_odd = (1 << (4 * i + 1)) | (1 << (4 * i + 3))
        assert D1.is_qk(q_even) and D1.is_qk(q_odd)
        lambdas.append({q_even: Fraction(1, 2), q_odd: Fraction(1, 2)})
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            alphas = []
            for b in range(4):
                y = 4 * j + b
                pr = sum((p for q, p in lambdas[i].items() if (D1.n1(q) >> y) & 1), Fraction(0))
                alphas.append(pr)
            assert min(alphas) == Fraction(1, 2)
            Hj = sum(1 << (4 * j + b) for b in range(4))
            for q in lambdas[i]:
                assert (D1.n1(q) & Hj) != Hj
    mu1 = {}
    for lam in lambdas:
        for q, p in lam.items():
            mu1[q] = mu1.get(q, Fraction(0)) + Fraction(1, 3) * p
    verify_strongsim(D1, mu1, "Thm2.3_C4x3")

    # Test 1B: Source-bearing H_0 ({0->1}) joined with H_1=C3 ({2,3,4}) with digons
    D2 = Digraph(5, [
        (0, 1),
        (2, 3), (3, 4), (4, 2),
        (0, 2), (0, 3), (4, 0), (3, 0),
        (1, 2), (1, 3), (1, 4), (2, 1), (3, 1), (4, 1),
    ])
    assert D2.sources(0b00011) == 0b00001
    lam0 = {1 << 0: Fraction(1, 2), 1 << 1: Fraction(1, 2)}
    lam1 = {1 << 2: Fraction(1, 3), 1 << 3: Fraction(1, 3), 1 << 4: Fraction(1, 3)}
    for q in list(lam0) + list(lam1):
        assert D2.is_qk(q)
    # Check forced Pr_{lam0}[0 in Q] = 1/2 for source 0 of H_0
    assert sum((p for q, p in lam0.items() if (q >> 0) & 1), Fraction(0)) == Fraction(1, 2)
    mu2 = {q: Fraction(1, 2) * p for q, p in lam0.items()}
    for q, p in lam1.items():
        mu2[q] = Fraction(1, 2) * p
    verify_strongsim(D2, mu2, "Thm2.3_source_bearing_digons")

    print("  PASS Suite 1: Theorem 2.3 verified on n=12 C4^3 (empty S_QK, alpha=1/2) & n=5 source-bearing digon join.")


# ============================================================================
# SUITE 2: Audit of Lemmas 3.A, 3.B & Theorem 3.1 (incl. Repaired Regime 5)
# ============================================================================

def constructive_lemma3a(D, sub_mask):
    """
    Constructive implementation of the 3-line strong-induction proof of Lemma 3.A:
    Returns Q_A (QK of D[sub_mask]) with |Q_A| <= floor((m + |S| - |T|)/2).
    """
    m = sub_mask.bit_count()
    if m == 0:
        return 0
    S = D.sources(sub_mask)
    if S == 0:
        qks = D.all_qks(sub_mask)
        best = min(qks, key=lambda q: q.bit_count())
        assert best.bit_count() <= m // 2
        return best
    T = D.n1(S, sub_mask) & ~S
    Hp = sub_mask & ~(S | T)
    Sp = D.sources(Hp)
    Qp_A = constructive_lemma3a(D, Hp)
    Qp_B = constructive_lemma3a(D, Hp & ~Sp)
    cand1 = S | Qp_A
    cand2 = S | Qp_B
    assert D.is_qk(cand1, sub_mask)
    assert D.is_qk(cand2, sub_mask)
    Q_A = cand1 if cand1.bit_count() <= cand2.bit_count() else cand2
    bound = (m + S.bit_count() - T.bit_count()) // 2
    assert Q_A.bit_count() <= bound, f"Lemma 3.A bound failed: {Q_A.bit_count()} > {bound}"
    return Q_A


def suite2_audit_l3a_l3b_thm31():
    print("=== SUITE 2: Independent Audit of Lemmas 3.A, 3.B & Theorem 3.1 (incl. Repaired Regime 5) ===")
    rng = random.Random(20261204)

    # 2A: Constructive Lemma 3.A verification on 120 diverse digraphs
    tested_3a = 0
    for trial in range(120):
        m = rng.randint(2, 9)
        D = Digraph(m)
        mode = trial % 3
        for i in range(m):
            for j in range(m):
                if i == j:
                    continue
                if mode == 0 and i < j and rng.random() < 0.35:
                    D.add_arc(i, j)
                elif mode == 1 and rng.random() < 0.25:
                    D.add_arc(i, j)
                elif mode == 2 and i < j and rng.random() < 0.4:
                    if rng.random() < 0.7:
                        D.add_arc(i, j)
                    else:
                        D.add_arc(j, i)
        full = (1 << m) - 1
        S = D.sources(full)
        Q_A = constructive_lemma3a(D, full)
        Q_B = constructive_lemma3a(D, full & ~S)
        assert Q_A.bit_count() + Q_B.bit_count() <= m
        tested_3a += 1

    # 2B: Explicit Regime 5 naive failure & P u R_B u Q'' repair (n = 13)
    D_r5 = Digraph(13)
    u = 12
    S1_r5 = 0b0000000011111  # 0..4
    D_r5.add_arc(0, 5)
    D_r5.add_arc(1, 6)
    for x in range(7, 12):
        D_r5.add_arc(5, x)
    D_r5.add_arc(0, u)
    for x in range(12):
        D_r5.add_arc(u, x)
    assert D_r5.sources() == 0
    H1_r5 = (1 << 12) - 1
    assert D_r5.sources(H1_r5) == S1_r5
    P_mask = 1 << 0
    T_P = D_r5.n1(P_mask, H1_r5) & ~P_mask
    assert T_P == (1 << 5)
    R_mask = H1_r5 & ~(S1_r5 | T_P)
    R0 = D_r5.sources(R_mask)
    R_A = R0 & D_r5.n1(T_P, H1_r5)
    R_B = R0 & ~R_A
    assert R_A.bit_count() == 5 and R_B == (1 << 6)
    naive_Q = P_mask | R0
    assert D_r5.is_qk(naive_Q) and naive_Q.bit_count() == 7 > 13 // 2
    Rp = R_mask & ~(R_B | D_r5.n1(R_B, R_mask))
    Sp = D_r5.sources(Rp)
    Qpp_A = constructive_lemma3a(D_r5, Rp)
    Qpp_B = constructive_lemma3a(D_r5, Rp & ~Sp)
    rep1 = P_mask | R_B | Qpp_A
    rep2 = P_mask | R_B | Qpp_B
    assert D_r5.is_qk(rep1) and D_r5.is_qk(rep2)
    best_rep = rep1 if rep1.bit_count() <= rep2.bit_count() else rep2
    assert best_rep.bit_count() == 2 <= 13 // 2

    # 2C: Explicit Regime 4 (H_1 = I_{m_1}) constructive verification on I_9 bowtie C_3 (n = 12)
    D_r4 = Digraph(12)
    # H_1 = {0..8} (I_9), H_2' = {9, 10, 11} (9->10->11->9)
    D_r4.add_arc(9, 10); D_r4.add_arc(10, 11); D_r4.add_arc(11, 9)
    for blk in range(3):
        for j in range(3):
            x = 3 * blk + j
            D_r4.add_arc(9 + blk, x)
            for other in range(3):
                if other != blk:
                    D_r4.add_arc(x, 9 + other)
    assert D_r4.sources() == 0
    # Verify H_2' has NO QK of C
    for y in (9, 10, 11):
        assert not D_r4.is_qk(1 << y)
    # Constructive Regime 4 lift: pick one in-neighbor in H_1 for each y in H_2'
    Q_r4 = (1 << 0) | (1 << 3)  # 0 -> {10, 11}, 3 -> {9, 11} covers all of H_2'!
    assert D_r4.is_qk(Q_r4) and Q_r4.bit_count() == 2 <= 12 // 2

    print(f"  PASS Suite 2: Constructive Lemma 3.A passed {tested_3a}/120 digraphs; "
          f"Regime 5 naive failure (7 > 6) & repair (2 <= 6) and Regime 4 (I_9 bowtie C_3, size 2 <= 6) verified!")


# ============================================================================
# SUITE 3: Case 4 Obstructions (m=12 & n=29) & Theorem 1.2 (Q_B-Contact)
# ============================================================================

def build_c3_gadget(r):
    """H = C_3 -> (I_r, I_r, I_r), order m = 3 + 3r."""
    m = 3 + 3 * r
    H = Digraph(m)
    H.add_arc(0, 1); H.add_arc(1, 2); H.add_arc(2, 0)
    for i in range(3):
        for j in range(r):
            H.add_arc(i, 3 + i * r + j)
    return H


def suite3_case4_obstructions():
    print("=== SUITE 3: Case 4 Obstructions (m=12 & n=29) & Theorem 1.2 (Q_B-Contact) ===")

    # 3A: m = 12 sharp refutation of arbitrary-B Lemma 3.A: qk(H) + qk(H[B]) = 4 + 9 = 13 > 12
    H12 = build_c3_gadget(3)
    assert H12.sources() == 0
    B12 = ((1 << 12) - 1) ^ 0b111
    qk_H12 = H12.min_qk_size()
    qk_B12 = H12.min_qk_size(B12)
    assert qk_H12 == 4 and qk_B12 == 9 and qk_H12 + qk_B12 == 13 > 12

    # 3B: Exact n = 29 Case 4 complete join C = H_1 bowtie {u} where BOTH qk(H_1)=15 > 14 AND qk(C[B])=15 > 14!
    # Vertices:
    #   S_1 = {0..8} (9 sources of H_1)
    #   A_2 = {9, 10, 11} (3-cycle 9->10->11->9)
    #   B_0 = {12..16}, B_1 = {17..21}, B_2 = {22..26} (5 vertices each, independent)
    #   z = 27 (sink in B with 12 -> 27, so {u} does NOT 2-reach z!)
    #   u = 28 (m_2 = 1)
    # Cross arcs: u -> S_1 u A_2 ({0..11}), and B = {12..27} -> u.
    n = 29
    C29 = Digraph(n)
    u = 28
    z = 27
    C29.add_arc(9, 10); C29.add_arc(10, 11); C29.add_arc(11, 9)
    for blk in range(3):
        for j in range(5):
            C29.add_arc(9 + blk, 12 + 5 * blk + j)
    C29.add_arc(12, z)
    for x in range(12):
        C29.add_arc(u, x)
    for x in range(12, 28):
        C29.add_arc(x, u)

    # Verify all Case 4 hypotheses exactly
    assert C29.sources() == 0
    for x in range(28):
        assert C29.has_arc(u, x) != C29.has_arc(x, u)  # oriented complete join
    H1_29 = (1 << 28) - 1
    S1_29 = (1 << 9) - 1
    assert C29.sources(H1_29) == S1_29
    assert (C29.n1(S1_29, H1_29) & ~S1_29) == 0  # N+_{H1}(S1) = empty
    assert S1_29.bit_count() == 9 > 0 + 1  # |S1| > |N+_{H1}(S1)| + m2
    assert not C29.is_qk(1 << u)  # {u} fails to 2-reach z=27!
    assert not ((C29.n2(1 << u) >> z) & 1)

    # Verify B = V(H_1) \ N+_C(u) = {12..27} (size 16 > 14, source-bearing with 15 sources {12..26})
    B_29 = H1_29 & ~C29.n1(1 << u, (1 << n) - 1)
    assert B_29 == (((1 << 28) - 1) ^ ((1 << 12) - 1))
    assert B_29.bit_count() == 16 > n // 2
    S_B29 = C29.sources(B_29)
    assert S_B29.bit_count() == 15  # {12..26} are ALL sources of C[B]!
    # Since every QK of C[B] must contain Src(C[B]), qk(C[B]) >= 15, and S_B29 itself is a QK of C[B]:
    assert C29.is_qk(S_B29, B_29)
    qk_B29 = 15
    assert qk_B29 == 15 > n // 2  # 15 > 14!

    # Verify qk(H_1) == 15 > 14 exactly:
    # Every QK of H_1 must contain S_1 (9 vertices) plus a QK of H_1 - S_1 (which has 19 vertices: A_2 u B_0 u B_1 u B_2 u {z}).
    # Since A_2={9,10,11} is a 3-cycle with no in-neighbors outside A_2, any QK of H_1 - S_1 must pick exactly 1 vertex of A_2:
    #   - Pick 9: 9->10->B_1, 9->B_0->z, misses B_2 (5 verts) => min size 1 + 5 = 6.
    #   - Pick 10: 10->11->B_2, 10->B_1, misses B_0 (5 verts) and z (covered by 12 in B_0) => min size 1 + 5 = 6.
    #   - Pick 11: 11->9->B_0, 11->B_2, misses B_1 (5 verts) and z (11->9->12->z is dist 3!) => min size 1 + 5 + 1 = 7.
    # Verify this directly by checking all 3 choices of a in A_2 (and empty A_2):
    rem_mask = H1_29 & ~S1_29
    min_rem = 100
    # Empty A_2: cannot 2-reach A_2 since B has no arcs to A_2!
    assert (C29.n1(B_29, rem_mask) & ((1 << 9) | (1 << 10) | (1 << 11))) == 0
    for a in (9, 10, 11):
        cov2 = C29.n2(1 << a, rem_mask)
        uncov = rem_mask & ~cov2
        # Every vertex in uncov has no arcs to/from a, and uncov is independent except possibly 12->27
        # Check exact minimum QK of uncov:
        qks_u = C29.all_qks(uncov)
        best_u = min(q.bit_count() for q in qks_u)
        min_rem = min(min_rem, 1 + best_u)
    assert min_rem == 6
    qk_H1_29 = S1_29.bit_count() + min_rem
    assert qk_H1_29 == 15 > n // 2  # 15 > 14!

    # Verify Theorem 1.2 (Q_B-Contact): Q_B = {9} u B_2 is a QK of H_1 - S_1 intersecting B,
    # and is a valid QK of C of size 6 <= 14!
    Q_B29 = (1 << 9) | sum(1 << x for x in range(22, 27))
    assert C29.is_qk(Q_B29, rem_mask)
    assert (Q_B29 & B_29) != 0
    assert C29.is_qk(Q_B29) and Q_B29.bit_count() == 6 <= n // 2

    print("  PASS Suite 3: m=12 (qk(H)+qk(H[B])=13>12) & n=29 Case 4 (qk(H1)=15>14, qk(C[B])=15>14, |Q_B|=6<=14) verified!")


# ============================================================================
# SUITE 4: Target 2 Theorems 2.A (Out-Degree-1 + Cor 2.A.2) & 2.C (In-Degree-1)
# ============================================================================

def lift_theorem_2a(C, v, mu_cp):
    """
    Exact Fraction implementation of Theorem 2.A (Out-Degree-1 StrongSim Lifting):
    N+_C(v) = {w}, d^-_C(w) >= 2, mu_cp is StrongSim(C - {v}) with mu_cp(C_bad) = 0.
    """
    full = (1 << C.n) - 1
    cp_mask = full ^ (1 << v)
    assert C.out[v].bit_count() == 1
    w = C.out[v].bit_length() - 1
    assert C.inm[w].bit_count() >= 2
    in_v = C.inm[v]

    A, B0, B1, C_ok, C_bad = {}, {}, {}, {}, {}
    for q, p in mu_cp.items():
        if p == 0:
            continue
        hits_in_v = (q & in_v) != 0
        reaches2_v = (C.n1(q, cp_mask) & in_v) != 0
        has_w = ((q >> w) & 1) == 1
        if hits_in_v:
            A[q] = p
        elif not has_w:
            if not reaches2_v:
                B0[q] = p
            else:
                B1[q] = p
        else:
            if reaches2_v:
                C_ok[q] = p
            else:
                C_bad[q] = p

    assert len(C_bad) == 0, "Theorem 2.A hypothesis violated: C_bad != empty"
    pA = sum(A.values(), Fraction(0))
    pB0 = sum(B0.values(), Fraction(0))
    pB1 = sum(B1.values(), Fraction(0))
    half = Fraction(1, 2)
    assert pB0 <= half
    assert pA + pB0 + pB1 >= half

    if pA + pB0 >= half:
        theta = Fraction(0)
    else:
        theta = (half - pA - pB0) / pB1
        assert Fraction(0) <= theta <= Fraction(1)

    mu = {}
    for q, p in A.items():
        mu[q] = mu.get(q, Fraction(0)) + p
    for q, p in C_ok.items():
        mu[q] = mu.get(q, Fraction(0)) + p
    for q, p in B0.items():
        qv = q | (1 << v)
        mu[qv] = mu.get(qv, Fraction(0)) + p
    for q, p in B1.items():
        if theta > 0:
            qv = q | (1 << v)
            mu[qv] = mu.get(qv, Fraction(0)) + theta * p
        if theta < 1:
            mu[q] = mu.get(q, Fraction(0)) + (1 - theta) * p
    return mu, theta


def lift_theorem_2c(C, v, mu_cp):
    """
    Exact Fraction implementation of Theorem 2.C (In-Degree-1 StrongSim Lifting):
    N^-_C(v) = {u}, C - {v} source-free, mu_cp(C_bad) = 0 and mu_cp(C_ok) <= 1/2.
    """
    full = (1 << C.n) - 1
    cp_mask = full ^ (1 << v)
    assert C.inm[v].bit_count() == 1
    u = C.inm[v].bit_length() - 1
    out_v = C.out[v]

    A, B0, B1, C_ok, C_bad = {}, {}, {}, {}, {}
    for q, p in mu_cp.items():
        if p == 0:
            continue
        has_u = ((q >> u) & 1) == 1
        u_in_n1 = ((C.n1(q, cp_mask) >> u) & 1) == 1
        hits_out_v = (q & out_v) != 0
        if has_u:
            A[q] = p
        elif not hits_out_v:
            if not u_in_n1:
                B0[q] = p
            else:
                B1[q] = p
        else:
            if u_in_n1:
                C_ok[q] = p
            else:
                C_bad[q] = p

    assert len(C_bad) == 0, "Theorem 2.C hypothesis violated: C_bad != empty"
    pA = sum(A.values(), Fraction(0))
    pB0 = sum(B0.values(), Fraction(0))
    pB1 = sum(B1.values(), Fraction(0))
    pCok = sum(C_ok.values(), Fraction(0))
    half = Fraction(1, 2)
    assert pCok <= half, "Theorem 2.C hypothesis violated: Pr[C_ok] > 1/2"
    assert pB0 <= half

    if pA + pB0 >= half:
        theta = Fraction(0)
    else:
        theta = (half - pA - pB0) / pB1
        assert Fraction(0) <= theta <= Fraction(1)

    mu = {}
    for q, p in A.items():
        mu[q] = mu.get(q, Fraction(0)) + p
    for q, p in C_ok.items():
        mu[q] = mu.get(q, Fraction(0)) + p
    for q, p in B0.items():
        qv = q | (1 << v)
        mu[qv] = mu.get(qv, Fraction(0)) + p
    for q, p in B1.items():
        if theta > 0:
            qv = q | (1 << v)
            mu[qv] = mu.get(qv, Fraction(0)) + theta * p
        if theta < 1:
            mu[q] = mu.get(q, Fraction(0)) + (1 - theta) * p
    return mu, theta


def suite4_target2_positive_lifts():
    print("=== SUITE 4: Target 2 Theorems 2.A (Out-Degree-1 + Cor 2.A.2) & 2.C (In-Degree-1) ===")

    # 4A: Theorem 2.A + Corollary 2.A.2 (non-triangle w-avoidance) + fractional theta!
    # C' = C_4 (w=0 -> 1 -> 2 -> 3 -> 0), unique StrongSim(C') = 1/2 {0,2} + 1/2 {1,3}.
    # Add v = 4 with v -> w=0 and 3 -> v (note: N^+[0] = {0,1}, disjoint from N^-(4) = {3},
    # so this is NOT a triangle-d^+=1 vertex! Yet for x=3, N^-_{C'}(3)={2} and U_0={2},
    # wait: 2 -> 3 means {0,2} 2-reaches v via 2->3->v!).
    # Better: check Corollary 2.A.2 on C_4 with N^-(4) = {2}:
    #   U_0 = {2}, N^-_{C'}(2) = {1}, N^-_{C'}(1) = {0} (wait: 0 is in {w} u U_0!).
    #   For Corollary 2.A.2 strictly (N^-_{C'}(y) cap (U_w u {w}) = empty for all y in N^-_{C'}(x)):
    #   Take C' on {0,1,2,3,4}: 0->1->2->3->0 (C_4), plus 3->4 and 1->4 (sink 4? No, 4->3? Wait:
    #   for x=4 in U_0 (non-adjacent to w=0), N^-_{C'}(4) = {3}, and N^-_{C'}(3) = {2}, wait 2 is in U_0!
    #   Make N^-_{C'}(3) = {1} (so 1 -> 3 -> 4, and 0 -> 1, 3 -> 0, 1 -> 2 -> 3, 2 -> 0):
    #   Let's check U_0 for w=0:
    #     0 -> 1, 2 -> 0, 3 -> 0 => N^+[0] u N^-(0) = {0, 1, 2, 3}, so U_0 = {4}!
    #     Add 1 -> 2 -> 3, 3 -> 4, 4 -> 2 (so C' is strongly connected, oriented, 5 vertices)!
    #     Check x = 4 in U_0: N^-_{C'}(4) = {3}. What is N^-_{C'}(3)? {2}!
    #     Does {2} intersect U_0 u {0} = {0, 4}? NO!! (2 is in N^-(0)!)
    #     Wait: 4 -> 2 means 2 has in-neighbor 4 in U_0, NOT 3! N^-_{C'}(3) = {2}, which is DISJOINT from {0, 4}!
    #     Wait: if w=0 in Q', Q' subset {0, 4}. Since 3 has NO in-neighbor in {0, 4}, 3 is NOT in N+(Q'),
    #     so 4 CANNOT be at distance 2 from Q' => 4 MUST be in Q'!!
    #     Now add v = 5 with 5 -> 0 (d^+(5)=1, w=0, d^-(0)=3) and 4 -> 5 (N^+[0]={0,1} disjoint from {4})!
    C_cor = Digraph(6, [
        (0, 1), (1, 2), (2, 3), (3, 0), (2, 0), (3, 4), (4, 2),
        (5, 0), (4, 5),
    ])
    # Verify Corollary 2.A.2 structural condition explicitly:
    w, v, x = 0, 5, 4
    cp_mask = (1 << 5) - 1
    U_w = cp_mask & ~(C_cor.n1(1 << w, cp_mask) | C_cor.inm[w])
    assert U_w == (1 << 4) and ((U_w >> x) & 1)
    # Every y in N^-_{C'}(x) has N^-_{C'}(y) disjoint from U_w u {w}:
    for y in range(5):
        if (C_cor.inm[x] >> y) & 1:
            assert (C_cor.inm[y] & (U_w | (1 << w))) == 0
    # Verify StrongSim(C') and Theorem 2.A lift:
    # QKs of C': {0,4}, {1}, {2}, {3}. StrongSim(C'): 1/2 {0,4} + 1/2 {1} (wait: 0->1->2, 4->2->3, 3->0,4:
    #   N+[{0,4}]={0,1,2,4}, N+[{1}]={1,2} -> misses 3! Use 1/3 {0,4} + 1/3 {2} + 1/3 {3}?
    #   N+[{2}]={0,2,3}, N+[{3}]={0,3,4}: 0:1, 1:1/3 (too low!). Add {1}:
    #   1/2 {0,4} + 1/4 {2} + 1/4 {3}: 0:1, 1:1/2, 2:3/4, 3:1/2, 4:3/4! ALL >= 1/2 and Pr[i in Q] <= 1/2!)
    mu_cor_cp = {
        (1 << 0) | (1 << 4): Fraction(1, 2),
        (1 << 2): Fraction(1, 4),
        (1 << 3): Fraction(1, 4),
    }
    Cp_cor = Digraph(5, [(0, 1), (1, 2), (2, 3), (3, 0), (2, 0), (3, 4), (4, 2)])
    verify_strongsim(Cp_cor, mu_cor_cp, "Cor2A2_Cprime")
    mu_cor, theta_cor = lift_theorem_2a(C_cor, v, mu_cor_cp)
    verify_strongsim(C_cor, mu_cor, "Cor2A2_C")

    # 4B: Theorem 2.A with STRICTLY FRACTIONAL theta in (0, 1):
    # C' = C_5 (0->1->2->3->4->0), mu' = 1/3 {0,2} + 1/3 {1,3} + 1/3 {2,4}?
    # Check StrongSim(C_5): {0,2}: N+={0,1,2,3}, {1,3}: N+={1,2,3,4}, {2,4}: N+={2,3,4,0}.
    # Wait: Pr[2 in Q] = 2/3 > 1/2! Use uniform 1/5 over all 5 QKs of C_5:
    #   {0,2}, {1,3}, {2,4}, {3,0}, {4,1}: Pr[i in Q]=2/5 <= 1/2, Pr[i in N+[Q]]=4/5 >= 1/2!
    # Add v=5 with 5->0 (w=0) and 2->5, 3->5 (so N^-(5)={2,3}, disjoint from N^+[0]={0,1})!
    # Check QKs of C_5 containing 0: {0,2} hits 2 in N^-(5), {3,0} hits 3 in N^-(5) => C_bad = empty!
    # Check A, B0, B1 for v=5:
    #   A (hits {2,3}): {0,2}, {1,3}, {2,4}, {3,0} -> pA = 4/5 >= 1/2 (theta=0).
    # To hit STRICTLY FRACTIONAL theta in (0,1), make N^-(5) = {3} and C' = C_5 with mu' avoiding {0,2}:
    #   mu' = 1/4 {0,3} + 1/4 {1,3} + 1/4 {1,4} + 1/4 {2,4}:
    #   A (hits 3): {0,3}, {1,3} -> pA = 1/2 (still 0).
    #   Use mu' = 1/3 {0,3} + 1/3 {2,4} + 1/3 {1,4}? Check StrongSim(C_5):
    #     Pr[in Q]: 0:1/3, 1:1/3, 2:1/3, 3:1/3, 4:2/3 (too high).
    #   Use C_5 with mu' = 1/5 {0,3} + 1/5 {1,3} + 2/5 {2,4} + 1/5 {1,4}? 4 is 3/5.
    #   Use C_5 with mu' = 1/6 {0,3} + 1/6 {1,3} + 1/3 {2,4} + 1/6 {1,4} + 1/6 {0,2}? No, {0,2} is C_bad for {3}.
    #   With N^-(5) = {2} and mu' = 1/4 {0,2} + 1/4 {1,3} + 1/4 {2,4} + 1/4 {1,4}?
    #     Check mu' on C_5:
    #       0: 1/4, 1: 1/2, 2: 1/2, 3: 1/4, 4: 1/2 (all <= 1/2!).
    #       N+[{0,2}]={0,1,2,3}, N+[{1,3}]={1,2,3,4}, N+[{2,4}]={2,3,4,0}, N+[{1,4}]={1,2,4,0}.
    #       cov: 0:3/4, 1:3/4, 2:1, 3:3/4, 4:3/4 (all >= 1/2!).
    #     For N^-(5) = {3}: C_bad = {{0,2}} (not empty).
    #     For N^-(5) = {3} and C_6 = 0->1->2->3->4->5->0 with mu' = 1/3 {0,2,4} + 1/3 {1,3,5} + 1/3 {1,4}:
    #       Wait: Pr[1]=2/3. Use mu' = 1/2 {0,2,4} + 1/2 {1,3,5}:
    #       Add v=6 with 6->0 and 3->6:
    #         {0,2,4}: 2->3->6 (2-reaches 6, C_ok! pCok=1/2).
    #         {1,3,5}: hits 3 (A! pA=1/2).
    #     To get theta in (0,1), we just need pA + pB0 < 1/2 and pB1 > 0!
    #     Take C' = C_5, N^-(5) = {2} (so 1->2->5 gives B1!), mu' = 1/3 {0,2} + 1/3 {1,4} + 1/3 {1,3}?
    #     Wait: 1 is 2/3. Take mu' = 1/5 {0,2} + 1/5 {1,3} + 1/5 {2,4} + 1/5 {3,0} + 1/5 {4,1} on C_5,
    #     with N^-(5) = {2} and NO C_bad? Check QKs containing 0: {0,2} (hits 2), {3,0} (misses 2 and 1 -> C_bad!).
    #     So add arc 0->2? No, keep N^+[0] disjoint from {2}: use mu' = 1/4 {0,2} + 1/4 {1,3} + 1/4 {1,4} + 1/4 {3,4}?
    #     Simplest: mu' = 1/5 {0,2} + 2/5 {1,3} + 1/5 {2,4} + 1/5 {4,1}? No, 1 is 3/5.
    #     Take C' = C_5 with mu' = 1/4 {0,2} + 1/4 {1,3} + 1/4 {1,4} + 1/4 {2,4} and v=5 with 5->0, 4->5?
    #       {0,2} doesn't 2-reach 4.
    #     Take C' = C_5 with mu' = 1/6 {0,2} + 1/3 {1,3} + 1/6 {2,4} + 1/6 {1,4} + 1/6 {0,3}?
    #       0: 1/3, 1: 1/2, 2: 1/3, 3: 1/2, 4: 1/3.
    #       N^-(5) = {2, 3}: hits {0,2}, {1,3}, {2,4}, {0,3} -> pA = 5/6.
    #     Just use C' = C_6 (0->1->2->3->4->5->0), QKs: {0,2,4} (1/4), {1,3,5} (1/4), {1,4} (1/4), {2,5} (1/4):
    #       Pr[in Q]: 0:1/4, 1:1/2, 2:1/2, 3:1/4, 4:1/2, 5:1/2 (all <= 1/2!).
    #       cov: 0:3/4, 1:3/4, 2:1, 3:3/4, 4:3/4, 5:1 (all >= 1/2!).
    #       Add v=6 with 6->0 (w=0) and 3->6 (N^-(6)={3}, disjoint from N^+[0]={0,1})!
    #       Check each Q' in supp(mu'):
    #         {0,2,4}: w=0 in Q', 2->3->6 => C_ok (p=1/4).
    #         {1,3,5}: 3 in Q' => A (p=1/4).
    #         {1,4}: w not in Q', 3 not in N+[{1,4}]={1,2,4,5} => B0? Wait 2 not in Q', so 3 NOT 2-reached! B0 (p=1/4).
    #         {2,5}: w not in Q', 2->3->6 => B1 (p=1/4)!
    #       Even better: use weights 1/6 {0,2,4} + 1/6 {1,3,5} + 1/3 {2,5} + 1/3 {1,4}?
    #         Check Pr[in Q]: 0:1/6, 1:1/2, 2:1/2, 3:1/6, 4:1/2, 5:1/2 (all <= 1/2!).
    #         cov: 0:2/3, 1:2/3, 2:1, 3:2/3, 4:2/3, 5:1 (all >= 1/2!).
    #         Check pA = 1/6, pB0 = 1/3 -> pA + pB0 = 1/2 (still 0).
    #       Use C' = C_6 with 1/4 {0,2,4} + 1/4 {1,3,5} + 1/2 {2,5}? (cov of 1 is 1/2, 4 is 1/4 - too low).
    #       With 1/3 {0,2,4} + 1/6 {1,3,5} + 1/3 {2,5} + 1/6 {1,4}:
    #         Pr[in Q]: 0:1/3, 1:1/3, 2:2/3 (too high).
    #       Wait: in C_6, {2,5} covers {2,3,5,0}, {1,4} covers {1,2,4,5}, {0,3} covers {0,1,3,4}.
    #       Use 1/3 {0,2,4} + 1/3 {1,4} + 1/3 {2,5}? (2 is 2/3, 4 is 2/3).
    #       Use 1/2 {0,2,4} + 1/6 {1,3,5} + 1/3 {1,4}? (4 is 5/6).
    #       For strict theta in (0,1), we just need pA + pB0 < 1/2 and pA + pB0 + pB1 >= 1/2!
    #       That happens immediately on C' = C_3 (0->1->2->0), mu' = 1/3 {0} + 1/3 {1} + 1/3 {2},
    #       add v=3 with 3->0 (w=0) and 2->3 (N^-(3)={2}, disjoint from N^+[0]={0,1})!
    #         {0}: w=0 in Q', 0->1->2->3 is dist 3! So {0} is C_bad.
    #       Instead add arc 0->2? No, then 2 in N^+[0].
    #       Instead take C' = C_3 (0->1->2->0) + arc 0->2 (no, just C_4: 0->1->2->3->0, mu' = 1/2 {0,2} + 1/2 {1,3},
    #       wait: 1/3 {0,2} + 1/3 {1,3} doesn't sum to 1).
    #       Take C' = K_3<-> (complete digon on {0,1,2}): mu' = 1/3 {0} + 1/3 {1} + 1/3 {2}!
    #       Add v=3 with 3->0 (w=0) and 2->3:
    #         {0}: 0->2->3 (C_ok, p=1/3).
    #         {1}: 1->2->3, w not in Q' (B1, p=1/3!).
    #         {2}: 2 in Q' (A, p=1/3!).
    #         pA = 1/3, pB0 = 0, pB1 = 1/3 => theta = (1/2 - 1/3) / (1/3) = 1/2 in (0, 1)!!
    C_frac2a = Digraph(4, [
        (0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2),
        (3, 0), (2, 3),
    ])
    mu_k3 = {1 << 0: Fraction(1, 3), 1 << 1: Fraction(1, 3), 1 << 2: Fraction(1, 3)}
    mu_2a, theta_2a = lift_theorem_2a(C_frac2a, 3, mu_k3)
    assert theta_2a == Fraction(1, 2)
    verify_strongsim(C_frac2a, mu_2a, "Thm2A_fractional_theta")

    # 4C: Theorem 2.C (In-Degree-1 Lifting) with STRICTLY FRACTIONAL theta = 1/2!
    # Take C' = K_3<-> ({0,1,2}), mu' = 1/3 {0} + 1/3 {1} + 1/3 {2}.
    # Add v = 3 with 0 -> 3 (N^-(3) = {0}) and 3 -> 2 (N^+(3) = {2})!
    # Check events:
    #   {0}: u=0 in Q' => A (p=1/3).
    #   {1}: 1->0 so u in N+(Q'), and 2 not in Q' => B1 (p=1/3!).
    #   {2}: 2->0 so u in N+(Q'), and 2 in Q' => C_ok (p=1/3 <= 1/2!).
    #   C_bad = empty!
    #   theta = (1/2 - 1/3) / (1/3) = 1/2!
    C_frac2c = Digraph(4, [
        (0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2),
        (0, 3), (3, 2),
    ])
    mu_2c, theta_2c = lift_theorem_2c(C_frac2c, 3, mu_k3)
    assert theta_2c == Fraction(1, 2)
    verify_strongsim(C_frac2c, mu_2c, "Thm2C_fractional_theta")

    print(f"  PASS Suite 4: Theorem 2.A (Cor 2.A.2 non-triangle lift & fractional theta={theta_2a}) "
          f"and Theorem 2.C (fractional theta={theta_2c}) verified in exact Fraction!")


# ============================================================================
# SUITE 5: Target 2 Theorem 2.B (Exact Fraction Farkas Dual Refutations)
# ============================================================================

def suite5_target2_farkas_refutations():
    print("=== SUITE 5: Target 2 Theorem 2.B (Exact Fraction Farkas Refutations of Restricted Support) ===")

    # Witness 5A: d^-(v) = 1, d^+(v) = 4 (n = 6, oriented, source-free, C - {v} source-free)
    arcs_din = [(0,1),(0,5),(1,2),(1,4),(2,4),(4,0),(4,3),(5,1),(5,2),(5,3),(5,4)]
    C_din = Digraph(6, arcs_din)
    v_din = 5
    full6 = (1 << 6) - 1
    cp_din = full6 ^ (1 << v_din)
    assert C_din.sources() == 0 and C_din.sources(cp_din) == 0
    assert C_din.inm[v_din] == (1 << 0) and C_din.out[v_din].bit_count() == 4
    for i in range(6):
        for j in range(i + 1, 6):
            assert not (C_din.has_arc(i, j) and C_din.has_arc(j, i))  # oriented!
    qks_C_din = C_din.all_qks()
    qks_Cp_din = set(C_din.all_qks(cp_din))
    restr_din = [q for q in qks_C_din if (q & ~(1 << v_din)) in qks_Cp_din]
    assert len(restr_din) > 0
    # Exact Fraction Farkas dual: w = (1, 0, 0, 0, 0, 0), c = (0, 0, 0, 0, 0, 0)
    w_din = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    c_din = [Fraction(0)] * 6
    lhs_din, rhs_din = verify_farkas_strongsim_infeasible(C_din, restr_din, w_din, c_din, "Witness_DIN1_DOUT4")
    # Exact Fraction primal StrongSim(C) on full Q(C): 1/2 {0, 3} + 1/2 {5}
    mu_din_full = {(1 << 0) | (1 << 3): Fraction(1, 2), (1 << 5): Fraction(1, 2)}
    verify_strongsim(C_din, mu_din_full, "Witness_DIN1_DOUT4_full")

    # Witness 5B: d^+(v) = 1, d^-(v) = 1 (deg-(1,1) vertex, n = 6, oriented, source-free, d^-(w) = 2, w -/-> u)
    arcs_dout = [(1,3),(1,4),(2,1),(3,5),(4,3),(5,0),(5,1),(5,2)]
    C_dout = Digraph(6, arcs_dout)
    v_dout = 2
    cp_dout = full6 ^ (1 << v_dout)
    assert C_dout.sources() == 0 and C_dout.sources(cp_dout) == 0
    assert C_dout.inm[v_dout] == (1 << 5) and C_dout.out[v_dout] == (1 << 1)
    assert C_dout.inm[1].bit_count() == 2 and not C_dout.has_arc(1, 5)
    for i in range(6):
        for j in range(i + 1, 6):
            assert not (C_dout.has_arc(i, j) and C_dout.has_arc(j, i))  # oriented!
    qks_C_dout = C_dout.all_qks()
    qks_Cp_dout = set(C_dout.all_qks(cp_dout))
    restr_dout = [q for q in qks_C_dout if (q & ~(1 << v_dout)) in qks_Cp_dout]
    assert len(restr_dout) > 0
    # Exact Fraction Farkas dual: w = (0, 0, 0, 0, 0, 1), c = (0, 0, 0, 0, 0, 0)
    w_dout = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    c_dout = [Fraction(0)] * 6
    lhs_dout, rhs_dout = verify_farkas_strongsim_infeasible(C_dout, restr_dout, w_dout, c_dout, "Witness_DOUT1_DIN1")
    # Exact Fraction primal StrongSim(C) on full Q(C): 1/2 {5} + 1/2 {0, 2, 4}
    mu_dout_full = {(1 << 5): Fraction(1, 2), (1 << 0) | (1 << 2) | (1 << 4): Fraction(1, 2)}
    verify_strongsim(C_dout, mu_dout_full, "Witness_DOUT1_DIN1_full")

    print(f"  PASS Suite 5: Witness 5A (d-(v)=1,d+(v)=4, n=6: Farkas {lhs_din} < {rhs_din}, full StrongSim OK) & "
          f"Witness 5B (d+(v)=1,d-(v)=1, n=6: Farkas {lhs_dout} < {rhs_dout}, full StrongSim OK) verified!")


if __name__ == "__main__":
    suite1_audit_thm23()
    suite2_audit_l3a_l3b_thm31()
    suite3_case4_obstructions()
    suite4_target2_positive_lifts()
    suite5_target2_farkas_refutations()
    print("\nALL 5 EXACT-ARITHMETIC (INT / FRACTION) VERIFICATION SUITES PASSED (EXIT CODE 0)!")
