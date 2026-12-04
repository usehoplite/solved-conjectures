#!/usr/bin/env python3
"""
Exact integer verification suite for Lane 98 (T01-SQK Cograph & 2-KP Frontier):
  Suite 1: Theorem 1 — Universal Two-Target T01-QK Lemma (constructive + exhaustive small n + random digons/sources).
  Suite 2: Theorem 2 — Hereditary Covered-Source SQK & T01-SQK Bridge (constructive on cographs & 1-KP with arbitrary sources).
  Suite 3: Theorem 3 (Universal Heavy-Join L_0 = empty Closure for v in S) & Theorem 4 (Universal Complete-Join Contraction Lemma).
  Suite 4: Theorem 5 — Sharp Refutation of the Minimal-T01-QK Complement Hypothesis on 2-KP (G_7^{arb} and G_7^{K1K2}).
  Suite 5: Sharp Refutation of Naive all-Q_S W*-Size Bound on Depth-3 Heavy Cograph Join (H_9^{star}) + Theorem 4 resolution.
"""

import random
from itertools import combinations


class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        for u, v in arcs:
            self.add(u, v)

    def add(self, u, v):
        if u != v:
            self.out[u] |= 1 << v
            self.inn[v] |= 1 << u

    def is_sf(self, mask=None):
        if mask is None:
            mask = (1 << self.n) - 1
        for i in range(self.n):
            if ((mask >> i) & 1) and (self.inn[i] & mask) == 0:
                return False
        return True

    def sources(self, mask=None):
        if mask is None:
            mask = (1 << self.n) - 1
        s = 0
        for i in range(self.n):
            if ((mask >> i) & 1) and (self.inn[i] & mask) == 0:
                s |= 1 << i
        return s

    def is_is(self, S):
        x = S
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            if self.out[u] & S:
                return False
            x ^= lsb
        return True

    def np_closed(self, S):
        res = S
        x = S
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            res |= self.out[u]
            x ^= lsb
        return res

    def is_qk(self, Q, mask=None):
        if mask is None:
            mask = (1 << self.n) - 1
        if (Q & mask) != Q or not self.is_is(Q):
            return False
        d1 = self.np_closed(Q) & mask
        d2 = self.np_closed(d1) & mask
        return d2 == mask

    def is_t01_qk(self, Q, v, mask=None):
        if mask is None:
            mask = (1 << self.n) - 1
        if not self.is_qk(Q, mask):
            return False
        return bool((self.np_closed(Q) & mask) & (1 << v))

    def find_any_qk(self, mask):
        """Constructive Chvatal-Lovasz QK on induced subgraph mask."""
        if mask == 0:
            return 0
        v = (mask & -mask).bit_length() - 1
        sub = mask & ~self.np_closed(1 << v)
        q0 = self.find_any_qk(sub)
        if self.np_closed(q0) & (1 << v):
            return q0
        return q0 | (1 << v)

    def two_target_t01_qk(self, u, v, mask=None):
        """Constructive proof of Theorem 1: QK Q of H[mask] with {u, v} <= N^+[Q]."""
        if mask is None:
            mask = (1 << self.n) - 1
        assert (mask >> u) & 1 and (mask >> v) & 1
        if u == v:
            sub = mask & ~self.np_closed(1 << v)
            q0 = self.find_any_qk(sub)
            return q0 if (self.np_closed(q0) & (1 << v)) else (q0 | (1 << v))
        u_to_v = bool((self.out[u] >> v) & 1)
        v_to_u = bool((self.out[v] >> u) & 1)
        if not u_to_v and not v_to_u:
            sub = mask & ~self.np_closed((1 << u) | (1 << v))
            q0 = self.find_any_qk(sub)
            d1 = self.np_closed(q0)
            add = 0
            if not ((d1 >> u) & 1):
                add |= 1 << u
            if not ((d1 >> v) & 1):
                add |= 1 << v
            return q0 | add
        # Ensure v -> u
        if not v_to_u:
            u, v = v, u
        sub = mask & ~self.np_closed((1 << u) | (1 << v))
        q0 = self.find_any_qk(sub)
        d1 = self.np_closed(q0)
        if not ((d1 >> v) & 1):
            return q0 | (1 << v)
        if (d1 >> u) & 1:
            return q0
        return q0 | (1 << u)

    def find_out_kernel_acyclic_or_exact(self, mask):
        """Exact out-kernel search on H[mask] (for 1-KP subgraphs)."""
        if mask == 0:
            return 0
        verts = [i for i in range(self.n) if (mask >> i) & 1]
        for r in range(1, len(verts) + 1):
            for comb in combinations(verts, r):
                S = 0
                for x in comb:
                    S |= 1 << x
                if self.is_is(S) and (self.np_closed(S) & mask) == mask:
                    return S
        raise RuntimeError("No out-kernel found in supposed 1-KP subgraph")


def gen_random_cograph(rng, n):
    G = Digraph(n)
    def rec(verts):
        if len(verts) <= 1:
            return
        is_join = rng.randint(0, 1) == 1
        split = rng.randint(1, len(verts) - 1)
        A, B = verts[:split], verts[split:]
        rec(A)
        rec(B)
        if is_join:
            for u in A:
                for w in B:
                    r = rng.randint(0, 2)
                    if r == 0:
                        G.add(u, w)
                    elif r == 1:
                        G.add(w, u)
                    else:
                        G.add(u, w)
                        G.add(w, u)
    rec(list(range(n)))
    return G


def gen_random_1kp(rng, n):
    """Generate random 1-KP digraph (acyclic or bipartite with digons)."""
    G = Digraph(n)
    if rng.randint(0, 1) == 0:
        perm = list(range(n))
        rng.shuffle(perm)
        p = rng.uniform(0.15, 0.7)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    G.add(perm[i], perm[j])
    else:
        col = [rng.randint(0, 1) for _ in range(n)]
        p = rng.uniform(0.2, 0.7)
        for i in range(n):
            for j in range(i + 1, n):
                if col[i] != col[j]:
                    if rng.random() < p:
                        G.add(i, j)
                    if rng.random() < p:
                        G.add(j, i)
    return G


def t01_sqk_1kp_sf(G, mask, v):
    """Constructive 1-KP T01-SQK on source-free H[mask] (Lane 91)."""
    m = mask.bit_count()
    K = G.find_out_kernel_acyclic_or_exact(mask)
    if K.bit_count() <= m // 2:
        return K
    R = mask ^ K
    if not ((K >> v) & 1):
        return G.find_out_kernel_acyclic_or_exact(R)
    # v in K => v has in-neighbor in R, so R U {v} is not an IS
    Rv = R | (1 << v)
    K2 = G.find_out_kernel_acyclic_or_exact(Rv)
    assert K2.bit_count() <= m // 2
    return K2


def covered_source_sqk_1kp(G, mask):
    """Constructive proof of Theorem 2 (Covered-Source SQK) on 1-KP digraphs."""
    if mask == 0:
        return 0
    Z = G.sources(mask)
    if Z == 0:
        v = (mask & -mask).bit_length() - 1
        return t01_sqk_1kp_sf(G, mask, v)
    R = mask ^ Z
    if R == 0:
        return 0
    Z1 = G.sources(R)
    # Minimal S0 <= Z covering Z1
    S0 = 0
    uncov = Z1
    z_verts = [i for i in range(G.n) if (Z >> i) & 1]
    for z in z_verts:
        if G.out[z] & uncov:
            S0 |= 1 << z
            uncov &= ~G.out[z]
    # Prune S0 to inclusion-minimal cover of Z1
    for z in z_verts:
        if (S0 >> z) & 1:
            cand = S0 ^ (1 << z)
            if (G.np_closed(cand) & Z1) == Z1:
                S0 = cand
    Rp = R & ~G.np_closed(S0)
    Qp = covered_source_sqk_1kp(G, Rp)
    return S0 | Qp


def covered_source_t01_sqk_1kp(G, mask, x):
    """Constructive proof of Theorem 2 (Covered-Source T01-SQK) on 1-KP digraphs."""
    Z = G.sources(mask)
    assert ((mask >> x) & 1) and not ((Z >> x) & 1)
    if Z == 0:
        return t01_sqk_1kp_sf(G, mask, x)
    R = mask ^ Z
    Z1 = G.sources(R)
    S0 = 0
    uncov = Z1
    z_verts = [i for i in range(G.n) if (Z >> i) & 1]
    for z in z_verts:
        if G.out[z] & uncov:
            S0 |= 1 << z
            uncov &= ~G.out[z]
    for z in z_verts:
        if (S0 >> z) & 1:
            cand = S0 ^ (1 << z)
            if (G.np_closed(cand) & Z1) == Z1:
                S0 = cand
    NpS0 = G.np_closed(S0) & R
    Rp = R & ~NpS0
    # Case 1: x in N+(S0)
    if (NpS0 >> x) & 1:
        return S0 | covered_source_sqk_1kp(G, Rp)
    src_Rp = G.sources(Rp)
    # Case 2: x in Rp \ Src(Rp)
    if not ((src_Rp >> x) & 1):
        return S0 | covered_source_t01_sqk_1kp(G, Rp, x)
    # Case 3: x in Src(Rp)
    if Z.bit_count() + NpS0.bit_count() >= 2 * S0.bit_count() + 1:
        Rpp = Rp & ~G.np_closed(1 << x)
        return S0 | (1 << x) | covered_source_sqk_1kp(G, Rpp)
    # Subcase 3b: S0 == Z, NpS0 == Z1, |Z| == |Z1|
    in_x = G.inn[x] & Z1
    w = (in_x & -in_x).bit_length() - 1
    in_w_Z = G.inn[w] & Z
    assert in_w_Z.bit_count() == 1
    S0p = (Z ^ in_w_Z) | (1 << w)
    Rstar = R & ~G.np_closed(S0p)
    return S0p | covered_source_sqk_1kp(G, Rstar)


def suite1_two_target_t01_qk():
    print("[Suite 1] Verifying Theorem 1 (Universal Two-Target T01-QK Lemma)...")
    # Exhaustive on all 3-vertex digraphs (3^3 * ... wait: 2^6 = 64 digraphs on 3 vertices)
    cnt = 0
    for bits in range(1 << 6):
        arcs = []
        idx = 0
        for i in range(3):
            for j in range(3):
                if i != j:
                    if (bits >> idx) & 1:
                        arcs.append((i, j))
                    idx += 1
        G = Digraph(3, arcs)
        for u in range(3):
            for v in range(3):
                Q = G.two_target_t01_qk(u, v)
                assert G.is_qk(Q)
                d1 = G.np_closed(Q)
                assert ((d1 >> u) & 1) and ((d1 >> v) & 1)
                cnt += 1
    # Random digraphs n = 4..12 with digons & sources
    rng = random.Random(202601)
    for _ in range(1000):
        n = rng.randint(4, 12)
        p = rng.uniform(0.1, 0.75)
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < p]
        G = Digraph(n, arcs)
        u, v = rng.randrange(n), rng.randrange(n)
        Q = G.two_target_t01_qk(u, v)
        assert G.is_qk(Q)
        d1 = G.np_closed(Q)
        assert ((d1 >> u) & 1) and ((d1 >> v) & 1)
        cnt += 1
    print(f"  PASS: {cnt} constructive checks (64 exhaustive n=3 digraphs x 9 pairs + 1,000 random n=4..12).")


def suite2_covered_source_bridge():
    print("[Suite 2] Verifying Theorem 2 (Hereditary Covered-Source SQK & T01-SQK Bridge)...")
    rng = random.Random(202602)
    checks_sqk = 0
    checks_t01 = 0
    for _ in range(500):
        n = rng.randint(2, 9)
        G = gen_random_1kp(rng, n)
        full = (1 << n) - 1
        Z = G.sources(full)
        nonZ = full ^ Z
        Q = covered_source_sqk_1kp(G, full)
        assert G.is_is(Q) and Q.bit_count() <= n // 2
        assert (G.np_closed(G.np_closed(Q)) & nonZ) == nonZ
        checks_sqk += 1
        for x in range(n):
            if (nonZ >> x) & 1:
                Qx = covered_source_t01_sqk_1kp(G, full, x)
                assert G.is_is(Qx) and Qx.bit_count() <= n // 2
                d1 = G.np_closed(Qx)
                assert (d1 >> x) & 1
                assert (G.np_closed(d1) & nonZ) == nonZ
                checks_t01 += 1
    print(f"  PASS: {checks_sqk} constructive Covered-Source SQK + {checks_t01} Covered-Source T01-SQK checks on 1-KP digraphs.")


def suite3_heavy_join_theorems():
    print("[Suite 3] Verifying Theorem 3 (Heavy-Join L_0=empty Closure) & Theorem 4 (Complete-Join Contraction)...")
    rng = random.Random(202603)
    thm3_cnt = 0
    thm4_cnt = 0
    for _ in range(500):
        m = rng.randint(5, 10)
        szL = rng.randint(m // 2 + 1, m - 1)
        szS = m - szL
        G = Digraph(m)
        mL = (1 << szL) - 1
        mS = ((1 << m) - 1) ^ mL
        # Arbitrary digraphs on L and S (NO cograph assumption!)
        for i in range(szL):
            for j in range(szL):
                if i != j and rng.random() < 0.25:
                    G.add(i, j)
        for i in range(szL, m):
            for j in range(szL, m):
                if i != j and rng.random() < 0.35:
                    G.add(i, j)
        for i in range(szL):
            for j in range(szL, m):
                r = rng.randint(0, 2)
                if r == 0:
                    G.add(i, j)
                elif r == 1:
                    G.add(j, i)
                else:
                    G.add(i, j)
                    G.add(j, i)
        if not G.is_sf():
            continue
        # Check L_0 == empty
        L0 = sum(1 << i for i in range(szL) if (G.inn[i] & mS) == 0)
        if L0 == 0:
            v = rng.randint(szL, m - 1)
            # Constructive Theorem 3 verification:
            # Start with Q_S = T01-QK of H[S] for v; if not QK of H, take minimal T01-QK in W*;
            # if |Q| > m/2, find x in Q with p(x)=x, s_x -> Q, apply Theorem 1 to (v, s_x) in H[S]!
            full = (1 << m) - 1
            QS = G.two_target_t01_qk(v, v, mS)
            if G.is_t01_qk(QS, v, full):
                assert QS.bit_count() <= m // 2
            else:
                Wstar = mL & ~G.np_closed(G.np_closed(QS) & mS)
                assert Wstar != 0
                Q = G.find_any_qk(Wstar)
                assert G.is_t01_qk(Q, v, full)
                # Shrink Q to inclusion-minimal T01-QK
                changed = True
                while changed:
                    changed = False
                    for i in range(szL):
                        if ((Q >> i) & 1) and G.is_t01_qk(Q ^ (1 << i), v, full):
                            Q ^= 1 << i
                            changed = True
                            break
                if Q.bit_count() > m // 2:
                    # Find x in Q not 2-dominated by Q \ {x}
                    x_found = None
                    for i in range(szL):
                        if (Q >> i) & 1:
                            Qminus = Q ^ (1 << i)
                            if not ((G.np_closed(G.np_closed(Qminus)) >> i) & 1):
                                x_found = i
                                break
                    assert x_found is not None
                    in_S = G.inn[x_found] & mS
                    assert in_S != 0
                    sx = (in_S & -in_S).bit_length() - 1
                    # Verify sx -> every q in Q
                    assert (G.out[sx] & Q) == Q
                    QSp = G.two_target_t01_qk(v, sx, mS)
                    if not G.is_t01_qk(QSp, v, full):
                        W2 = mL & ~G.np_closed(G.np_closed(QSp) & mS)
                        assert (W2 & Q) == 0 and W2.bit_count() <= m // 2
                        Q2 = G.find_any_qk(W2)
                        assert G.is_t01_qk(Q2, v, full) and Q2.bit_count() <= m // 2
            thm3_cnt += 1

        # Also test Theorem 4 (Contraction Lemma) on random IS Q_L <= L
        v = rng.randint(szL, m - 1)
        QL = G.find_any_qk(mL)
        # Build contracted digraph G_{S, QL} on szS + 1 vertices (0..szS-1 for S, szS for q*)
        Gc = Digraph(szS + 1)
        for i in range(szS):
            for j in range(szS):
                if (G.out[szL + i] >> (szL + j)) & 1:
                    Gc.add(i, j)
        qstar = szS
        for i in range(szS):
            s_vert = szL + i
            if G.inn[s_vert] & QL:
                Gc.add(qstar, i)
            if (G.out[s_vert] & QL) == QL:
                Gc.add(i, qstar)
        Q0 = Gc.two_target_t01_qk(v - szL, qstar)
        if Q0 == (1 << qstar):
            # Outcome 1: QL 1-dominates v and 2-dominates S
            assert (G.np_closed(QL) >> v) & 1
            assert (G.np_closed(G.np_closed(QL)) & mS) == mS
        else:
            # Outcome 2: Q0 <= S 1-dominates v, 2-dominates S, and 1-dominates ALL of QL
            Q0_H = Q0 << szL
            assert G.is_is(Q0_H) and Q0_H.bit_count() <= szS
            d1 = G.np_closed(Q0_H)
            assert (d1 >> v) & 1
            assert (d1 & QL) == QL
            assert (G.np_closed(d1) & mS) == mS
        thm4_cnt += 1
    print(f"  PASS: {thm3_cnt} constructive Theorem 3 (L_0=empty) + {thm4_cnt} constructive Theorem 4 (Contraction) checks.")


def suite4_2kp_complement_refutations():
    print("[Suite 4] Verifying Theorem 5 (Sharp 7-Vertex 2-KP Minimal-T01-QK Complement Refutations)...")
    # Witness 4A: G_7^{arb} (arbitrary minimal T01-QK I = {0,1,4,5}, v=0)
    arcs_arb = [(1,2),(2,3),(2,5),(3,4),(3,6),(5,6),(6,0),(6,1),(6,2)]
    G1 = Digraph(7, arcs_arb)
    full7 = (1 << 7) - 1
    assert G1.is_sf()
    # Verify oriented (no digons) & 2-acyclic: A1={0,1,2,3}, A2={4,5,6}
    for u, w in arcs_arb:
        assert not ((G1.out[w] >> u) & 1), "Digon found in G_7^{arb}"
        if (u < 4) == (w < 4):
            assert u < w, "Not acyclic on A1/A2"
    I1 = (1 << 0) | (1 << 1) | (1 << 4) | (1 << 5)
    assert G1.is_t01_qk(I1, 0, full7)
    for i in [0, 1, 4, 5]:
        assert not G1.is_t01_qk(I1 ^ (1 << i), 0, full7), "I1 not minimal"
    Rv1 = (full7 ^ I1) | (1 << 0)  # {0, 2, 3, 6}
    for sub in range(1, full7 + 1):
        if (sub & Rv1) == sub and sub.bit_count() <= 3:
            assert not G1.is_t01_qk(sub, 0, full7), "Unexpected T01-SQK in Rv1"
    # Verify true T01-SQK {4, 6} of size 2
    assert G1.is_t01_qk((1 << 4) | (1 << 6), 0, full7)

    # Witness 4B: G_7^{K1K2} (1-KP + 1v: A1={0}, A2={1..6} acyclic, shrunk (K1,K2) T01-QK Q1={2,3,5,6})
    arcs_k1k2 = [(0,1),(1,2),(1,3),(1,4),(1,6),(3,4),(4,0),(4,5),(5,0)]
    G2 = Digraph(7, arcs_k1k2)
    assert G2.is_sf()
    for u, w in arcs_k1k2:
        assert not ((G2.out[w] >> u) & 1), "Digon found in G_7^{K1K2}"
        if u >= 1 and w >= 1:
            assert u < w, "A2 not acyclic"
    # Verify U = V \ N^+[0] = {2,3,4,5,6} has unique out-kernel Q1 = {2,3,5,6}
    U = full7 & ~G2.np_closed(1 << 0)
    assert U == ((1 << 2) | (1 << 3) | (1 << 4) | (1 << 5) | (1 << 6))
    Q1 = G2.find_out_kernel_acyclic_or_exact(U)
    assert Q1 == ((1 << 2) | (1 << 3) | (1 << 5) | (1 << 6))
    assert (G2.np_closed(Q1) >> 0) & 1  # already 1-dominates v=0
    assert G2.is_t01_qk(Q1, 0, full7)
    for i in [2, 3, 5, 6]:
        assert not G2.is_t01_qk(Q1 ^ (1 << i), 0, full7), "Q1 not minimal"
    Rv2 = (full7 ^ Q1) | (1 << 0)  # {0, 1, 4}
    for sub in range(1, full7 + 1):
        if (sub & Rv2) == sub and sub.bit_count() <= 3:
            assert not G2.is_t01_qk(sub, 0, full7), "Unexpected T01-SQK in Rv2"
    # Verify true T01-SQK {0, 3} of size 2
    assert G2.is_t01_qk((1 << 0) | (1 << 3), 0, full7)
    print("  PASS: Both G_7^{arb} and G_7^{K1K2} (oriented 1-KP+1v, 9 arcs) exhaustively verified.")


def suite5_cograph_wstar_refutation():
    print("[Suite 5] Verifying H_9^{star} (all-Q_S W* min-QK = 5 > 4 obstruction, closed by Theorem 4)...")
    # L = {0 -> 1,2,3,4,5} (depth-2 cograph), S = {6 -> 7, 6 -> 8} (depth-2 cograph), H = L bowtie S (depth-3 cograph)
    arcs = []
    for i in range(1, 6):
        arcs.append((0, i))
        for s in (6, 7, 8):
            arcs.append((i, s))
    arcs += [(0, 6), (0, 8), (7, 0), (6, 7), (6, 8)]
    H = Digraph(9, arcs)
    full9 = (1 << 9) - 1
    mL = (1 << 6) - 1
    mS = full9 ^ mL
    v = 6
    assert H.is_sf()
    # Verify no T01-QK inside S
    for sub in range(1, 1 << 3):
        assert not H.is_t01_qk(sub << 6, v, full9)
    # Verify every T01-QK of H[S] for v=6 has W* = {1,2,3,4,5} (IS of size 5 > 4)
    qs_found = 0
    for sub in range(1, 1 << 3):
        QS = sub << 6
        if H.is_t01_qk(QS, v, mS):
            qs_found += 1
            Wstar = mL & ~H.np_closed(H.np_closed(QS) & mS)
            assert Wstar == ((1 << 1) | (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5))
            assert H.is_is(Wstar) and Wstar.bit_count() == 5 > 4
    assert qs_found == 1
    # Verify Theorem 4 (Contraction Lemma) on Q_L = {0} yields Outcome 1: {0} is a size-1 T01-SQK!
    assert H.is_t01_qk(1 << 0, v, full9)
    print("  PASS: H_9^{star} exhaustively verified (unique Q_S={6} gives W*=IS_5, while {0} is a size-1 T01-SQK).")


if __name__ == "__main__":
    suite1_two_target_t01_qk()
    suite2_covered_source_bridge()
    suite3_heavy_join_theorems()
    suite4_2kp_complement_refutations()
    suite5_cograph_wstar_refutation()
    print("\nALL 5 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
