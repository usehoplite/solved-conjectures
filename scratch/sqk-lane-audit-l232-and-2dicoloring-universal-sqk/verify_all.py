#!/usr/bin/env python3
"""Exact integer verification for SQK Lane 233:
  Gate 1: Audit of Cross-In-Cover Projection Lemma & Theorem 3.6 (150 adversarial SF 2-dicols)
  Gate 2: Sharp Audit Catch (W6_Thm37_NoSP) & Repaired Theorems 3.7a/3.7b (200 SF 2-dicols)
  Gate 3: Exact Grow+Block-Swap cycle witnesses (new n=8 digon + n=12 oriented)
  Gate 4: Target 2B extremal refutation witnesses (W6_MaxV1_AllU & W6_MinK2_AllU)
  Gate 5: New Theorems 3.A, 3.B, 3.C (Symmetric Projection, Source-Kernel-FVS, Independent-FVS Strong-P)
  Gate 6: New Theorem 3.D (Optimal Reverse-Non-K2 Projection exact identity, dominance & revNonK2-BS)
"""
import random
import sys


class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [0] * n
        self.in_ = [0] * n
        for u, v in arcs:
            if u != v:
                self.out[u] |= 1 << v
                self.in_[v] |= 1 << u

    def has_digon(self):
        for u in range(self.n):
            if self.out[u] & self.in_[u]:
                return True
        return False

    def has_sink(self):
        return any(self.out[u] == 0 for u in range(self.n))

    def is_sf(self):
        return all(self.in_[u] != 0 for u in range(self.n))

    def is_sc(self):
        all_mask = (1 << self.n) - 1
        for s in range(self.n):
            vis = 1 << s
            q = [s]
            while q:
                u = q.pop()
                nxt = self.out[u] & ~vis
                while nxt:
                    v = (nxt & -nxt).bit_length() - 1
                    nxt &= nxt - 1
                    vis |= 1 << v
                    q.append(v)
            if vis != all_mask:
                return False
        return True

    def dag_srcs(self, mask):
        srcs = 0
        m = mask
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (self.in_[v] & mask) == 0:
                srcs |= 1 << v
        return srcs

    def is_acyclic(self, mask):
        rem = mask
        while rem:
            srcs = self.dag_srcs(rem)
            if srcs == 0:
                return False
            rem &= ~srcs
        return True

    def topo_order(self, mask):
        ord_ = []
        rem = mask
        while rem:
            srcs = self.dag_srcs(rem)
            if srcs == 0:
                raise ValueError("Cycle detected in topo_order")
            s = srcs
            while s:
                v = (s & -s).bit_length() - 1
                s &= s - 1
                ord_.append(v)
            rem &= ~srcs
        return ord_

    def dag_kernel(self, mask):
        rem = mask
        K = 0
        while rem:
            srcs = self.dag_srcs(rem)
            assert srcs != 0, "Not a DAG"
            K |= srcs
            cov = srcs
            s = srcs
            while s:
                v = (s & -s).bit_length() - 1
                s &= s - 1
                cov |= self.out[v] & rem
            rem &= ~cov
        return K

    def nplus(self, S):
        res = 0
        m = S
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            res |= self.out[v]
        return res

    def nplus_closed(self, S):
        return S | self.nplus(S)

    def nplus_le2(self, S):
        return self.nplus_closed(self.nplus_closed(S))

    def is_indep(self, S):
        m = S
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if self.out[v] & S:
                return False
        return True

    def is_qk(self, S):
        all_mask = (1 << self.n) - 1
        return self.is_indep(S) and self.nplus_le2(S) == all_mask

    def is_strong_p(self, Q1, Q2):
        all_mask = (1 << self.n) - 1
        return (
            (Q1 & Q2) == 0
            and self.is_qk(Q1)
            and self.is_qk(Q2)
            and ((self.nplus_closed(Q1) | self.nplus_closed(Q2)) == all_mask)
        )

    def is_cic(self, V1, V2):
        all_mask = (1 << self.n) - 1
        if (V1 & V2) != 0 or (V1 | V2) != all_mask:
            return False
        if not self.is_acyclic(V1) or not self.is_acyclic(V2):
            return False
        m = V1
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (self.in_[v] & V2) == 0:
                return False
        return True

    def project_topo(self, V1, V2):
        for v in self.topo_order(V1):
            if (self.in_[v] & V2) == 0:
                V1 &= ~(1 << v)
                V2 |= 1 << v
        return V1, V2

    def project_rev_non_k(self, V2, V1):
        K2 = self.dag_kernel(V2)
        ord_ = self.topo_order(V2)
        for v in reversed(ord_):
            if not (K2 & (1 << v)) and (self.in_[v] & V1) == 0:
                V2 &= ~(1 << v)
                V1 |= 1 << v
        for v in ord_:
            if (V2 & (1 << v)) and (self.in_[v] & V1) == 0:
                V2 &= ~(1 << v)
                V1 |= 1 << v
        return V2, V1

    def compute_X(self, V1, V2):
        return V2 & ~self.nplus(V1)

    def compute_U(self, V1, V2):
        return V2 & ~self.nplus_le2(self.dag_kernel(V1))

    def compute_S(self, V1, V2, s):
        S = 0
        m = V1
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (self.in_[v] & V2) == (1 << s):
                S |= 1 << v
        return S

    def block_swap(self, V1, V2, s):
        S = self.compute_S(V1, V2, s)
        return (V1 & ~S) | (1 << s), (V2 & ~(1 << s)) | S

    def grow(self, V1, V2):
        changed = True
        while changed:
            changed = False
            m = V2
            while m:
                v = (m & -m).bit_length() - 1
                m &= m - 1
                if (self.in_[v] & (V2 & ~(1 << v))) == 0:
                    continue
                nV1, nV2 = V1 | (1 << v), V2 & ~(1 << v)
                if self.is_cic(nV1, nV2):
                    V1, V2 = nV1, nV2
                    changed = True
                    break
        return V1, V2


def gen_random_2dicol(rng, n, oriented=False, indep_fvs=False):
    while True:
        k = rng.randint(1, n - 1)
        arcs = []
        pi = rng.choice([0.2, 0.35, 0.55])
        pb = rng.choice([0.18, 0.32, 0.5])
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < pi:
                    arcs.append((i, j))
        if not indep_fvs:
            for i in range(k, n):
                for j in range(i + 1, n):
                    if rng.random() < pi:
                        arcs.append((i, j))
        for i in range(k):
            for j in range(k, n):
                if oriented:
                    r = rng.random()
                    if r < pb * 0.5:
                        arcs.append((i, j))
                    elif r < pb:
                        arcs.append((j, i))
                else:
                    if rng.random() < pb:
                        arcs.append((i, j))
                    if rng.random() < pb:
                        arcs.append((j, i))
        D = Digraph(n, arcs)
        for i in range(k):
            if D.in_[i] == 0:
                j = rng.randint(k, n - 1)
                if not oriented or not (D.out[i] & (1 << j)):
                    arcs.append((j, i))
        for j in range(k, n):
            if D.in_[j] == 0:
                i = rng.randint(0, k - 1)
                if not oriented or not (D.out[j] & (1 << i)):
                    arcs.append((i, j))
        D = Digraph(n, arcs)
        if D.is_sf():
            V1_0 = (1 << k) - 1
            V2_0 = ((1 << n) - 1) ^ V1_0
            return D, V1_0, V2_0


def gate1_audit_proj_and_thm36():
    rng = random.Random(23301)
    digons = sinks = non_sc = swaps_checked = 0
    for t in range(150):
        n = 6 + (t % 9)
        D, V1_0, V2_0 = gen_random_2dicol(rng, n, oriented=(t % 3 == 0))
        if D.has_digon():
            digons += 1
        if D.has_sink():
            sinks += 1
        if not D.is_sc():
            non_sc += 1
        V1, V2 = D.project_topo(V1_0, V2_0)
        assert V2 != 0 and D.is_cic(V1, V2), "CIC Projection failed"
        assert D.is_qk(D.dag_kernel(V2)), "K2 must be QK"
        X = D.compute_X(V1, V2)
        U = D.compute_U(V1, V2)
        assert (U & ~X) == 0, "U must be subset of X"
        m = X
        while m:
            s = (m & -m).bit_length() - 1
            m &= m - 1
            S = D.compute_S(V1, V2, s)
            V1p, V2p = D.block_swap(V1, V2, s)
            assert D.is_cic(V1p, V2p), "Thm 3.6 CIC validity failed"
            src1p = D.dag_srcs(V1p)
            K1p = D.dag_kernel(V1p)
            assert (src1p & (1 << s)) != 0 and (K1p & (1 << s)) != 0, "s promotion failed"
            srcS = D.dag_srcs(S)
            src2p = D.dag_srcs(V2p)
            K2p = D.dag_kernel(V2p)
            assert (srcS & ~src2p) == 0 and (srcS & ~K2p) == 0, "src(S(s)) promotion failed"
            swaps_checked += 1
    print(
        f"[PASS] Gate 1 (Audit CIC Projection & Thm 3.6): 150/150 graphs "
        f"(digons={digons}, sinks={sinks}, non_SC={non_sc}), {swaps_checked} Block-Swaps verified"
    )


def gate2_audit_thm37_catch_and_repair():
    # Sharp 6-vertex oriented counterexample to Lane 232 Thm 3.7 (Strong-P overclaim)
    W6 = Digraph(6, [(0, 1), (1, 2), (0, 3), (1, 3), (2, 4), (4, 0), (3, 5)])
    assert W6.is_sf() and not W6.has_digon()
    V1 = (1 << 4) | (1 << 5)
    V2 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3)
    assert W6.is_cic(V1, V2)
    K2 = W6.dag_kernel(V2)
    U = W6.compute_U(V1, V2)
    assert K2 == ((1 << 0) | (1 << 2)) and U == (1 << 2)
    s = 2
    S = W6.compute_S(V1, V2, s)
    assert S == (1 << 4)
    assert ((K2 & ~(1 << s)) & ~W6.nplus(W6.dag_srcs(S))) == 0, "Thm 3.7 hypothesis must hold"
    V1p, V2p = W6.block_swap(V1, V2, s)
    K2p = W6.dag_kernel(V2p)
    assert K2p == ((1 << 1) | (1 << 4))
    assert (K2 & K2p) == 0 and W6.is_qk(K2) and W6.is_qk(K2p), "Thm 3.7a Disjoint-QK must hold"
    assert not W6.is_strong_p(K2, K2p), "Strong-P must FAIL on W6_Thm37_NoSP"
    missed = ((1 << 6) - 1) & ~(W6.nplus_closed(K2) | W6.nplus_closed(K2p))
    assert missed == (1 << 5), "Vertex 5 must be the exact missed vertex"

    # Verify Repaired Theorems 3.7a & 3.7b across 200 random SF 2-dicols
    rng = random.Random(23302)
    triggers = sp_pass = sp_fail = 0
    for t in range(200):
        n = 6 + (t % 9)
        D, V1_0, V2_0 = gen_random_2dicol(rng, n, oriented=(t % 2 == 0))
        V1, V2 = D.project_topo(V1_0, V2_0)
        K2 = D.dag_kernel(V2)
        m = D.compute_X(V1, V2)
        while m:
            s = (m & -m).bit_length() - 1
            m &= m - 1
            S = D.compute_S(V1, V2, s)
            if ((K2 & ~(1 << s)) & ~D.nplus(D.dag_srcs(S))) == 0:
                triggers += 1
                V1p, V2p = D.block_swap(V1, V2, s)
                K2p = D.dag_kernel(V2p)
                assert (K2 & K2p) == 0 and D.is_qk(K2) and D.is_qk(K2p)
                cond_37b = ((V1 & ~S) & ~D.nplus(K2 | K2p)) == 0
                is_sp = D.is_strong_p(K2, K2p)
                assert is_sp == cond_37b, "Thm 3.7b iff failed"
                if is_sp:
                    sp_pass += 1
                else:
                    sp_fail += 1
    print(
        f"[PASS] Gate 2 (Thm 3.7 Catch & Repair): W6_Thm37_NoSP verified (missed={{5}}); "
        f"200 graphs -> {triggers} triggers (100% DQK, Thm 3.7b iff 100%, SP={sp_pass}, non-SP={sp_fail})"
    )


def gate3_grow_bs_cycle_witnesses():
    # Witness 1: New n=8 cycle witness (1 digon, period 4, unique singleton U)
    W8 = Digraph(
        8,
        [
            (0, 2), (0, 3), (0, 7), (1, 6), (1, 7), (3, 4), (3, 6),
            (3, 7), (4, 2), (4, 5), (4, 7), (5, 0), (5, 6), (7, 1),
        ],
    )
    assert W8.is_sf() and W8.has_digon()
    all8 = (1 << 8) - 1
    V1, V2 = W8.project_topo(15, all8 ^ 15)
    V1, V2 = W8.grow(V1, V2)
    expected_s = [5, 4, 3, 0]
    seen = {}
    for step in range(5):
        U = W8.compute_U(V1, V2)
        assert U != 0 and (U & (U - 1)) == 0, "Expected unique singleton U"
        s = (U & -U).bit_length() - 1
        K2 = W8.dag_kernel(V2)
        # Check SymProj and Side-Swap close at step 0 with Strong-P
        V2s, V1s = W8.project_topo(V2, V1)
        assert W8.compute_U(V2s, V1s) == 0
        assert W8.is_strong_p(K2, W8.dag_kernel(V1s))
        if V1 in seen:
            assert step - seen[V1] == 4
            break
        seen[V1] = step
        assert s == expected_s[step]
        V1p, V2p = W8.block_swap(V1, V2, s)
        K2p = W8.dag_kernel(V2p)
        assert (K2 & K2p) == 0 and W8.is_qk(K2p) and not W8.is_strong_p(K2, K2p)
        V1, V2 = W8.grow(V1p, V2p)

    # Witness 2: Oriented n=12 Grow+Block-Swap cycle witness
    W12 = Digraph(
        12,
        [
            (0, 2), (0, 3), (0, 7), (0, 9), (1, 2), (1, 6), (3, 6), (7, 1), (7, 8),
            (8, 4), (8, 10), (9, 3), (9, 6), (9, 11), (10, 0), (10, 5), (11, 3), (11, 6),
        ],
    )
    assert W12.is_sf() and not W12.has_digon()
    all12 = (1 << 12) - 1
    V1, V2 = W12.project_topo(1, all12 ^ 1)
    V1, V2 = W12.grow(V1, V2)
    seen12 = {}
    hit_cycle = False
    closed_sp = False
    for step in range(30):
        U = W12.compute_U(V1, V2)
        assert U != 0
        K2 = W12.dag_kernel(V2)
        V2s, V1s = W12.project_topo(V2, V1)
        if W12.is_strong_p(K2, W12.dag_kernel(V1s)):
            closed_sp = True
        if V1 in seen12:
            period12 = step - seen12[V1]
            hit_cycle = True
            break
        seen12[V1] = step
        s = (U & -U).bit_length() - 1
        V1p, V2p = W12.block_swap(V1, V2, s)
        V1, V2 = W12.grow(V1p, V2p)
    assert hit_cycle and closed_sp
    print(
        f"[PASS] Gate 3 (Grow+Block-Swap Cycle Witnesses): W8_GrowBS_Cyc (n=8, period=4, "
        f"singleton U 5->4->3->0, DisjK2=DQK/non-SP, SymProj/SideSwap=SP at step 0) & "
        f"W12_GrowBS_Cyc (n=12 oriented, period={period12}, SymProj=SP)"
    )


def gate4_extremal_refutations():
    # W6_MaxV1_AllU: ALL globally max-|V1| CICs have U != 0
    W_maxV1 = Digraph(6, [(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (3, 0), (3, 5), (4, 2), (5, 2)])
    assert W_maxV1.is_sf() and not W_maxV1.has_digon()
    all6 = (1 << 6) - 1
    cics = [V1 for V1 in range(all6) if W_maxV1.is_cic(V1, all6 ^ V1)]
    best_v1 = max(bin(V1).count("1") for V1 in cics)
    max_cics = [V1 for V1 in cics if bin(V1).count("1") == best_v1]
    assert len(max_cics) > 0 and all(W_maxV1.compute_U(V1, all6 ^ V1) != 0 for V1 in max_cics)
    assert any(W_maxV1.compute_U(V1, all6 ^ V1) == 0 for V1 in cics)

    # W6_MinK2_AllU: ALL globally min-|K2| CICs have U != 0
    W_minK2 = Digraph(6, [(0, 1), (0, 3), (1, 2), (1, 4), (2, 4), (3, 2), (4, 5), (5, 0), (5, 2)])
    assert W_minK2.is_sf() and not W_minK2.has_digon()
    cics2 = [V1 for V1 in range(all6) if W_minK2.is_cic(V1, all6 ^ V1)]
    best_k2 = min(bin(W_minK2.dag_kernel(all6 ^ V1)).count("1") for V1 in cics2)
    min_cics = [V1 for V1 in cics2 if bin(W_minK2.dag_kernel(all6 ^ V1)).count("1") == best_k2]
    assert len(min_cics) > 0 and all(W_minK2.compute_U(V1, all6 ^ V1) != 0 for V1 in min_cics)
    assert any(W_minK2.compute_U(V1, all6 ^ V1) == 0 for V1 in cics2)
    print(
        f"[PASS] Gate 4 (Target 2B Extremal Refutations): W6_MaxV1_AllU (n=6 ori, max|V1|={best_v1}, "
        f"{len(max_cics)}/{len(max_cics)} have U!=0) & W6_MinK2_AllU (n=6 ori, min|K2|={best_k2}, "
        f"{len(min_cics)}/{len(min_cics)} have U!=0)"
    )


def gate5_theorems_3a_3b_3c():
    rng = random.Random(23305)
    # Theorem 3.A: Unconditional joint 1-step domination & exact Strong-P iff K2 & ker(D[X]) == 0
    for t in range(200):
        n = 6 + (t % 9)
        D, V1_0, V2_0 = gen_random_2dicol(rng, n, oriented=(t % 2 == 0))
        V1, V2 = D.project_topo(V1_0, V2_0)
        K2 = D.dag_kernel(V2)
        X = D.compute_X(V1, V2)
        V2s, V1s = D.project_topo(V2, V1)
        K1p = D.dag_kernel(V1s)
        all_mask = (1 << n) - 1
        assert (D.nplus_closed(K2) | D.nplus_closed(K1p)) == all_mask, "Joint 1-step dom failed"
        assert (K2 & K1p) == (K2 & D.dag_kernel(X)), "Thm 3.A intersection identity failed"
        assert D.is_strong_p(K2, K1p) == ((K2 & D.dag_kernel(X)) == 0), "Thm 3.A iff failed"

    # Theorem 3.C (and 3.B): Independent-FVS Universal Strong-P on 200 arbitrary-degree (1,inf)-dicols
    digons = sinks = non_sc = 0
    for t in range(200):
        n = 5 + (t % 11)
        D, V1_0, F = gen_random_2dicol(rng, n, oriented=(t % 3 == 0), indep_fvs=True)
        assert D.is_indep(F) and D.is_acyclic(V1_0)
        if D.has_digon():
            digons += 1
        if D.has_sink():
            sinks += 1
        if not D.is_sc():
            non_sc += 1
        V1, V2 = D.project_topo(V1_0, F)
        K2 = D.dag_kernel(V2)
        assert K2 == D.dag_srcs(V2), "Thm 3.C height<=1 implies K2 == src(V2)"
        V2s, V1s = D.project_topo(V2, V1)
        K1p = D.dag_kernel(V1s)
        assert D.is_strong_p(K2, K1p), "Thm 3.C Strong-P failed"
    print(
        f"[PASS] Gate 5 (Theorems 3.A, 3.B, 3.C): Thm 3.A 200/200 exact; "
        f"Thm 3.C Independent-FVS Strong-P 200/200 (digons={digons}, sinks={sinks}, non_SC={non_sc})"
    )


def gate6_theorem_3d_revnonk2():
    rng = random.Random(23306)
    saves = losses = max_steps = 0
    for t in range(200):
        n = 6 + (t % 10)
        D, V1_0, V2_0 = gen_random_2dicol(rng, n, oriented=(t % 2 == 0))
        V1, V2 = D.project_topo(V1_0, V2_0)
        K2 = D.dag_kernel(V2)
        X = D.compute_X(V1, V2)
        V2s, V1s = D.project_rev_non_k(V2, V1)
        assert D.is_cic(V2s, V1s), "revNonK2 must yield valid CIC"
        K1p = D.dag_kernel(V1s)
        assert (K2 & K1p) == (K2 & D.dag_srcs(X)), "Thm 3.D exact identity failed"
        ok_rev = D.is_strong_p(K2, K1p)
        assert ok_rev == ((K2 & D.dag_srcs(X)) == 0)
        ok_topo = (K2 & D.dag_kernel(X)) == 0
        if ok_rev and not ok_topo:
            saves += 1
        if ok_topo and not ok_rev:
            losses += 1

        # Verify revNonK2-Block-Swap terminates with 0 cycles
        c1, c2 = V1, V2
        seen = set()
        steps = 0
        while True:
            obs = D.dag_kernel(c2) & D.dag_srcs(D.compute_X(c1, c2))
            if obs == 0:
                max_steps = max(max_steps, steps)
                break
            assert c1 not in seen, "revNonK2-Block-Swap cycled"
            seen.add(c1)
            s = (obs & -obs).bit_length() - 1
            c1, c2 = D.block_swap(c1, c2, s)
            steps += 1
    assert losses == 0
    print(
        f"[PASS] Gate 6 (Theorem 3.D Optimal revNonK2 Projection): 200/200 exact identity "
        f"(saves over topo={saves}, losses={losses}), revNonK2-BS 0 cycles (max_steps={max_steps})"
    )


def main():
    gate1_audit_proj_and_thm36()
    gate2_audit_thm37_catch_and_repair()
    gate3_grow_bs_cycle_witnesses()
    gate4_extremal_refutations()
    gate5_theorems_3a_3b_3c()
    gate6_theorem_3d_revnonk2()
    print("\nALL 6 EXACT-INTEGER VERIFICATION GATES PASSED (0 errors).")


if __name__ == "__main__":
    main()
