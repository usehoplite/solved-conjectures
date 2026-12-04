#!/usr/bin/env python3
"""Exact verification suite for Lane 109:
  1. Theorem 1 (Case-1 2-OKP + Independent Set Two Disjoint QKs & Full Integral SQK)
     covering Case-1 5-colorable, Case-1 2-acyclic+IS, and unified Case-1 2-OKP+1v.
  2. Theorem 1' (Generalized Case-2 Extension Criterion) on All-Case-2 5-colorable
     digraphs (30-choice (I, A1, A2)) including C_5 + 5 private sinks.
  3. Theorem 2 (Strengthened Case-2 2-OKP + 1v: Two-QK Pairing Theorem 4, I_bad
     independence & N^- subset N^+(r), Q2_dagger, and D-{r} Source-Peeling).
  4. Sharp Boundary Witness W15 (n=15, both sink-bearing and sink-free) refuting
     (Q1*, Q2**, Q2_dagger + Thm 4) alone and closed by D-{r} Source-Peeling (|Q|=1).
"""
import random
import sys


class Digraph:
    def __init__(self, n):
        self.n = n
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]

    def add_arc(self, u, v):
        if u != v:
            self.out[u].add(v)
            self.inn[v].add(u)

    def del_arc(self, u, v):
        self.out[u].discard(v)
        self.inn[v].discard(u)

    def nplus(self, S):
        res = set()
        for u in S:
            res |= self.out[u]
        return res

    def nminus(self, S):
        res = set()
        for u in S:
            res |= self.inn[u]
        return res

    def is_source_free(self, sub=None):
        if sub is None:
            sub = set(range(self.n))
        return all(len(self.inn[v] & sub) > 0 for v in sub)

    def is_indep(self, Q):
        return len(self.nplus(Q) & Q) == 0

    def is_ok(self, K, sub):
        return K <= sub and self.is_indep(K) and sub <= (K | self.nplus(K))

    def is_qk(self, Q, sub=None):
        if sub is None:
            sub = set(range(self.n))
        if not (Q <= sub and self.is_indep(Q)):
            return False
        d1 = Q | (self.nplus(Q) & sub)
        d2 = d1 | (self.nplus(d1) & sub)
        return sub <= d2


def find_ok(D, sub):
    """Exact backtracking out-kernel finder on induced subdigraph D[sub]."""
    def bt(rem, K):
        rem = set(rem)
        K = set(K)
        while rem:
            forced = {v for v in rem if len(D.inn[v] & rem) == 0}
            if not forced:
                break
            if not D.is_indep(K | forced):
                return None
            K |= forced
            rem -= forced | D.nplus(forced)
        if not rem:
            return K
        best = min(rem, key=lambda v: len(D.inn[v] & rem))
        if len((D.out[best] | D.inn[best]) & K) == 0:
            res = bt(rem - ({best} | D.out[best]), K | {best})
            if res is not None:
                return res
        for u in sorted(D.inn[best] & rem):
            if len((D.out[u] | D.inn[u]) & K) == 0:
                res = bt(rem - ({u} | D.out[u]), K | {u})
                if res is not None:
                    return res
        return None

    K = bt(sub, set())
    assert K is not None and D.is_ok(K, sub), "Subdigraph failed OKP!"
    return K


def construct_2okp_IS(D, A1, A2, I):
    """12-line Theorem 1 / 1' construction returning (Q1*, Q2**, aux)."""
    H = A1 | A2
    X = A2 - D.nplus(A1)
    tA1 = A1 | X
    tA2 = A2 - X
    U = tA1 - D.nplus(tA2)
    R1 = {r for r in I if len(D.inn[r] & (U | tA2)) == 0}
    KU = find_ok(D, U - D.nplus(R1))
    KW = find_ok(D, tA2 - (D.nplus(R1) | D.nplus(KU)))
    Q1 = R1 | KU | KW

    B1ss = tA1 - KU
    Y0ss = tA2 - D.nplus(B1ss)
    R2 = {r for r in (I - R1) if len(D.inn[r] & (Y0ss | B1ss)) == 0}
    KY0 = find_ok(D, Y0ss - D.nplus(R2))
    KB1 = find_ok(D, B1ss - (D.nplus(R2) | D.nplus(KY0)))
    Q2 = R2 | KY0 | KB1
    return Q1, Q2, {"R1": R1, "R2": R2, "KU": KU, "U": U, "tA1": tA1, "tA2": tA2}


def gen_2okp_IS(rng, n1, n2, nI, acyc, p, force_H_sf):
    n = n1 + n2 + nI
    D = Digraph(n)
    c1a, c2a = n1 // 2, n2 // 2
    A1 = set(range(n1))
    A2 = set(range(n1, n1 + n2))
    I = set(range(n1 + n2, n))

    def ok_arc(u, v):
        if u == v:
            return False
        if u in I and v in I:
            return False
        if u in A1 and v in A1:
            return (u < v) if acyc else ((u < c1a) != (v < c1a))
        if u in A2 and v in A2:
            return (u < v) if acyc else ((u - n1 < c2a) != (v - n1 < c2a))
        return True

    for u in range(n):
        for v in range(n):
            if ok_arc(u, v) and rng.random() < p:
                D.add_arc(u, v)
    H = A1 | A2
    for v in range(n):
        if force_H_sf and v in H and len(D.inn[v] & H) == 0:
            cands = [u for u in H if ok_arc(u, v)]
            if cands:
                D.add_arc(rng.choice(cands), v)
        if len(D.inn[v]) == 0:
            cands = [u for u in range(n) if ok_arc(u, v)]
            if cands:
                D.add_arc(rng.choice(cands), v)
    return D, A1, A2, I


def suite1_case1_2okp_IS():
    rng = random.Random(10901)
    counts = {"5-col": 0, "2-acyc+IS": 0, "2-OKP+1v": 0}
    for trial in range(600):
        n1 = rng.randint(2, 5)
        n2 = rng.randint(2, 5)
        nI = 1 if trial < 150 else rng.randint(2, 5)
        acyc = (trial % 2 == 0)
        p = rng.uniform(0.15, 0.65)
        D, A1, A2, I = gen_2okp_IS(rng, n1, n2, nI, acyc, p, force_H_sf=True)
        if not D.is_source_free() or not D.is_source_free(A1 | A2):
            continue
        Q1, Q2, _ = construct_2okp_IS(D, A1, A2, I)
        assert len(Q1 & Q2) == 0, "Q1 and Q2 not disjoint!"
        assert D.is_qk(Q1), "Q1 not a valid QK!"
        assert D.is_qk(Q2), "Q2 not a valid QK!"
        assert min(len(Q1), len(Q2)) <= D.n // 2
        if nI == 1:
            counts["2-OKP+1v"] += 1
        elif acyc:
            counts["2-acyc+IS"] += 1
        else:
            counts["5-col"] += 1
    print(f"[PASS] Suite 1 (Thm 1 Case-1 2-OKP + IS Two Disjoint QKs): {counts}")


def suite2_all_case2_5col():
    rng = random.Random(10902)
    # Explicit C_5 + 5 private sinks (10 vertices, All-Case-2 5-colorable)
    D10 = Digraph(10)
    for i in range(5):
        D10.add_arc(i, (i + 1) % 5)
        D10.add_arc(i, 5 + (i + 1) % 5)
    C10 = [{i, i + 5} for i in range(5)]
    for c in range(5):
        assert not D10.is_source_free(set(range(10)) - C10[c])
    # Verify Thm 1' finds two disjoint QKs on D10
    disj_cnt = 0
    for c in range(5):
        rem = [j for j in range(5) if j != c]
        for pi in [(0, 1), (0, 2), (0, 3)]:
            A1 = C10[rem[pi[0]]] | C10[rem[pi[1]]]
            A2 = (set(range(10)) - C10[c]) - A1
            for X1, X2 in [(A1, A2), (A2, A1)]:
                Q1, Q2, aux = construct_2okp_IS(D10, X1, X2, C10[c])
                assert D10.is_qk(Q1)
                if len(Q1 & Q2) == 0 and D10.is_qk(Q2):
                    disj_cnt += 1
    assert disj_cnt >= 10, f"Expected >=10 disjoint QK choices on C5+sinks, got {disj_cnt}"

    # Random forced-All-Case-2 5-colorable digraphs verifying Thm 1' exact criterion
    tested = 0
    for trial in range(250):
        n = rng.randint(10, 14)
        D = Digraph(n)
        col = [i % 5 for i in range(n)]
        p = rng.uniform(0.12, 0.42)
        for u in range(n):
            for v in range(n):
                if col[u] != col[v] and rng.random() < p:
                    D.add_arc(u, v)
        for i in range(5):
            req = (i + 1) % 5
            for u in range(n):
                if col[u] != req:
                    D.del_arc(u, i)
            D.add_arc(req, i)
        for v in range(n):
            if len(D.inn[v]) == 0:
                cands = [u for u in range(n) if col[u] != col[v]]
                D.add_arc(rng.choice(cands), v)
        C = [{i for i in range(n) if col[i] == c} for c in range(5)]
        if any(D.is_source_free(set(range(n)) - C[c]) for c in range(5)):
            continue
        tested += 1
        found = False
        for c in range(5):
            rem = [j for j in range(5) if j != c]
            S_I = {v for v in (set(range(n)) - C[c]) if len(D.inn[v] & (set(range(n)) - C[c])) == 0}
            for pi in [(0, 1), (0, 2), (0, 3)]:
                A1 = C[rem[pi[0]]] | C[rem[pi[1]]]
                A2 = (set(range(n)) - C[c]) - A1
                for X1, X2 in [(A1, A2), (A2, A1)]:
                    Q1, Q2, aux = construct_2okp_IS(D, X1, X2, C[c])
                    assert D.is_qk(Q1)
                    assert len(Q1 & Q2) == 0 and D.is_indep(Q2)
                    # Verify Thm 1' invariant: Q2 2-dominates V \ (KU cap S_I)
                    d1 = Q2 | D.nplus(Q2)
                    d2 = d1 | D.nplus(d1)
                    missed = set(range(n)) - d2
                    assert missed <= (aux["KU"] & S_I), "Thm 1' invariant violated!"
                    if D.is_qk(Q2):
                        found = True
        assert found, "30-choice Thm 1' missed an All-Case-2 5-colorable digraph!"
    print(f"[PASS] Suite 2 (Thm 1' All-Case-2 5-Colorable): C5+5sinks ({disj_cnt}/30 disj) + {tested}/{tested} random")


def peel_H0(D, H0):
    H = set(H0)
    K, I_src = set(), set()
    while H:
        srcs = {v for v in H if len(D.inn[v] & H) == 0}
        if not srcs:
            break
        iso = {v for v in srcs if len(D.out[v] & H) == 0}
        if iso:
            I_src |= iso
            H -= iso
        else:
            s = min(srcs)
            K.add(s)
            H -= {s} | D.out[s]
    return K, I_src, H


def suite3_case2_thm2_invariants():
    rng = random.Random(10903)
    tested = 0
    pairing_hits = 0
    ibad_checks = 0
    for trial in range(500):
        n1, n2 = rng.randint(2, 5), rng.randint(2, 5)
        D, A1, A2, I = gen_2okp_IS(rng, n1, n2, 1, trial % 2 == 0, rng.uniform(0.1, 0.45), False)
        r = n1 + n2
        if not D.is_source_free() or D.is_source_free(A1 | A2):
            continue
        tested += 1
        # Theorem 2(a): peel H0 = D - N^+[r]
        H0 = set(range(D.n)) - ({r} | D.out[r])
        K, I_src, H = peel_H0(D, H0)
        P1, P2 = (set(), set())
        if H:
            P1, P2, _ = construct_2okp_IS(D, A1 & H, A2 & H, set())
            assert len(P1 & P2) == 0 and D.is_qk(P1, H) and D.is_qk(P2, H)
        # Verify Two-QK Pairing when K cap N^-(r) == empty and exactly one P_i hits N^-(r)
        if len(K & D.inn[r]) == 0:
            h1 = len(P1 & D.inn[r]) > 0
            h2 = len(P2 & D.inn[r]) > 0
            if h1 != h2:
                pairing_hits += 1
                Qa = {r} | K | (P2 if h1 else P1)
                Qb = K | (P1 if h1 else P2) | I_src
                assert D.is_qk(Qa) and D.is_qk(Qb)
                assert len(Qa) + len(Qb) <= D.n - len(D.out[r]) <= D.n - 1
        # Verify I_bad properties: independent, N^-(I_bad) <= N^+(r), no arcs to K u H
        P = P1 if len(P1) <= len(P2) else P2
        if len((K | P) & D.inn[r]) > 0:
            d1 = (K | P) | D.nplus(K | P)
            d2 = d1 | D.nplus(d1)
            I_bad = I_src - d2
            if I_bad:
                ibad_checks += 1
                assert D.is_indep(I_bad)
                assert D.nminus(I_bad) <= D.out[r]
                assert len(D.nplus(I_bad) & (K | H)) == 0
                Qout = K | P | I_bad
                assert D.is_qk(Qout)
                if len(I_bad) <= len(D.out[r]) + 1:
                    assert len(Qout) <= D.n // 2
        # Verify Theorem 2(b): if Q2** cap N^+(r) == empty and |Q1| > n//2, Q2** u {r} is valid QK <= n//2
        Q1, Q2, _ = construct_2okp_IS(D, A1, A2, {r})
        if len(Q1) > D.n // 2 and len(Q2 & D.inn[r]) == 0 and len(Q2 & D.out[r]) == 0:
            assert D.is_qk(Q2 | {r}) and len(Q2 | {r}) <= D.n // 2
    print(f"[PASS] Suite 3 (Thm 2 Case-2 2-OKP+1v invariants): tested={tested}, pairing_hits={pairing_hits}, ibad_checks={ibad_checks}")


def suite4_w15_boundary_witness():
    for mode, label in [(0, "sink-bearing"), (1, "sink-free")]:
        D = Digraph(15)
        # r=0; A1={1..14} acyclic, A2=empty
        D.add_arc(0, 1); D.add_arc(0, 2)
        D.add_arc(1, 2); D.add_arc(1, 3)
        D.add_arc(2, 3)
        for i in range(4, 11):
            D.add_arc(2, i)
        D.add_arc(3, 0)
        for i in range(11, 15):
            D.add_arc(3, i)
        if mode == 1:
            for i in range(4, 15):
                D.add_arc(i, 0)
        assert D.is_source_free()
        if mode == 1:
            assert all(len(D.out[v]) > 0 for v in range(15))
        A1, A2 = set(range(1, 15)), set()
        # Confirm both orientations of (Q1*, Q2**, Q2_dagger) fail to reach <= 7
        for X1, X2 in [(A1, A2), (A2, A1)]:
            Q1, Q2, _ = construct_2okp_IS(D, X1, X2, {0})
            Qd = {0} | (Q2 - D.out[0])
            assert D.is_qk(Q1) and len(Q1) == 12 > 7
            assert not D.is_qk(Q2)
            assert not D.is_qk(Qd)
        # Confirm Theorem 4 fails to reach <= 7
        K, I_src, H = peel_H0(D, set(range(15)) - ({0} | D.out[0]))
        assert H == set() and K == {3} and len(I_src) == 7
        assert not D.is_qk({0} | K)
        assert D.is_qk(K | I_src) and len(K | I_src) == 8 > 7
        # Confirm Theorem 2(d) (D-{r} Source-Peeling) closes W15 with |Q| = 1 <= 7!
        K0, I0, H0p = peel_H0(D, set(range(1, 15)))
        assert K0 == {1} and H0p == set()
        assert D.is_qk(K0) and len(K0) == 1 <= 7
    print("[PASS] Suite 4 (Sharp Boundary Witness W15, sink-bearing & sink-free): refuted dag+t4, closed by D-{r} peeling (|Q|=1)")


if __name__ == "__main__":
    suite1_case1_2okp_IS()
    suite2_all_case2_5col()
    suite3_case2_thm2_invariants()
    suite4_w15_boundary_witness()
    print("ALL 4 EXACT VERIFICATION SUITES PASSED (exit 0).")
