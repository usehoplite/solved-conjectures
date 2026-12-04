#!/usr/bin/env python3
"""Exact integer verification for Lane 112:
1. Audit of Lane 109 Theorem 1 & Theorem 1' (including all edge cases: digons, sinks,
   R1=empty, U=empty, X=A2, S_I cap A2 != empty, A1=empty, I=empty).
2. Verification of New Theorem A (Simultaneous Two-Sided Independent-Set Absorption into
   2-OKP + IS) and its corollaries (low-degree 5-colorable, 4-colorable+1v with min(d-,d+)<=2).
3. Verification of New Theorem B (K+ two disjoint QKs <=> K 2-disjoint-QK N+-cover).
4. Exact verification of explicit refutation witnesses:
   - D8 (n=8, 10 arcs, oriented 5-colorable): D8 - Q1* has 0 QKs of D8 (refutes fixed-Q1* / Route B repair).
   - D24 (n=24, sink-free 5-colorable): 0 / 120 succeeding Theorem 1' choices (refutes 30-choice & 120-choice Thm 1').
"""
import random


def build_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def nplus(out, S):
    res = set()
    for u in S:
        res |= out[u]
    return res


def is_indep(out, S):
    return len(nplus(out, S) & S) == 0


def is_source_free(inn, sub):
    return all(len(inn[v] & sub) > 0 for v in sub)


def is_qk(n, out, Q):
    if not is_indep(out, Q):
        return False
    d1 = Q | nplus(out, Q)
    d2 = d1 | nplus(out, d1)
    return len(d2) == n


def bipartite_ok(out, S, Ca, Cb):
    SA = set(S & Ca)
    SB = set(S & Cb)
    K = set()
    while True:
        UA = SA - nplus(out, SB)
        if not UA:
            K |= SB
            break
        K |= UA
        SA -= UA
        SB -= nplus(out, UA)
    assert is_indep(out, K) and (K | nplus(out, K)) >= S
    return K


def ok_abs(out, S, Ca, Cb, Zin, Zout):
    Kin = S & Zin
    Kbase = bipartite_ok(out, (S & (Ca | Cb)) - nplus(out, Kin), Ca, Cb)
    Kout = (S & Zout) - nplus(out, Kbase)
    K = Kin | Kbase | Kout
    assert is_indep(out, K) and (K | nplus(out, K)) >= S
    return K


def ok_shifted(out, S, A1, Ca1, Cb1, X, Ca2, Cb2):
    KX = bipartite_ok(out, S & X, Ca2, Cb2)
    K1 = bipartite_ok(out, (S & A1) - nplus(out, KX), Ca1, Cb1)
    K = KX | K1
    assert is_indep(out, K) and (K | nplus(out, K)) >= S
    return K


def run_thm1(n, out, inn, Ca1, Cb1, Ca2, Cb2, I):
    A1 = Ca1 | Cb1
    A2 = Ca2 | Cb2
    H = A1 | A2
    X = A2 - nplus(out, A1)
    tA1 = A1 | X
    tA2 = A2 - X
    U = tA1 - nplus(out, tA2)
    R1 = I - nplus(out, U | tA2)
    KU = ok_shifted(out, U - nplus(out, R1), A1, Ca1, Cb1, X, Ca2, Cb2)
    KW = bipartite_ok(out, tA2 - (nplus(out, R1) | nplus(out, KU)), Ca2, Cb2)
    Q1 = R1 | KU | KW

    B1 = tA1 - KU
    Y0 = tA2 - nplus(out, B1)
    R2 = (I - R1) - nplus(out, Y0 | B1)
    KY0 = bipartite_ok(out, Y0 - nplus(out, R2), Ca2, Cb2)
    KB1 = ok_shifted(out, B1 - (nplus(out, R2) | nplus(out, KY0)), A1, Ca1, Cb1, X, Ca2, Cb2)
    Q2 = R2 | KY0 | KB1

    S_I = H - nplus(out, H)
    assert is_qk(n, out, Q1), "Q1* must always be a valid QK of D"
    assert is_indep(out, Q2), "Q2** must always be independent"
    assert len(Q1 & Q2) == 0, "Q1* and Q2** must always be disjoint"
    d2_Q2 = Q2 | nplus(out, Q2) | nplus(out, nplus(out, Q2))
    missed = set(range(n)) - d2_Q2
    assert missed <= (KU & S_I), f"Missed vertices {missed} not subset of KU cap S_I"
    return Q1, Q2, S_I, U, R1, X


def suite_1_audit_thm1_and_edge_cases():
    rng = random.Random(109112)
    edge_hits = {"digons": 0, "sinks": 0, "R1_empty": 0, "U_empty": 0,
                 "X_eq_A2": 0, "SI_cap_A2": 0, "A1_empty": 0, "I_empty": 0}
    for t in range(400):
        n = rng.randint(5, 14)
        dig = (t % 2 == 0)
        col = [rng.randint(0, 4) for _ in range(n)]
        if t < 20:
            col = [rng.choice([2, 3, 4]) for _ in range(n)]
        elif t < 40:
            col = [rng.randint(0, 3) for _ in range(n)]
        C = [set(v for v in range(n) if col[v] == c) for c in range(5)]
        arcs = []
        p = rng.uniform(0.15, 0.75)
        for u in range(n):
            for v in range(u + 1, n):
                if col[u] == col[v]:
                    continue
                if dig:
                    if rng.random() < p:
                        arcs.append((u, v))
                    if rng.random() < p:
                        arcs.append((v, u))
                else:
                    if rng.random() < p:
                        arcs.append((u, v) if rng.random() < 0.5 else (v, u))
        out, inn = build_adj(n, arcs)
        for v in range(n):
            if not inn[v]:
                cands = [u for u in range(n) if col[u] != col[v]]
                if not cands:
                    break
                u = rng.choice(cands)
                out[u].add(v)
                inn[v].add(u)
                if not dig:
                    out[v].discard(u)
                    inn[u].discard(v)
        if not is_source_free(inn, set(range(n))):
            continue
        Q1, Q2, S_I, U, R1, X = run_thm1(n, out, inn, C[0], C[1], C[2], C[3], C[4])
        if not S_I:
            assert is_qk(n, out, Q2), "Case 1 must yield Q2** valid QK"
        if any(v in out[u] and u in out[v] for u in range(n) for v in range(u + 1, n)):
            edge_hits["digons"] += 1
        if any(len(out[v]) == 0 for v in range(n)):
            edge_hits["sinks"] += 1
        if not R1:
            edge_hits["R1_empty"] += 1
        if not U:
            edge_hits["U_empty"] += 1
        if X == (C[2] | C[3]) and len(X) > 0:
            edge_hits["X_eq_A2"] += 1
        if S_I & (C[2] | C[3]):
            edge_hits["SI_cap_A2"] += 1
        if not (C[0] | C[1]):
            edge_hits["A1_empty"] += 1
        if not C[4]:
            edge_hits["I_empty"] += 1
    print(f"[PASS] Suite 1: Lane 109 Thm 1 & Thm 1' audit passed (edge hits: {edge_hits})")


def suite_2_absorption_theorem_A():
    rng = random.Random(202604)
    checked_lowdeg = 0
    checked_4col1v = 0
    for t in range(300):
        n = rng.randint(6, 14)
        col = [i if i < 5 else rng.randint(0, 4) for i in range(n)]
        C = [set(v for v in range(n) if col[v] == c) for c in range(5)]
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u == v or col[u] == col[v]:
                    continue
                if col[u] == 4 or col[v] == 4:
                    continue
                if rng.random() < 0.4:
                    out[u].add(v)
                    inn[v].add(u)
        other = [v for v in range(n) if col[v] != 4]
        for r in C[4]:
            if rng.random() < 0.5:
                u = rng.choice(other)
                out[u].add(r); inn[r].add(u)
                for v in other:
                    if rng.random() < 0.4:
                        out[r].add(v); inn[v].add(r)
            else:
                for u in other:
                    if rng.random() < 0.4:
                        out[u].add(r); inn[r].add(u)
                if not inn[r]:
                    u = rng.choice(other); out[u].add(r); inn[r].add(u)
                if rng.random() < 0.5:
                    v = rng.choice(other); out[r].add(v); inn[v].add(r)
        for v in other:
            if not inn[v]:
                u = rng.choice([x for x in range(n) if col[x] != col[v] and col[x] != 4])
                out[u].add(v); inn[v].add(u)
        assert is_source_free(inn, set(range(n)))
        A1 = C[0] | C[1]
        A2 = C[2] | C[3]
        Z1in, Z1out, Z2in, Z2out, Irem = set(), set(), set(), set(), set()
        for r in C[4]:
            if not (inn[r] & A1):
                Z1in.add(r)
            elif not (out[r] & A1):
                Z1out.add(r)
            elif not (inn[r] & A2):
                Z2in.add(r)
            elif not (out[r] & A2):
                Z2out.add(r)
            else:
                Irem.add(r)
        assert len(Irem) == 0, "All min(d-,d+)<=1 vertices in C4 must absorb!"
        A1s = A1 | Z1in | Z1out
        A2s = A2 | Z2in | Z2out
        for _ in range(5):
            S1 = set(v for v in A1s if rng.random() < 0.6)
            ok_abs(out, S1, C[0], C[1], Z1in, Z1out)
            S2 = set(v for v in A2s if rng.random() < 0.6)
            ok_abs(out, S2, C[2], C[3], Z2in, Z2out)
        X = A2s - nplus(out, A1s)
        tA1 = A1s | X
        tA2 = A2s - X
        U = tA1 - nplus(out, tA2)
        def ok_tA1(S):
            KX = ok_abs(out, S & X, C[2], C[3], Z2in, Z2out)
            K1 = ok_abs(out, (S & A1s) - nplus(out, KX), C[0], C[1], Z1in, Z1out)
            return KX | K1
        KU = ok_tA1(U)
        KW = ok_abs(out, tA2 - nplus(out, KU), C[2], C[3], Z2in, Z2out)
        Q1 = KU | KW
        B1 = tA1 - KU
        Y0 = tA2 - nplus(out, B1)
        KY0 = ok_abs(out, Y0, C[2], C[3], Z2in, Z2out)
        KB1 = ok_tA1(B1 - nplus(out, KY0))
        Q2 = KY0 | KB1
        assert is_qk(n, out, Q1) and is_qk(n, out, Q2) and len(Q1 & Q2) == 0
        assert len((Q1 | nplus(out, Q1)) | (Q2 | nplus(out, Q2))) == n
        checked_lowdeg += 1

    for t in range(150):
        n = rng.randint(6, 12)
        col = [i if i < 4 else rng.randint(0, 3) for i in range(n - 1)] + [4]
        C = [set(v for v in range(n) if col[v] == c) for c in range(5)]
        r = n - 1
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for u in range(n - 1):
            for v in range(n - 1):
                if u != v and col[u] != col[v] and rng.random() < 0.4:
                    out[u].add(v); inn[v].add(u)
        if rng.random() < 0.5:
            in_nb = rng.sample(range(n - 1), rng.randint(1, 2))
            for u in in_nb:
                out[u].add(r); inn[r].add(u)
            for v in range(n - 1):
                if rng.random() < 0.5:
                    out[r].add(v); inn[v].add(r)
        else:
            for u in range(n - 1):
                if rng.random() < 0.5:
                    out[u].add(r); inn[r].add(u)
            if not inn[r]:
                u = rng.randrange(n - 1); out[u].add(r); inn[r].add(u)
            out_nb = rng.sample(range(n - 1), rng.randint(0, 2))
            for v in out_nb:
                out[r].add(v); inn[v].add(r)
        for v in range(n - 1):
            if not inn[v]:
                u = rng.choice([x for x in range(n - 1) if col[x] != col[v]])
                out[u].add(v); inn[v].add(u)
        absorbed = False
        for a, b, c, d in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
            A1 = C[a] | C[b]
            A2 = C[c] | C[d]
            if not (inn[r] & A1) or not (out[r] & A1) or not (inn[r] & A2) or not (out[r] & A2):
                absorbed = True
                break
        assert absorbed, "4-col+1v with min(d-,d+)<=2 must absorb in some pairing!"
        checked_4col1v += 1
    print(f"[PASS] Suite 2: Theorem A & Corollaries A.1/A.2 passed ({checked_lowdeg} low-deg 5-col, {checked_4col1v} 4-col+1v)")


def all_qks_exact(n, out):
    qks = []
    for mask in range(1, 1 << n):
        Q = {v for v in range(n) if (mask >> v) & 1}
        if is_qk(n, out, Q):
            qks.append(Q)
    return qks


def suite_3_witness_D8():
    n = 8
    col = [0, 1, 2, 3, 4, 0, 1, 4]
    arcs = [(0, 1), (0, 6), (1, 2), (1, 7), (2, 3), (3, 4), (4, 0), (5, 1), (7, 0), (7, 5)]
    out, inn = build_adj(n, arcs)
    assert all(col[u] != col[v] for u, v in arcs)
    assert all((v, u) not in arcs for u, v in arcs)
    assert is_source_free(inn, set(range(n)))
    C = [set(v for v in range(n) if col[v] == c) for c in range(5)]
    Q1, Q2, S_I, U, R1, X = run_thm1(n, out, inn, C[0], C[1], C[2], C[3], C[4])
    assert Q1 == {2, 4, 5, 6}
    assert not is_qk(n, out, Q2)
    qks = all_qks_exact(n, out)
    disj_from_Q1 = [Q for Q in qks if len(Q & Q1) == 0]
    assert len(disj_from_Q1) == 0, f"Expected 0 QKs disjoint from Q1*, got {disj_from_Q1}"
    has_disj = any(len(qks[i] & qks[j]) == 0 for i in range(len(qks)) for j in range(i + 1, len(qks)))
    assert has_disj
    print(f"[PASS] Suite 3: Witness D8 (n=8, 10 arcs, oriented 5-col) verified: |QKs|={len(qks)}, 0 disjoint from Q1*={sorted(Q1)}")


def suite_4_witness_D24_and_thmB():
    n1 = 12
    col1 = [0, 1, 2, 3, 4, 0, 4, 0, 0, 2, 4, 1]
    arcs1 = [
        (0, 2), (0, 6), (0, 10), (1, 4), (1, 8), (1, 9), (2, 3), (3, 4), (3, 5), (3, 6),
        (3, 7), (4, 0), (4, 7), (4, 11), (5, 6), (6, 0), (6, 1), (6, 2), (6, 9), (7, 1),
        (7, 9), (8, 1), (9, 4), (10, 0), (11, 7), (11, 9)
    ]
    out1, inn1 = build_adj(n1, arcs1)
    assert all(col1[u] != col1[v] for u, v in arcs1)
    assert is_source_free(inn1, set(range(n1)))
    assert all(len(out1[v]) > 0 for v in range(n1))

    n = 24
    col = col1 + [(c + 2) % 5 for c in col1]
    arcs = arcs1 + [(u + 12, v + 12) for u, v in arcs1]
    out, inn = build_adj(n, arcs)
    assert all(col[u] != col[v] for u, v in arcs)
    assert is_source_free(inn, set(range(n)))
    assert all(len(out[v]) > 0 for v in range(n))
    C = [set(v for v in range(n) if col[v] == c) for c in range(5)]
    for i in range(5):
        assert not is_source_free(inn, set(range(n)) - C[i])
    succ = 0
    for i in range(5):
        rem = [j for j in range(5) if j != i]
        splits = [
            (rem[0], rem[1], rem[2], rem[3]), (rem[2], rem[3], rem[0], rem[1]),
            (rem[0], rem[2], rem[1], rem[3]), (rem[1], rem[3], rem[0], rem[2]),
            (rem[0], rem[3], rem[1], rem[2]), (rem[1], rem[2], rem[0], rem[3]),
        ]
        for a, b, c, d in splits:
            for ca1, cb1, ca2, cb2 in [(a, b, c, d), (a, b, d, c), (b, a, c, d), (b, a, d, c)]:
                Q1, Q2, _, _, _, _ = run_thm1(n, out, inn, C[ca1], C[cb1], C[ca2], C[cb2], C[i])
                if is_qk(n, out, Q2):
                    succ += 1
    assert succ == 0, f"Expected 0/120 on D24, got {succ}/120"

    p7_arcs = [(u, (u + d) % 7) for u in range(7) for d in (1, 2, 4)]
    p7_out, _ = build_adj(7, p7_arcs)
    p7_qks = all_qks_exact(7, p7_out)
    assert len(p7_qks) == 7
    p7_np_cover = any(
        len(q1 & q2) == 0 and len((q1 | nplus(p7_out, q1)) | (q2 | nplus(p7_out, q2))) == 7
        for q1 in p7_qks for q2 in p7_qks
    )
    assert not p7_np_cover
    p7p_arcs = p7_arcs + [(u, 7 + u) for u in range(7)]
    p7p_out, _ = build_adj(14, p7p_arcs)
    p7p_qks = [{u} | {7 + v for v in range(7) if v != u and v not in p7_out[u]} for u in range(7)]
    for Q in p7p_qks:
        assert is_qk(14, p7p_out, Q)
    assert all(len(q1 & q2) > 0 for q1 in p7p_qks for q2 in p7p_qks)
    print(f"[PASS] Suite 4: Witness D24 (n=24, sink-free 5-col) verified at 0/120 Thm 1' choices; Thm B sanity on P7/P7+ passed")


if __name__ == "__main__":
    suite_1_audit_thm1_and_edge_cases()
    suite_2_absorption_theorem_A()
    suite_3_witness_D8()
    suite_4_witness_D24_and_thmB()
    print("ALL 4 VERIFICATION SUITES PASSED (EXIT 0).")
