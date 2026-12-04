#!/usr/bin/env python3
"""Exact integer verification for the independent audit of Lane 115 Theorems A & B,
Universal Source-Omitting Reduction (Theorem U), Airtight vs Naive CSC,
and Delta^+(D) <= 5 / Delta^-(D) <= 4 structural results."""

import random
from fractions import Fraction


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

    def source_free(self):
        return all(len(self.inn[v]) >= 1 for v in range(self.n))

    def sink_free(self):
        return all(len(self.out[v]) >= 1 for v in range(self.n))

    def max_dout(self):
        return max((len(self.out[v]) for v in range(self.n)), default=0)

    def max_din(self):
        return max((len(self.inn[v]) for v in range(self.n)), default=0)

    def induced(self, verts):
        verts = sorted(verts)
        idx = {v: i for i, v in enumerate(verts)}
        H = Digraph(len(verts))
        for v in verts:
            for w in self.out[v]:
                if w in idx:
                    H.add_arc(idx[v], idx[w])
        return H, verts


def eval_t1(D, v):
    np = {v} | D.out[v]
    S = {w for w in range(D.n) if w not in np and D.inn[w].issubset(np)}
    nS = set()
    for s in S:
        nS |= D.out[s]
    U = np | S | nS
    T = U - (np | S)
    a1 = 0 if v in nS else 1
    delta = len(S) - len(D.out[v])
    margin = len(U) - 2 * (len(S) + a1)
    assert margin == 1 - 2 * a1 - delta + len(T)
    return {"np": np, "S": S, "T": T, "U": U, "a1": a1, "delta": delta, "margin": margin}


def eval_t2_arc(D, u, x):
    assert x in D.out[u]
    np = {u, x} | D.out[u] | D.out[x]
    S = {w for w in range(D.n) if w not in np and D.inn[w].issubset(np)}
    nS = set()
    for s in S:
        nS |= D.out[s]
    U = np | S | nS
    T = U - (np | S)
    a_arc = 0 if (u in nS and x in nS) else 1
    margin = len(U) - 2 * (len(S) + a_arc)
    return {"np": np, "S": S, "T": T, "U": U, "a_arc": a_arc, "margin": margin}


def eval_p3(D, u, x1, x2):
    assert x1 in D.out[u] and x2 in D.out[x1] and x2 != u
    X = [u, x1, x2]
    np = set(X) | D.out[u] | D.out[x1] | D.out[x2]
    S = {w for w in range(D.n) if w not in np and D.inn[w].issubset(np)}
    nS = set()
    for s in S:
        nS |= D.out[s]
    U = np | S | nS
    best_a = 999
    for mask in range(1 << 3):
        A = {X[i] for i in range(3) if (mask >> i) & 1}
        if A & nS:
            continue
        if any(D.out[a] & A for a in A):
            continue
        Q0 = A | S
        nQ0 = set().union(*(D.out[q] for q in Q0)) if Q0 else set()
        n2Q0 = set().union(*(D.out[q] for q in nQ0)) if nQ0 else set()
        if np.issubset(Q0 | nQ0 | n2Q0):
            best_a = min(best_a, len(A))
    return len(U) - 2 * (len(S) + best_a) if best_a < 999 else -999


def eval_peel_t1(D, v):
    info = eval_t1(D, v)
    q_cnt = len(info["S"]) + info["a1"]
    H = set(range(D.n)) - info["U"]
    while H:
        srcs = [w for w in H if not (D.inn[w] & H)]
        if not srcs:
            break
        w = min(srcs)
        outH = D.out[w] & H
        if not outH:
            H.remove(w)
        else:
            q_cnt += 1
            H -= ({w} | outH)
    return (D.n - len(H)) - 2 * q_cnt


def verify_sqk(D, Q):
    assert len(Q) <= D.n // 2, f"|Q|={len(Q)} > floor({D.n}/2)"
    for q in Q:
        assert not (D.out[q] & Q), f"Not independent: arc from {q} into Q"
    nQ = set().union(*(D.out[q] for q in Q)) if Q else set()
    n2Q = set().union(*(D.out[q] for q in nQ)) if nQ else set()
    cov = Q | nQ | n2Q
    assert cov == set(range(D.n)), f"Uncovered vertices: {set(range(D.n)) - cov}"


def solve_delta4_sqk(D, mode="lane115"):
    """Constructive SQK solver using airtight CSC.
    mode='lane115': R1 + R2 (k_{x1}=2) + R3 (sink-omitting).
    mode='r3univ':  R1 + R3-Universal (Theorem U, Delta=0, any s0 in S(v)).
    """
    if D.n == 0:
        return set()
    assert D.source_free() and D.max_dout() <= 4

    def csc_recurse(U):
        H = set(range(D.n)) - U
        Q_cur = set()
        while H:
            srcs = [w for w in H if not (D.inn[w] & H)]
            if not srcs:
                break
            w = min(srcs)
            outH = D.out[w] & H
            if not outH:
                H.remove(w)
            else:
                Q_cur.add(w)
                H -= ({w} | outH)
        Q_star = set()
        if H:
            sub, orig = D.induced(H)
            subQ = solve_delta4_sqk(sub, mode=mode)
            Q_star = {orig[i] for i in subQ}
        return Q_cur | Q_star

    # R1
    for v in range(D.n):
        info = eval_t1(D, v)
        if info["margin"] >= 0:
            Q_rest = csc_recurse(info["U"])
            nQ_rest = set().union(*(D.out[q] for q in Q_rest)) if Q_rest else set()
            Q0 = set(info["S"])
            if info["a1"] == 1 and v not in nQ_rest:
                Q0.add(v)
            Q = Q0 | Q_rest
            verify_sqk(D, Q)
            return Q

    infos = [eval_t1(D, v) for v in range(D.n)]
    W = [v for v in range(D.n) if len(D.out[v]) > 0]
    min_delta = min(infos[v]["delta"] for v in W)
    assert min_delta == 0

    if mode == "r3univ":
        v = next(v for v in W if infos[v]["delta"] == 0)
        assert infos[v]["a1"] == 1 and len(infos[v]["T"]) == 0
        H0 = set(range(D.n)) - infos[v]["U"]
        assert all(D.inn[w] & H0 for w in H0), "H0 must already be source-free!"
        Q_rest = set()
        if H0:
            sub, orig = D.induced(H0)
            subQ = solve_delta4_sqk(sub, mode=mode)
            Q_rest = {orig[i] for i in subQ}
        nQ_rest = set().union(*(D.out[q] for q in Q_rest)) if Q_rest else set()
        s0 = min(infos[v]["S"])
        Q0 = set(infos[v]["S"]) if v in nQ_rest else ({v} | (infos[v]["S"] - {s0}))
        Q = Q0 | Q_rest
        verify_sqk(D, Q)
        return Q

    # Lane 115 mode: R2 on k_{x1}(u) = 2
    for u in W:
        if infos[u]["delta"] != 0:
            continue
        for x in sorted(D.out[u]):
            if len(D.out[x] & infos[u]["S"]) == 2:
                ainfo = eval_t2_arc(D, u, x)
                assert ainfo["margin"] >= 1
                Q_rest = csc_recurse(ainfo["U"])
                nQ_rest = set().union(*(D.out[q] for q in Q_rest)) if Q_rest else set()
                nS = set().union(*(D.out[s] for s in ainfo["S"])) if ainfo["S"] else set()
                hit = nQ_rest | nS
                Q0 = set(ainfo["S"])
                if u not in hit:
                    Q0.add(u)
                elif x not in hit:
                    Q0.add(x)
                Q = Q0 | Q_rest
                verify_sqk(D, Q)
                return Q

    # Else R3 at min-out-degree minimizer v*
    v_star = min((v for v in W if infos[v]["delta"] == 0), key=lambda v: len(D.out[v]))
    z0 = next(s for s in sorted(infos[v_star]["S"]) if len(D.out[s]) == 0)
    Q_rest = csc_recurse(infos[v_star]["U"])
    nQ_rest = set().union(*(D.out[q] for q in Q_rest)) if Q_rest else set()
    Q0 = set(infos[v_star]["S"]) if v_star in nQ_rest else ({v_star} | (infos[v_star]["S"] - {z0}))
    Q = Q0 | Q_rest
    verify_sqk(D, Q)
    return Q


def build_ck_im_partner(k, m, p, digon_partner=False):
    base = k * m
    D = Digraph(base * (1 + p))
    for b in range(k):
        nb = (b + 1) % k
        for i in range(m):
            u = b * m + i
            for j in range(m):
                D.add_arc(u, nb * m + j)
            for r in range(p):
                lf = base + u * p + r
                D.add_arc(u, lf)
                if digon_partner:
                    D.add_arc(lf, u)
                else:
                    D.add_arc(lf, b * m + (i + 1) % m)
    return D


def suite1_audit_and_csc_witness():
    print("=== Suite 1: Lane 115 Audit, CSC-Naive Witness, & Theorem U ===")
    # 1a. Explicit CSC-naive failure witness (sink-free, Delta^+ <= 4, n = 9):
    # v=0 -> {1, 2}; s=3 has N-(3)={1}, s=3 -> t=4 (so T(0)={4} != empty);
    # H0 = {5, 6, 7, 8}: w=5 has N-(5)={4} (covered source of H0!), w=5 -> {0, 6, 7, 8};
    # 6,7,8 have N-={5} and point to 1 (so D is sink-free, Delta^+ <= 4!).
    # Note: v=0 has N+[0]={0,1,2}, S(0)={3}, T(0)={4}, U(0)={0,1,2,3,4} (|U|=5, Q0={0,3} size 2, m1(0)=+1!).
    # Naive CSC deletes covered source w=5 from H0={5,6,7,8}, leaving isolated {6,7,8},
    # forcing Q_naive = {0, 3, 6, 7, 8} of size 5 > floor(9/2) = 4!
    # Airtight CSC puts w=5 in Q_cur (deleting {5,6,7,8}), then adaptive Q0 drops 0 (since 5->0!),
    # yielding Q_airtight = {3, 5} of size 2 <= 4!
    W = Digraph(9)
    W.add_arc(0, 1); W.add_arc(0, 2)
    W.add_arc(1, 3); W.add_arc(2, 1)  # make 1,2 source-free & sink-free
    W.add_arc(3, 4); W.add_arc(4, 5)
    W.add_arc(5, 0); W.add_arc(5, 6); W.add_arc(5, 7); W.add_arc(5, 8)
    W.add_arc(6, 1); W.add_arc(7, 1); W.add_arc(8, 1)
    assert W.source_free() and W.sink_free() and W.max_dout() == 4
    info0 = eval_t1(W, 0)
    assert info0["U"] == {0, 1, 2, 3, 4} and info0["S"] == {3} and info0["T"] == {4}
    assert info0["margin"] == 1  # R1 fires at v=0!
    # Verify naive CSC fails: fixing Q0={0,3}, w=5 cannot enter Q (5->0), {6,7,8} uncovered => |Q|>=5 > 4
    Q_fixed = {0, 3}
    H0 = set(range(9)) - info0["U"]
    assert H0 == {5, 6, 7, 8}
    # No independent QK of W containing {0, 3} has size <= 4!
    min_ext = 999
    for mask in range(1 << 4):
        sub = {5 + i for i in range(4) if (mask >> i) & 1}
        Q = Q_fixed | sub
        if any(W.out[q] & Q for q in Q):
            continue
        nQ = set().union(*(W.out[q] for q in Q))
        n2Q = set().union(*(W.out[q] for q in nQ))
        if (Q | nQ | n2Q) == set(range(9)):
            min_ext = min(min_ext, len(Q))
    assert min_ext == 5 and min_ext > W.n // 2
    # Verify airtight CSC succeeds:
    Q_air = solve_delta4_sqk(W, mode="lane115")
    assert len(Q_air) <= 4
    print(f"  [PASS] 9v sink-free Delta^+<=4 CSC-naive counterexample: min extension of fixed Q0={min_ext} > 4; airtight CSC gives |Q|={len(Q_air)} <= 4.")

    # 1b. Structured witnesses & 500 random Delta^+ <= 4 digraphs (both modes)
    structured = [
        ("G_18^ori", build_ck_im_partner(3, 2, 2, False)),
        ("G_24^ori", build_ck_im_partner(4, 2, 2, False)),
        ("G_18^dig2", build_ck_im_partner(3, 2, 2, True)),
        ("G_24^dig2", build_ck_im_partner(4, 2, 2, True)),
    ]
    # Add C_3[I_2]+1z+1lf
    D_sz = build_ck_im_partner(3, 2, 2, False)
    for u in range(6):
        z = 6 + u * 2
        for v in list(D_sz.out[z]):
            D_sz.del_arc(z, v)
    structured.append(("C_3[I_2]+1z+1lf", D_sz))

    for name, D in structured:
        Q0 = solve_delta4_sqk(D, mode="lane115")
        Q1 = solve_delta4_sqk(D, mode="r3univ")
        print(f"  [PASS] {name} (n={D.n}): lane115 |Q|={len(Q0)}, r3univ |Q|={len(Q1)} (bound {D.n // 2})")

    rng = random.Random(20261204)
    tested = 0
    for trial in range(500):
        n = 2 + (trial % 23)
        dig = (trial % 2 == 1)
        sp = 0.0 if (trial % 3 == 0) else (0.25 if trial % 3 == 1 else 0.45)
        D = Digraph(n)
        is_sink = [rng.random() < sp for _ in range(n)]
        if sum(not s for s in is_sink) < 2:
            is_sink[0] = is_sink[1] = False
        ns = [i for i in range(n) if not is_sink[i]]
        while len(ns) * 4 < n:
            i = next(i for i in range(n) if is_sink[i])
            is_sink[i] = False
            ns.append(i)
        ok = True
        for v in range(n):
            cand = [u for u in ns if u != v and len(D.out[u]) < 4]
            if not cand:
                ok = False
                break
            D.add_arc(rng.choice(cand), v)
        if not ok:
            continue
        for u in ns:
            tgt = rng.randint(1, 4)
            for _ in range(15):
                if len(D.out[u]) >= tgt:
                    break
                v = rng.randrange(n)
                if v != u and v not in D.out[u] and (dig or u not in D.out[v]):
                    D.add_arc(u, v)
        solve_delta4_sqk(D, mode="lane115")
        solve_delta4_sqk(D, mode="r3univ")
        tested += 1
    print(f"  [PASS] Verified both solvers on {tested} random Delta^+<=4 digraphs (ori & digons, arbitrary sinks, even & odd).")


def suite2_delta5_and_thmU():
    print("=== Suite 2: Delta^+(D) <= 5 & Theorem U (Delta=1 2-Source-Omitting) ===")
    cases = [
        ("C_3[I_3]+2p", build_ck_im_partner(3, 3, 2), 27, 1, -1, 1, 0, 3),
        ("C_4[I_3]+2p", build_ck_im_partner(4, 3, 2), 36, 1, -1, 1, -1, 1),
        ("C_5[I_3]+2p", build_ck_im_partner(5, 3, 2), 45, 1, -1, 1, -1, 0),
        ("C_6[I_3]+2p", build_ck_im_partner(6, 3, 2), 54, 1, -1, 1, -1, 0),
        ("C_3[I_2]+3p", build_ck_im_partner(3, 2, 3), 24, 1, -2, 0, 2, 6),
    ]
    for name, D, exp_n, exp_d, exp_t1, exp_p1, exp_t2a, exp_p3 in cases:
        assert D.n == exp_n and D.max_dout() == 5 and D.max_din() == 5
        infos = [eval_t1(D, v) for v in range(D.n)]
        d_star = min(x["delta"] for x in infos)
        mx_t1 = max(x["margin"] for x in infos)
        mx_p1 = max(eval_peel_t1(D, v) for v in range(D.n))
        mx_t2a = max(eval_t2_arc(D, u, x)["margin"] for u in range(D.n) for x in D.out[u])
        mx_p3 = max(eval_p3(D, u, x1, x2)
                    for u in range(D.n) for x1 in D.out[u] for x2 in D.out[x1] if x2 != u)
        assert (d_star, mx_t1, mx_p1, mx_t2a, mx_p3) == (exp_d, exp_t1, exp_p1, exp_t2a, exp_p3)
        # Verify Theorem U (Delta=1, a1=1, T=empty) fires at v=0 and leaves source-free H0
        info0 = infos[0]
        assert info0["delta"] == 1 and info0["a1"] == 1 and len(info0["T"]) == 0
        assert len(info0["U"]) == 2 * len(info0["S"])
        H0 = set(range(D.n)) - info0["U"]
        assert all(D.inn[w] & H0 for w in H0)
        print(f"  [PASS] {name} (n={D.n}): Delta*={d_star}, t1={mx_t1}, peel1={mx_p1}, t2_arc={mx_t2a}, P3={mx_p3}, ThmU(Delta=1) fires!")


def suite3_din4_sinks():
    print("=== Suite 3: Oriented Delta^-(D) <= 4 Sink-Augmented Delta^*_W Unboundedness ===")
    for k in (0, 1, 2):
        base = build_ck_im_partner(3, 2, 2)
        D = Digraph(18 + 6 * k)
        for u in range(18):
            for v in base.out[u]:
                D.add_arc(u, v)
        for u in range(6):
            for r in range(k):
                D.add_arc(u, 18 + u * k + r)
        assert D.source_free() and D.max_din() == 4 and D.max_dout() == 4 + k
        infos = [eval_t1(D, v) for v in range(D.n)]
        W = [v for v in range(D.n) if len(D.out[v]) > 0]
        d_star_W = min(infos[v]["delta"] for v in W)
        mx_t1 = max(infos[v]["margin"] for v in range(D.n))
        mx_p1 = max(eval_peel_t1(D, v) for v in range(D.n))
        assert d_star_W == k and mx_t1 == -1 and mx_p1 == 0
        print(f"  [PASS] C_3[I_2]+2p+{k}sink/hub (n={D.n}, D+={D.max_dout()}, D-=4): Delta*_W=+{d_star_W}, t1={mx_t1}, peel1={mx_p1}")


if __name__ == "__main__":
    suite1_audit_and_csc_witness()
    suite2_delta5_and_thmU()
    suite3_din4_sinks()
    print("ALL VERIFICATION SUITES PASSED (EXIT 0).")
