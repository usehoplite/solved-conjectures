#!/usr/bin/env python3
"""
Exact integer / Fraction verification suite for Lane 108:
  Target 1: Oriented Sink-Free Delta^-(D) <= 4 (delta^- = delta^+ = 1)
  Target 2: Sink-Free Delta^+(D) <= 4 (Oriented & Digons) under t <= 2 Pure-Deletion
Zero external dependencies; exit code 0 iff all checks pass.
"""

from fractions import Fraction
from itertools import product

# ---------------------------------------------------------------------------
# Digraph utilities (exact set / integer arithmetic)
# ---------------------------------------------------------------------------

def build_digraph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid arc ({u},{v})"
        out[u].add(v)
        inn[v].add(u)
    return n, out, inn

def check_basic_props(n, out, inn, oriented=False, max_in=None, max_out=None, min_out=1):
    for v in range(n):
        assert len(inn[v]) >= 1, f"Vertex {v} is a source"
        assert len(out[v]) >= min_out, f"Vertex {v} has d+={len(out[v])} < {min_out}"
        if max_in is not None:
            assert len(inn[v]) <= max_in, f"Vertex {v} has d-={len(inn[v])} > {max_in}"
        if max_out is not None:
            assert len(out[v]) <= max_out, f"Vertex {v} has d+={len(out[v])} > {max_out}"
        if oriented:
            for w in out[v]:
                assert v not in out[w], f"Digon ({v},{w}) in oriented digraph"

def is_strongly_connected(n, out):
    for s in range(n):
        vis = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in out[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) != n:
            return False
    return True

def eval_t1(n, out, inn, w):
    Nw = {w} | out[w]
    Sw = {s for s in range(n) if s not in Nw and inn[s].issubset(Nw)}
    NpS = set()
    for s in Sw:
        NpS |= out[s]
    Tw = NpS - Nw - Sw
    a1 = 0 if w in NpS else 1
    U = Nw | Sw | Tw
    margin = len(U) - 2 * (len(Sw) + a1)
    assert len(Sw) - len(out[w]) - len(Tw) - 2 * (1 - a1) == -(margin + 1)
    return margin, Sw, Tw, a1

def eval_t2_arc(n, out, inn, u, v):
    assert v in out[u]
    NX = {u, v} | out[u] | out[v]
    SX = {s for s in range(n) if s not in NX and inn[s].issubset(NX)}
    NpS = set()
    for s in SX:
        NpS |= out[s]
    U = NX | SX | NpS
    a = 0 if (u in NpS and v in NpS) else 1
    return len(U) - 2 * (len(SX) + a)

def eval_t2_is(n, out, inn, u, v):
    assert u != v and v not in out[u] and u not in out[v]
    NX = {u, v} | out[u] | out[v]
    SX = {s for s in range(n) if s not in NX and inn[s].issubset(NX)}
    NpS = set()
    for s in SX:
        NpS |= out[s]
    U = NX | SX | NpS
    a = (0 if u in NpS else 1) + (0 if v in NpS else 1)
    return len(U) - 2 * (len(SX) + a)

def full_t2_summary(n, out, inn):
    m1 = [eval_t1(n, out, inn, v)[0] for v in range(n)]
    best_t1 = max(m1)
    best_lh = max((eval_t2_arc(n, out, inn, u, next(iter(out[u]))) for u in range(n) if len(out[u]) == 1), default=-999)
    best_arc = max(eval_t2_arc(n, out, inn, u, v) for u in range(n) for v in out[u])
    best_is = max((eval_t2_is(n, out, inn, u, v) for u in range(n) for v in range(u + 1, n)
                   if v not in out[u] and u not in out[v]), default=-999)
    return best_t1, best_lh, best_is, best_arc, m1

# ---------------------------------------------------------------------------
# Suite 1: Target 1 — Exact Conservation Identity & Phi_loc^* Discharging (q=0,1)
# ---------------------------------------------------------------------------

def verify_conservation_and_v1_surplus(n, out, inn):
    S_sets, T_sets, a1s = [], [], []
    for w in range(n):
        _, Sw, Tw, a1 = eval_t1(n, out, inn, w)
        S_sets.append(Sw)
        T_sets.append(Tw)
        a1s.append(a1)
    A = [set() for _ in range(n)]
    for w in range(n):
        for u in S_sets[w]:
            A[u].add(w)
    V1 = {v for v in range(n) if len(inn[v]) == 1}

    lhs = sum(len(S_sets[w]) - len(out[w]) - len(T_sets[w]) for w in range(n))
    phi_star = []
    for v in range(n):
        union_A = set()
        for p in inn[v]:
            union_A |= A[p]
        T_inv = union_A - ({v} | inn[v])
        assert T_inv == {w for w in range(n) if v in T_sets[w]}
        assert (a1s[v] == 0) == (v in union_A)
        val = (1 if v in V1 else 0) + sum(Fraction(len(A[p]) - (1 if p in V1 else 0), len(out[p])) for p in inn[v]) \
              - len(inn[v]) - len(T_inv)
        phi_star.append(val)
        if v in V1:
            assert val - 2 * (1 - a1s[v]) <= 0, f"V1 surplus violated at {v}: {val}"
    assert sum(phi_star) == lhs, f"Conservation failed: {sum(phi_star)} != {lhs}"
    return phi_star

def build_ck_i2_2partner(k):
    H = 2 * k
    arcs = []
    for i in range(k):
        nxt = (i + 1) % k
        for a in range(2):
            for b in range(2):
                arcs.append((2 * i + a, 2 * nxt + b))
    for i in range(k):
        for a in range(2):
            h = 2 * i + a
            p = 2 * i + (1 - a)
            for t in range(2):
                lf = H + 2 * h + t
                arcs.append((h, lf))
                arcs.append((lf, p))
    return build_digraph(6 * k, arcs)

def verify_suite_1():
    # 1a. Verify exact conservation identity & V1 surplus on C_k[I_2]+2partner (k=3,4,5)
    for k in [3, 4, 5]:
        n, out, inn = build_ck_i2_2partner(k)
        check_basic_props(n, out, inn, oriented=True, max_in=4)
        phi_star = verify_conservation_and_v1_surplus(n, out, inn)
        # On C_k[I_2]+2partner, every hub has Phi_loc^* = 0 and every leaf has Phi_loc^* = 0!
        assert all(x == 0 for x in phi_star), f"Expected all Phi_loc^*=0 on C_{k}[I_2]+2p, got {phi_star[:6]}"
        # Verify Leaf-Hub Arc Upgrade (Thm 1.2) on every d+(u)=1 arc
        for u in range(n):
            if len(out[u]) == 1:
                v = next(iter(out[u]))
                mv, Sv, Tv, a1v = eval_t1(n, out, inn, v)
                mlh = eval_t2_arc(n, out, inn, u, v)
                assert u not in Sv and u not in Tv and a1v == 1
                assert mlh == mv + 1 == 0

    # 1b. Exact Fraction discharging check for v not in V_1, k in {2,3,4}, q = 1 (with p_0 in L cap V_1)
    # Enforcing C1 (d_j=1 => j not in R_int[i]) and C2 (d_j=2, j in R_int[i] => v1[i]=1 and equal R_int)
    expected_max_q1 = {2: Fraction(-1, 2), 3: Fraction(1, 6), 4: Fraction(1, 1)}
    for k in [2, 3, 4]:
        q = 1
        best = Fraction(-999)
        d_choices = [(1,)] + [(2, 3)] * (k - 1)
        v1_choices = [(1,)] + [(0, 1)] * (k - 1)
        for d_tuple in product(*d_choices):
            for v1_tuple in product(*v1_choices):
                valid_masks = []
                for i in range(k):
                    allowed = [j for j in range(1, k) if j != i and not (d_tuple[j] == 2 and v1_tuple[i] == 0)]
                    masks = []
                    for m in range(1 << len(allowed)):
                        bm = 0
                        for idx, j in enumerate(allowed):
                            if (m >> idx) & 1:
                                bm |= (1 << j)
                        masks.append(bm)
                    valid_masks.append(masks)
                for r_masks in product(*valid_masks):
                    ok_c2 = True
                    for j in range(1, k):
                        if d_tuple[j] == 2:
                            grp = [i for i in range(k) if (r_masks[i] >> j) & 1]
                            if len(grp) >= 2 and any(r_masks[i] != r_masks[grp[0]] for i in grp[1:]):
                                ok_c2 = False
                                break
                    if not ok_c2:
                        continue
                    pops = [bin(m).count("1") for m in r_masks]
                    for M in range(5):
                        es = [min(M, 4 - pops[i]) for i in range(k)]
                        if max(es) != M:
                            continue
                        val = sum(Fraction(pops[i] + es[i] - v1_tuple[i], d_tuple[i]) for i in range(k)) - k - M
                        if val > best:
                            best = val
        assert best == expected_max_q1[k], f"k={k}, q=1: got {best}, expected {expected_max_q1[k]}"
        assert best - 1 <= 0, f"k={k}, q=1 failed with -1 lh-arc: {best - 1}"

    # 1c. Verify sharp obstruction to purely local Phi_loc^* at k=4, q=2:
    # p_0, p_1 in L cap V_1 (d+=1), p_2, p_3 with d+=2, all A(p_i) = {e_1,e_2,e_3,e_4} (M=4)
    obs_q2 = Fraction(3, 1) + Fraction(3, 1) + Fraction(4, 2) + Fraction(4, 2) - 4 - 4
    assert obs_q2 == Fraction(2, 1) and obs_q2 - 1 == Fraction(1, 1) > 0

    # 1d. Verify CoreAbs(k=3, m=4) (n=36, lh=-4, t1=+1, t2_arc=+3)
    H, m = 6, 4
    L = H * m
    A_cnt = L // 4
    arcs = []
    for i in range(3):
        nxt = (i + 1) % 3
        for a in range(2):
            for b in range(2):
                arcs.append((2 * i + a, 2 * nxt + b))
    for idx in range(L):
        arcs.append((idx // m, H + idx))
        arcs.append((H + idx, H + L + idx // 4))
    core_extra = [0] * H
    ptr = 0
    for ab_i in range(A_cnt):
        for _ in range(2):
            while core_extra[ptr % H] >= 2:
                ptr += 1
            arcs.append((H + L + ab_i, ptr % H))
            core_extra[ptr % H] += 1
            ptr += 1
    n, out, inn = build_digraph(H + L + A_cnt, arcs)
    check_basic_props(n, out, inn, oriented=True, max_in=4)
    bt1, blh, bis, barc, _ = full_t2_summary(n, out, inn)
    assert bt1 == 1 and blh == -4 and barc == 3
    print("[PASS] Suite 1: Target 1 conservation, V1 surplus, exact q=1 Fraction bounds, q=2 obstruction, and CoreAbs(n=36)")

# ---------------------------------------------------------------------------
# Suite 2: Target 2 — Sharp Refutation of t=1 on 2 <= d+ <= 4 (Digons)
# ---------------------------------------------------------------------------

def build_ck_i2_2lf_dig(k):
    H = 2 * k
    arcs = []
    for i in range(k):
        nxt = (i + 1) % k
        for a in range(2):
            for b in range(2):
                arcs.append((2 * i + a, 2 * nxt + b))
        for a in range(2):
            h = 2 * i + a
            p = 2 * i + (1 - a)
            for t in range(2):
                lf = H + 2 * h + t
                arcs.append((h, lf))
                arcs.append((lf, h))
                arcs.append((lf, p))
    return build_digraph(6 * k, arcs)

def verify_suite_2():
    for k in [3, 4, 5]:
        n, out, inn = build_ck_i2_2lf_dig(k)
        check_basic_props(n, out, inn, oriented=False, max_out=4, min_out=2)
        assert is_strongly_connected(n, out)
        bt1, _, bis, barc, m1 = full_t2_summary(n, out, inn)
        assert all(x <= -1 for x in m1), f"Not all t1<=-1 at k={k}: {set(m1)}"
        assert all(m1[v] == -1 for v in range(2 * k)) and all(m1[v] == -1 for v in range(2 * k, n)) or (bt1 == -1), f"m1={set(m1)}"
        assert bt1 == -1 and bis == 0 and barc == 1
    print(f"[PASS] Suite 2: Target 2 sharp t=1 refutation on 2 <= d+ <= 4 (digons): C_k[I_2]+2dig-partner (n=18,24,30; m1_hubs={set(m1[:2*k])}, m1_leaves={set(m1[2*k:])}, t2_is=0, t2_arc=+1)")

# ---------------------------------------------------------------------------
# Suite 3: Target 2 — 21-Vertex c=2 Local Obstruction & c<=1 Arithmetic Check
# ---------------------------------------------------------------------------

def build_21v_c2_local_obstruction():
    # Vertices:
    # 0: u (d+(u)=1, u->1)
    # 1: v (d+(v)=4: v->0, 2, 3, 4; so b=1, S(u)={2}, C={3,4}, c=2)
    # 2: s_1 (d+(2)=1, 2->1, d-(2)=1 from 1)
    # 3: w_1 (d+(3)=4: 3->5, 6, 7, 8)
    # 4: w_2 (d+(4)=4: 4->9, 10, 11, 12)
    # 5, 6: a_11, a_12 (digon with 3: 5->3, 6->3; d-=1 from 3 => in S(v))
    # 7, 8: b_11, b_12 (digon 7<->8 so not in S(v); each has 3 digon-leaves!)
    #   Wait: 7 has 1 arc to 8 + 3 digon-leaves 13,14,15 (d+(7)=4); 8 has 1 arc to 7 + 3 digon-leaves 16,17,18 (d+(8)=4)
    # 9, 10: a_21, a_22 (digon with 4: 9->4, 10->4 => in S(v))
    # 11, 12: b_21, b_22 (digon 11<->12; 11 has 3 digon-leaves 19,20,21; 12 has 3 digon-leaves 22,23,24) -> n=25!
    # Wait: we can share b_11, b_12? No, keep clean n=25 (symmetric!)
    n = 25
    arcs = [
        (0, 1), (1, 0),
        (1, 2), (2, 1),
        (1, 3), (1, 4),
        # w_1 = 3 -> a_11=5, a_12=6, b_11=7, b_12=8
        (3, 5), (5, 3), (3, 6), (6, 3),
        (3, 7), (3, 8), (7, 8), (8, 7),
        # w_2 = 4 -> a_21=9, a_22=10, b_21=11, b_22=12
        (4, 9), (9, 4), (4, 10), (10, 4),
        (4, 11), (4, 12), (11, 12), (12, 11),
    ]
    # 3 digon-leaves each for 7, 8, 11, 12
    lf_id = 13
    for hub in [7, 8, 11, 12]:
        for _ in range(3):
            arcs.append((hub, lf_id))
            arcs.append((lf_id, hub))
            lf_id += 1
    assert lf_id == n
    return build_digraph(n, arcs)

def verify_suite_3():
    # 3a. Verify exact 25-vertex c=2 local obstruction
    n, out, inn = build_21v_c2_local_obstruction()
    check_basic_props(n, out, inn, oriented=False, max_out=4, min_out=1)
    assert len(out[0]) == 1 and out[0] == {1}
    assert eval_t1(n, out, inn, 0)[0] == -1
    assert eval_t1(n, out, inn, 1)[0] == -1
    assert eval_t2_arc(n, out, inn, 0, 1) == -1
    for w in out[1]:
        assert eval_t2_arc(n, out, inn, 1, w) == -1, f"Arc (1->{w}) did not fail"
    # Global graph still passes t=1 at b_11 = 7 (margin 0)
    assert eval_t1(n, out, inn, 7)[0] == 0

    # 3b. Exhaustive exact integer check of Theorem 2.2 (c <= 1 arithmetic)
    # Parameters: m >= 1, b in {0,1}, c = 1, m + b + 1 <= 4, a1_v in {0,1}, T_v >= 0, u_in_Tv in {0,1}
    for m in range(1, 4):
        for b in [0, 1]:
            if m + b + 1 > 4:
                continue
            for a1_v in [0, 1]:
                for T_v in range(0, 5):
                    for u_in_Tv in [0, 1]:
                        if u_in_Tv and (b == 1 or a1_v == 0 or T_v == 0):
                            continue
                        # If b=0, a1_v=1, u not in Tv => margin_2_arc(u->v) = margin_1(v)+1 <= -1 => m1(v) <= -2
                        extra = 1 if (b == 0 and a1_v == 1 and not u_in_Tv) else 0
                        A_min = (b + 2) + T_v + 2 * (1 - a1_v) + extra
                        for A_w in range(A_min, 5):
                            for B_w in range(0, 5 - A_w):
                                # Lower bound on margin_{2,arc}(v -> w): b + 1 + (A_w - T_v) - 3*B_w
                                lb = b + 1 + (A_w - T_v) - 3 * B_w
                                assert lb >= 0, f"c=1 bound failed: m={m},b={b},a1={a1_v},Tv={T_v},Aw={A_w},Bw={B_w} => {lb}"
    print("[PASS] Suite 3: Target 2 Theorem 2.2 (c<=1 exact check) & 25v c=2 local obstruction (u, v, u->v, all v->w = -1; t1(7)=0)")

if __name__ == "__main__":
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    print("\nALL EXACT VERIFICATION SUITES PASSED (exit 0).")
