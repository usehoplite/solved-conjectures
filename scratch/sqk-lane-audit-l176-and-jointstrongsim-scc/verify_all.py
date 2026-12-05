#!/usr/bin/env python3
"""
SQK Lane 177 — Exact Integer / Fraction Verification Suite
Covers:
  Suite 1: Independent Audit of Lane 176 (Thms 2.1-2.5, Cor 2.2, 5v CE, exact Fraction certificates)
  Suite 2: Constructive Source-Peeling Lemma & General (Non-Module) Sink-SCC Composition
  Suite 3: Exact Exhaustive Certification of ALL Strongly Connected Digraphs on n <= 5 (1+5+83+5048)
  Suite 4: New Unconditional JointStrongSim Classes (Bipartite, Universal-Vertex, Circulants)
"""

import os
import random
import subprocess
import tempfile
from fractions import Fraction


def closed_out_mask(out_mask, q):
    n1 = 0
    tmp = q
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        n1 |= out_mask[u]
        tmp ^= lsb
    return q | n1, n1


def is_b_relaxed_qk(n, out_mask, B_mask, q):
    co, n1 = closed_out_mask(out_mask, q)
    if (n1 & q) != 0:
        return False
    n2 = 0
    tmp = n1
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        n2 |= out_mask[u]
        tmp ^= lsb
    need = ((1 << n) - 1) ^ B_mask
    return ((co | n2) & need) == need


def get_b_relaxed_qks(n, out_mask, B_mask=0):
    full = (1 << n) - 1
    need = full ^ B_mask
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (out_mask[u] >> v) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    qks, cos = [], []

    def dfs(u, q, blocked):
        if u == n:
            co, n1 = closed_out_mask(out_mask, q)
            n2 = 0
            tmp = n1
            while tmp:
                lsb = tmp & -tmp
                idx = lsb.bit_length() - 1
                n2 |= out_mask[idx]
                tmp ^= lsb
            if ((co | n2) & need) == need:
                qks.append(q)
                cos.append(co)
            return
        dfs(u + 1, q, blocked)
        if not ((blocked >> u) & 1):
            dfs(u + 1, q | (1 << u), blocked | adj[u] | (1 << u))

    dfs(0, 0, 0)
    return qks, cos


def sources_mask(n, out_mask):
    has_in = 0
    for u in range(n):
        has_in |= out_mask[u]
    return ((1 << n) - 1) ^ has_in


def verify_joint_strong_sim_dist(n, out_mask, dist, B_mask=0):
    assert sum(dist.values()) == Fraction(1), f"Sum != 1: {sum(dist.values())}"
    p_in = [Fraction(0)] * n
    p_co = [Fraction(0)] * n
    for q, prob in dist.items():
        assert prob >= 0, f"Negative prob: {prob}"
        if prob == 0:
            continue
        assert is_b_relaxed_qk(n, out_mask, B_mask, q), f"Invalid QK {bin(q)}"
        co, _ = closed_out_mask(out_mask, q)
        for v in range(n):
            if (q >> v) & 1:
                p_in[v] += prob
            if (co >> v) & 1:
                p_co[v] += prob
    for v in range(n):
        assert p_in[v] <= Fraction(1, 2), f"v={v}: Pr[v in Q]={p_in[v]} > 1/2"
        assert p_co[v] >= Fraction(1, 2), f"v={v}: Pr[v in N+[Q]]={p_co[v]} < 1/2"
    return p_in, p_co


def exact_joint_strong_sim_lp(n, qks, cos):
    m = len(qks)
    assert m > 0
    rows = 2 * n + 1
    total_vars = m + 1 + 2 * n
    tab = [[Fraction(0)] * (total_vars + 1) for _ in range(rows + 1)]
    for j in range(m):
        tab[0][j] = Fraction(1)
    tab[0][-1] = Fraction(1)
    for v in range(n):
        r1 = 1 + v
        for j, q in enumerate(qks):
            tab[r1][j] = Fraction(1, 2) if ((q >> v) & 1) else Fraction(-1, 2)
        tab[r1][m] = Fraction(1)
        tab[r1][m + 1 + v] = Fraction(1)
        tab[r1][-1] = Fraction(1)

        r2 = 1 + n + v
        for j, co in enumerate(cos):
            tab[r2][j] = Fraction(-1, 2) if ((co >> v) & 1) else Fraction(1, 2)
        tab[r2][m] = Fraction(1)
        tab[r2][m + 1 + n + v] = Fraction(1)
        tab[r2][-1] = Fraction(1)

    tab[rows][m] = Fraction(-1)
    basis = [0] + [m + 1 + k for k in range(2 * n)]
    for r in range(1, rows):
        f = tab[r][0]
        if f != 0:
            for c in range(total_vars + 1):
                tab[r][c] -= f * tab[0][c]

    while True:
        pc = -1
        for c in range(total_vars):
            if tab[rows][c] < 0:
                pc = c
                break
        if pc == -1:
            break
        pr = -1
        best_ratio = None
        for r in range(rows):
            a = tab[r][pc]
            if a > 0:
                ratio = tab[r][-1] / a
                if pr == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[pr]):
                    pr = r
                    best_ratio = ratio
        assert pr != -1
        pv = tab[pr][pc]
        row_p = tab[pr]
        for c in range(total_vars + 1):
            row_p[c] /= pv
        for r in range(rows + 1):
            if r == pr:
                continue
            f = tab[r][pc]
            if f != 0:
                row_r = tab[r]
                for c in range(total_vars + 1):
                    row_r[c] -= f * row_p[c]
        basis[pr] = pc

    t_val = tab[rows][-1] - Fraction(1)
    dist = {}
    for r in range(rows):
        if basis[r] < m and tab[r][-1] > 0:
            dist[qks[basis[r]]] = tab[r][-1]
    return t_val, dist


def randomized_e2_sink_lift(n_prev, out_D, dist_prev):
    z = n_prev
    assert out_D[z] == 0, "z must be a sink"
    in_z = 0
    for u in range(n_prev):
        if (out_D[u] >> z) & 1:
            in_z |= 1 << u
    assert in_z != 0, "D must be source-free"

    e1, e2, e3 = [], [], []
    q1 = q2 = q3 = Fraction(0)
    for q, prob in dist_prev.items():
        co, n1 = closed_out_mask([out_D[u] & ((1 << n_prev) - 1) for u in range(n_prev)], q)
        if q & in_z:
            e1.append((q, prob))
            q1 += prob
        elif n1 & in_z:
            e2.append((q, prob))
            q2 += prob
        else:
            e3.append((q, prob))
            q3 += prob

    assert q3 <= Fraction(1, 2), f"q3={q3} > 1/2"
    lam = Fraction(0) if q2 == 0 else min(Fraction(1), (Fraction(1, 2) - q3) / q2)
    assert Fraction(0) <= lam <= Fraction(1)

    dist_new = {}
    for q, prob in e1:
        dist_new[q] = dist_new.get(q, Fraction(0)) + prob
    for q, prob in e2:
        if lam > 0:
            dist_new[q | (1 << z)] = dist_new.get(q | (1 << z), Fraction(0)) + prob * lam
        if lam < 1:
            dist_new[q] = dist_new.get(q, Fraction(0)) + prob * (Fraction(1) - lam)
    for q, prob in e3:
        dist_new[q | (1 << z)] = dist_new.get(q | (1 << z), Fraction(0)) + prob
    return dist_new, (q1, q2, q3, lam)


def audit_lane_176():
    print("[Suite 1] Auditing Lane 176 (Thms 2.1-2.5, Cor 2.2)...")

    # 1a. Exact 5-vertex oriented counterexample to naive deterministic sink-lift
    out_5 = [
        (1 << 1) | (1 << 3),
        (1 << 2) | (1 << 3),
        (1 << 0) | (1 << 3),
        (1 << 4),
        0,
    ]
    out_4 = [out_5[u] & 15 for u in range(4)]
    mu_4 = {1 << 0: Fraction(1, 3), 1 << 1: Fraction(1, 3), 1 << 2: Fraction(1, 3)}
    verify_joint_strong_sim_dist(4, out_4, mu_4)

    pr_4_naive = Fraction(0)
    for q, prob in mu_4.items():
        co, _ = closed_out_mask(out_5, q)
        if (co >> 4) & 1:
            pr_4_naive += prob
    assert pr_4_naive == Fraction(0) < Fraction(1, 2)

    mu_5, (q1, q2, q3, lam) = randomized_e2_sink_lift(4, out_5, mu_4)
    assert (q1, q2, q3, lam) == (Fraction(0), Fraction(1), Fraction(0), Fraction(1, 2))
    p_in5, p_co5 = verify_joint_strong_sim_dist(5, out_5, mu_5)
    assert p_in5[4] == Fraction(1, 2) and p_co5[4] == Fraction(1, 2)

    # 1b. Randomized E2-Lift edge cases: digons and q2 = 0
    out_digon_sink = [(1 << 1) | (1 << 2), (1 << 0), 0]
    mu_digon = {1 << 0: Fraction(1, 2), 1 << 1: Fraction(1, 2)}
    mu_ds, _ = randomized_e2_sink_lift(2, out_digon_sink, mu_digon)
    verify_joint_strong_sim_dist(3, out_digon_sink, mu_ds)

    out_c4_sink = [(1 << 1) | (1 << 4), (1 << 2) | (1 << 4), (1 << 3) | (1 << 4), (1 << 0) | (1 << 4), 0]
    mu_c4 = {(1 << 0) | (1 << 2): Fraction(1, 2), (1 << 1) | (1 << 3): Fraction(1, 2)}
    mu_c4s, (q1, q2, q3, lam) = randomized_e2_sink_lift(4, out_c4_sink, mu_c4)
    assert q1 == Fraction(1) and q2 == Fraction(0) and q3 == Fraction(0)
    verify_joint_strong_sim_dist(5, out_c4_sink, mu_c4s)

    # 1c. Exact Fraction certifications: P_7, C_11(1,2,4), F_21, C_3[C_3], P_7 -> C_3
    out_p7 = [sum(1 << ((u + d) % 7) for d in (1, 2, 4)) for u in range(7)]
    mu_p7 = {1 << u: Fraction(1, 7) for u in range(7)}
    verify_joint_strong_sim_dist(7, out_p7, mu_p7)

    out_c11 = [sum(1 << ((u + d) % 11) for d in (1, 2, 4)) for u in range(11)]
    mu_c11 = {sum(1 << ((v + s) % 11) for v in (0, 3, 6)): Fraction(1, 11) for s in range(11)}
    verify_joint_strong_sim_dist(11, out_c11, mu_c11)

    def f21_idx(x, i):
        return 3 * (x % 7) + (i % 3)

    out_f21 = [0] * 21
    for x in range(7):
        for i in range(3):
            u = f21_idx(x, i)
            out_f21[u] |= 1 << f21_idx(x + (1 << i), i)
            out_f21[u] |= 1 << f21_idx(x, i + 1)
    assert all(out_f21[u].bit_count() == 2 for u in range(21))
    adj_f21 = [0] * 21
    for u in range(21):
        for v in range(21):
            if (out_f21[u] >> v) & 1:
                adj_f21[u] |= 1 << v
                adj_f21[v] |= 1 << u
    q_f21 = None
    rng_f = random.Random(21)
    order = list(range(21))
    for _ in range(2000):
        rng_f.shuffle(order)
        q = 0
        blocked = 0
        for u in order:
            if not ((blocked >> u) & 1):
                q |= 1 << u
                blocked |= adj_f21[u] | (1 << u)
        if is_b_relaxed_qk(21, out_f21, 0, q):
            co, _ = closed_out_mask(out_f21, q)
            if 2 * q.bit_count() <= 21 and 2 * co.bit_count() >= 21:
                q_f21 = q
                break
    assert q_f21 is not None
    mu_f21 = {}
    for a in range(7):
        for b in range(3):
            qt = 0
            for x in range(7):
                for i in range(3):
                    if (q_f21 >> f21_idx(x, i)) & 1:
                        qt |= 1 << f21_idx(((1 << b) * x + a) % 7, (i + b) % 3)
            mu_f21[qt] = mu_f21.get(qt, Fraction(0)) + Fraction(1, 21)
    verify_joint_strong_sim_dist(21, out_f21, mu_f21)

    out_c3c3 = [0] * 9
    for i in range(3):
        for j in range(3):
            u = 3 * i + j
            out_c3c3[u] |= 1 << (3 * i + (j + 1) % 3)
            for k in range(3):
                out_c3c3[u] |= 1 << (3 * ((i + 1) % 3) + k)
    mu_c3c3 = {1 << u: Fraction(1, 9) for u in range(9)}
    verify_joint_strong_sim_dist(9, out_c3c3, mu_c3c3)

    out_p7c3 = [out_p7[u] | (1 << 7) | (1 << 8) | (1 << 9) for u in range(7)] + [1 << 8, 1 << 9, 1 << 7]
    verify_joint_strong_sim_dist(10, out_p7c3, mu_p7)

    out_p7c3_part = [out_p7[u] for u in range(7)] + [1 << 8, 1 << 9, 1 << 7]
    for u in (0, 1):
        out_p7c3_part[u] |= (1 << 7) | (1 << 8) | (1 << 9)
    mu_c3 = {1 << 7: Fraction(1, 3), 1 << 8: Fraction(1, 3), 1 << 9: Fraction(1, 3)}
    mu_p7c3_part = {}
    for q1, p1 in mu_p7.items():
        if q1 & ((1 << 0) | (1 << 1)):
            mu_p7c3_part[q1] = mu_p7c3_part.get(q1, Fraction(0)) + p1
        else:
            for q2, p2 in mu_c3.items():
                mu_p7c3_part[q1 | q2] = mu_p7c3_part.get(q1 | q2, Fraction(0)) + p1 * p2
    verify_joint_strong_sim_dist(10, out_p7c3_part, mu_p7c3_part)

    # 1d. Semicomplete Branch 2 zero-weight tie-breaking test (5v tournament, no univ king)
    out_t5 = [
        1 << 4,
        (1 << 2) | (1 << 0),
        (1 << 3) | (1 << 0),
        (1 << 1) | (1 << 0),
        (1 << 1) | (1 << 2) | (1 << 3),
    ]
    qks_t5, cos_t5 = get_b_relaxed_qks(5, out_t5, 0)
    t_t5, mu_t5 = exact_joint_strong_sim_lp(5, qks_t5, cos_t5)
    assert t_t5 >= 0
    verify_joint_strong_sim_dist(5, out_t5, mu_t5)
    print("  [PASS] Suite 1: All Lane 176 theorems, 5v CE, E2-lift edge cases, and Fraction certificates verified!")


def construct_b_relaxed_dist(n, out_mask, B_mask):
    if n == 0:
        return {0: Fraction(1)}
    S = sources_mask(n, out_mask)
    assert (S & ~B_mask) == 0, "Invariant S(H) <= B violated!"
    if S == 0:
        qks, cos = get_b_relaxed_qks(n, out_mask, 0)
        t_val, dist = exact_joint_strong_sim_lp(n, qks, cos)
        assert t_val >= 0
        return dist

    s = (S & -S).bit_length() - 1
    out_s = out_mask[s]

    def recurse_on(rem_list, B_orig):
        k = len(rem_list)
        if k == 0:
            return {0: Fraction(1)}
        sub_out = [0] * k
        sub_B = 0
        for i, v in enumerate(rem_list):
            if (B_orig >> v) & 1:
                sub_B |= 1 << i
            for j, w in enumerate(rem_list):
                if (out_mask[v] >> w) & 1:
                    sub_out[i] |= 1 << j
        sub_dist = construct_b_relaxed_dist(k, sub_out, sub_B)
        lifted = {}
        for q_sub, prob in sub_dist.items():
            q_orig = 0
            for i, v in enumerate(rem_list):
                if (q_sub >> i) & 1:
                    q_orig |= 1 << v
            lifted[q_orig] = lifted.get(q_orig, Fraction(0)) + prob
        return lifted

    del1 = (1 << s) | out_s
    rem1 = [v for v in range(n) if not ((del1 >> v) & 1)]
    n2_s = 0
    tmp = out_s
    while tmp:
        lsb = tmp & -tmp
        n2_s |= out_mask[lsb.bit_length() - 1]
        tmp ^= lsb
    dist1 = recurse_on(rem1, B_mask | n2_s)

    rem_H2 = [v for v in range(n) if v != s]
    has_in_H2 = 0
    for u in rem_H2:
        has_in_H2 |= out_mask[u]
    S_H2 = 0
    for v in rem_H2:
        if not ((has_in_H2 >> v) & 1):
            S_H2 |= 1 << v
    W = S_H2 & ~B_mask
    out_W = 0
    tmp = W
    while tmp:
        lsb = tmp & -tmp
        out_W |= out_mask[lsb.bit_length() - 1]
        tmp ^= lsb
    del2 = (1 << s) | W | out_W
    rem2 = [v for v in range(n) if not ((del2 >> v) & 1)]
    n2_W = 0
    tmp = out_W
    while tmp:
        lsb = tmp & -tmp
        n2_W |= out_mask[lsb.bit_length() - 1]
        tmp ^= lsb
    dist2 = recurse_on(rem2, B_mask | n2_W)

    res = {}
    for q, prob in dist1.items():
        qf = q | (1 << s)
        res[qf] = res.get(qf, Fraction(0)) + prob * Fraction(1, 2)
    for q, prob in dist2.items():
        qf = q | W
        res[qf] = res.get(qf, Fraction(0)) + prob * Fraction(1, 2)
    return res


def compose_general_sink_scc(n1, out_D, dist1):
    n = len(out_D)
    n2 = n - n1
    mask_C = ((1 << n2) - 1) << n1
    for c in range(n1, n):
        assert (out_D[c] & ~mask_C) == 0, "C must be sink-closed"
    out_C = [(out_D[n1 + i] >> n1) for i in range(n2)]
    assert sources_mask(n2, out_C) == 0, "D[C] must be source-free"

    global_dist = {}
    for q1, p1 in dist1.items():
        n1_q1 = 0
        tmp = q1
        while tmp:
            lsb = tmp & -tmp
            n1_q1 |= out_D[lsb.bit_length() - 1]
            tmp ^= lsb
        A_mask = (n1_q1 >> n1)
        R = [i for i in range(n2) if not ((A_mask >> i) & 1)]
        if not R:
            global_dist[q1] = global_dist.get(q1, Fraction(0)) + p1
            continue
        n2_q1 = 0
        tmp = n1_q1
        while tmp:
            lsb = tmp & -tmp
            n2_q1 |= out_D[lsb.bit_length() - 1]
            tmp ^= lsb
        B_C = (n2_q1 >> n1)
        k = len(R)
        out_H = [0] * k
        B_H = 0
        for ii, u in enumerate(R):
            if (B_C >> u) & 1:
                B_H |= 1 << ii
            for jj, v in enumerate(R):
                if (out_C[u] >> v) & 1:
                    out_H[ii] |= 1 << jj
        dist_H = construct_b_relaxed_dist(k, out_H, B_H)
        for q_sub, p2 in dist_H.items():
            q2 = 0
            for ii, u in enumerate(R):
                if (q_sub >> ii) & 1:
                    q2 |= 1 << (n1 + u)
            q_full = q1 | q2
            global_dist[q_full] = global_dist.get(q_full, Fraction(0)) + p1 * p2
    return global_dist


def verify_source_peeling_and_scc():
    print("[Suite 2] Verifying Constructive Source-Peeling & General Non-Module Sink-SCC Composition...")

    dag_count = 0
    for n in range(1, 5):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(pairs)):
            out = [0] * n
            for idx, (u, v) in enumerate(pairs):
                if (mask >> idx) & 1:
                    out[u] |= 1 << v
            B = sources_mask(n, out)
            dist = construct_b_relaxed_dist(n, out, B)
            verify_joint_strong_sim_dist(n, out, dist, B)
            dag_count += 1

    rng = random.Random(177)
    for _ in range(150):
        n = rng.randint(3, 6)
        out = [0] * n
        p_arc = rng.choice([0.15, 0.3, 0.5])
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p_arc:
                    out[u] |= 1 << v
        B = sources_mask(n, out)
        dist = construct_b_relaxed_dist(n, out, B)
        verify_joint_strong_sim_dist(n, out, dist, B)

    scc_count = 0
    for _ in range(80):
        n1 = rng.randint(3, 5)
        n2 = rng.randint(3, 5)
        n = n1 + n2
        out_D = [0] * n
        for i in range(n1):
            out_D[i] |= 1 << ((i + 1) % n1)
        for u in range(n1):
            for v in range(n1):
                if u != v and rng.random() < 0.3:
                    out_D[u] |= 1 << v
        for i in range(n2):
            out_D[n1 + i] |= 1 << (n1 + (i + 1) % n2)
        for u in range(n2):
            for v in range(n2):
                if u != v and rng.random() < 0.3:
                    out_D[n1 + u] |= 1 << (n1 + v)
        for u in range(n1):
            for v in range(n2):
                if rng.random() < 0.35:
                    out_D[u] |= 1 << (n1 + v)
        out_1 = [out_D[u] & ((1 << n1) - 1) for u in range(n1)]
        qks1, cos1 = get_b_relaxed_qks(n1, out_1, 0)
        t1, dist1 = exact_joint_strong_sim_lp(n1, qks1, cos1)
        assert t1 >= 0
        global_dist = compose_general_sink_scc(n1, out_D, dist1)
        verify_joint_strong_sim_dist(n, out_D, global_dist)
        scc_count += 1

    print(f"  [PASS] Suite 2: {dag_count} exhaustive DAGs, 150 random (H,B), and {scc_count} non-module 2-SCC lifts 100% EXACT PASS!")


def verify_all_sc_le_5():
    print("[Suite 3] Certifying ALL strongly connected digraphs on n = 2, 3, 4, 5...")
    expected_iso = {2: 1, 3: 5, 4: 83, 5: 5048}

    cpp_src = r'''
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char** argv) {
    int n = stoi(argv[1]);
    int m = n * (n - 1);
    vector<int> p(n); iota(p.begin(), p.end(), 0);
    vector<vector<int>> perms;
    do { perms.push_back(p); } while (next_permutation(p.begin(), p.end()));
    unordered_set<uint32_t> seen;
    uint32_t full = (1u << n) - 1u;
    for (uint32_t code = 0; code < (1u << m); ++code) {
        uint8_t out[6] = {0,0,0,0,0,0};
        int bit = 0;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v) { if ((code >> bit) & 1u) out[u] |= (1u << v); bit++; }
        bool sc = true;
        for (int s = 0; s < n && sc; ++s) {
            uint8_t vis = 1u << s, q = 1u << s;
            while (q) { int u = __builtin_ctz(q); q &= q - 1; uint8_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
            if (vis != full) sc = false;
        }
        if (!sc) continue;
        uint32_t best = UINT32_MAX;
        for (auto& pm : perms) {
            uint32_t c = 0; int b = 0;
            for (int u = 0; u < n; ++u) {
                uint8_t row = out[pm[u]];
                for (int v = 0; v < n; ++v)
                    if (u != v) { if ((row >> pm[v]) & 1u) c |= (1u << b); b++; }
            }
            if (c < best) best = c;
        }
        if (seen.insert(best).second) cout << best << "\n";
    }
}
'''
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "enum_sc.cpp")
        bin_path = os.path.join(td, "enum_sc")
        with open(cpp_path, "w") as f:
            f.write(cpp_src)
        subprocess.run(["g++", "-O3", "-std=c++17", cpp_path, "-o", bin_path], check=True)

        for n in (2, 3, 4, 5):
            codes = [int(x) for x in subprocess.check_output([bin_path, str(n)], text=True).split()]
            assert len(codes) == expected_iso[n], f"n={n}: got {len(codes)}, expected {expected_iso[n]}"
            full = (1 << n) - 1
            strong_p_cnt = 0
            for code in codes:
                out = [0] * n
                bit = 0
                for u in range(n):
                    for v in range(n):
                        if u != v:
                            if (code >> bit) & 1:
                                out[u] |= 1 << v
                            bit += 1
                qks, cos = get_b_relaxed_qks(n, out, 0)
                found = False
                for i in range(len(qks)):
                    for j in range(i + 1, len(qks)):
                        if (qks[i] & qks[j]) == 0 and (cos[i] | cos[j]) == full:
                            verify_joint_strong_sim_dist(n, out, {qks[i]: Fraction(1, 2), qks[j]: Fraction(1, 2)})
                            found = True
                            strong_p_cnt += 1
                            break
                    if found:
                        break
                assert found, f"n={n}, code={code} lacked 2-point Strong P witness!"
            print(f"    n={n}: {strong_p_cnt}/{len(codes)} strongly connected iso classes certified (Strong P => JointStrongSim)!")
    print("  [PASS] Suite 3: All 5,137 strongly connected digraphs on n <= 5 certified in exact Fraction arithmetic!")


def verify_new_classes():
    print("[Suite 4] Verifying Bipartite, Universal-Vertex, and Oriented Circulant classes...")
    rng = random.Random(2026)

    for _ in range(50):
        nx = rng.randint(2, 5)
        ny = rng.randint(2, 5)
        n = nx + ny
        out = [0] * n
        for y in range(nx, n):
            out[rng.randrange(nx)] |= 1 << y
        for x in range(nx):
            out[nx + rng.randrange(ny)] |= 1 << x
        for x in range(nx):
            for y in range(nx, n):
                if rng.random() < 0.35:
                    out[x] |= 1 << y
                if rng.random() < 0.35:
                    out[y] |= 1 << x
        X_mask = (1 << nx) - 1
        Y_mask = ((1 << ny) - 1) << nx
        verify_joint_strong_sim_dist(n, out, {X_mask: Fraction(1, 2), Y_mask: Fraction(1, 2)})

    for _ in range(50):
        n = rng.randint(3, 8)
        out = [0] * n
        out[0] = ((1 << n) - 1) ^ 1
        w = rng.randint(1, n - 1)
        out[w] |= 1 << 0
        for u in range(1, n):
            for v in range(n):
                if u != v and rng.random() < 0.3:
                    out[u] |= 1 << v
        verify_joint_strong_sim_dist(n, out, {1 << 0: Fraction(1, 2), 1 << w: Fraction(1, 2)})

    circ_cnt = 0
    for n in range(3, 12):
        half = list(range(1, (n + 1) // 2))
        for code in range(1, 3 ** len(half)):
            S = []
            tmp = code
            for d in half:
                c = tmp % 3
                tmp //= 3
                if c == 1:
                    S.append(d)
                elif c == 2:
                    S.append(n - d)
            out = [sum(1 << ((u + d) % n) for d in S) for u in range(n)]
            qks, cos = get_b_relaxed_qks(n, out, 0)
            q_good = None
            for q, co in zip(qks, cos):
                if 2 * q.bit_count() <= n and 2 * co.bit_count() >= n:
                    q_good = q
                    break
            assert q_good is not None, f"Circulant n={n}, S={S} failed Single-QK Joint Condition!"
            mu = {}
            for shift in range(n):
                qs = 0
                for v in range(n):
                    if (q_good >> v) & 1:
                        qs |= 1 << ((v + shift) % n)
                mu[qs] = mu.get(qs, Fraction(0)) + Fraction(1, n)
            verify_joint_strong_sim_dist(n, out, mu)
            circ_cnt += 1

    print(f"  [PASS] Suite 4: 50 bipartite, 50 universal-vertex, and all {circ_cnt} oriented circulants (n=3..11) certified!")


if __name__ == "__main__":
    audit_lane_176()
    verify_source_peeling_and_scc()
    verify_all_sc_le_5()
    verify_new_classes()
    print("\nALL 4 SUITES PASSED (EXACT INTEGER / FRACTION ARITHMETIC).")
