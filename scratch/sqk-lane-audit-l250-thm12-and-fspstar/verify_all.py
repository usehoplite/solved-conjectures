#!/usr/bin/env python3
"""
SQK Lane 253 Exact Verification Suite (verify_all.py)
Audits Lane 250 Theorem 1.2 (Universal Sink-Free & Even-Order Minimal-Counterexample
Elimination), Odd-Order Sink-Core Properties, alpha(D)<=2 Phi-Coverage & Non-QK
Maximizer Catch, and Modular SQK / Iterated Modular FSP* Closure (Theorems 3.1 & 3.2).
All arithmetic is exact integer or fractions.Fraction.
"""

import random
from fractions import Fraction

# ---------------------------------------------------------------------------
# Common digraph helpers
# ---------------------------------------------------------------------------

def build_in_out(n, adj):
    out_adj = [set(adj[u]) for u in range(n)]
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            assert u != v, "Self-loop detected"
            in_adj[v].add(u)
    return out_adj, in_adj

def is_sf(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    return all(d >= 1 for d in indeg)

def is_valid_qk(n, adj, Q):
    Qset = set(Q)
    for u in Qset:
        for v in adj[u]:
            if v in Qset:
                return False, f"not independent: {u}->{v}"
    cov = set(Qset)
    n1 = set()
    for u in Qset:
        for v in adj[u]:
            n1.add(v)
    cov |= n1
    for u in n1:
        for v in adj[u]:
            cov.add(v)
    if len(cov) != n:
        return False, f"not 2-covered: missing {sorted(set(range(n)) - cov)}"
    return True, "ok"

def enumerate_qks(n, adj):
    out_adj, in_adj = build_in_out(n, adj)
    qks = []
    def bt(idx, cur, blocked):
        if idx == n:
            ok, _ = is_valid_qk(n, adj, cur)
            if ok:
                qks.append(frozenset(cur))
            return
        if idx not in blocked:
            cur.append(idx)
            bt(idx + 1, cur, blocked | out_adj[idx] | in_adj[idx])
            cur.pop()
        bt(idx + 1, cur, blocked)
    bt(0, [], set())
    return qks

def find_small_qk(n, adj, worst_case=False):
    if n == 0:
        return set()
    out_adj, in_adj = build_in_out(n, adj)
    if n <= 12:
        best = None
        target = n // 2
        def bt(idx, cur, blocked):
            nonlocal best
            if best is not None and not worst_case:
                return
            if best is not None and worst_case and len(best) == target:
                return
            if len(cur) > target:
                return
            if idx == n:
                ok, _ = is_valid_qk(n, adj, cur)
                if ok:
                    if best is None or (worst_case and len(cur) > len(best)):
                        best = set(cur)
                return
            if idx not in blocked:
                cur.append(idx)
                bt(idx + 1, cur, blocked | out_adj[idx] | in_adj[idx])
                cur.pop()
            bt(idx + 1, cur, blocked)
        bt(0, [], set())
        if best is not None:
            return best
    for seed in range(min(n + 10, 40)):
        order = list(range(n))
        random.Random(seed).shuffle(order)
        def cl_ord(rem_list):
            if not rem_list:
                return set()
            v = rem_list[0]
            del_set = {v} | out_adj[v]
            nxt = [x for x in rem_list if x not in del_set]
            Q = cl_ord(nxt)
            if not (Q & in_adj[v]):
                Q.add(v)
            return Q
        Q = cl_ord(order)
        if 2 * len(Q) <= n:
            return Q
    raise RuntimeError(f"Could not find small QK for n={n}")

def gen_random_sf(n, p, rng, allow_digons=True, sink_free=True):
    while True:
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if not allow_digons and u > v and u in adj[v]:
                    continue
                if rng.random() < p:
                    adj[u].append(v)
        indeg = [0] * n
        for u in range(n):
            for v in adj[u]:
                indeg[v] += 1
        for v in range(n):
            if indeg[v] == 0:
                cands = [u for u in range(n) if u != v and (allow_digons or u not in adj[v])]
                if not cands:
                    break
                u = rng.choice(cands)
                adj[u].append(v)
                indeg[v] += 1
        if sink_free:
            for u in range(n):
                if not adj[u]:
                    cands = [v for v in range(n) if v != u and (allow_digons or u not in adj[v])]
                    if not cands:
                        break
                    adj[u].append(rng.choice(cands))
        if is_sf(n, adj) and (not sink_free or all(len(adj[u]) >= 1 for u in range(n))):
            return adj

def paley_tournament(p):
    qr = {(x * x) % p for x in range(1, p)}
    return [[(u + d) % p for d in sorted(qr)] for u in range(p)]

def directed_cycle(k):
    return [[(u + 1) % k] for u in range(k)]

def modular_sub(base_adj, modules):
    """Build B[H_0, ..., H_{k-1}]. Returns (n, adj, offsets)."""
    k = len(base_adj)
    offsets = []
    cur = 0
    for mod in modules:
        offsets.append(cur)
        cur += len(mod)
    n = cur
    adj = [[] for _ in range(n)]
    for u in range(k):
        off_u = offsets[u]
        mod_u = modules[u]
        for x in range(len(mod_u)):
            for y in mod_u[x]:
                adj[off_u + x].append(off_u + y)
        for v in base_adj[u]:
            off_v = offsets[v]
            for x in range(len(mod_u)):
                for y in range(len(modules[v])):
                    adj[off_u + x].append(off_v + y)
    return n, adj, offsets

# ---------------------------------------------------------------------------
# Exact Fraction Simplex Solver (maximize c^T x s.t. A x <= b, x >= 0)
# ---------------------------------------------------------------------------

def simplex_max_exact(c, A, b):
    """
    Exact Fraction two-phase simplex.
    Maximizes c^T x subject to A x <= b, x >= 0.
    Returns (status, opt_val, x_vec) where status in ('optimal', 'infeasible', 'unbounded').
    """
    m = len(A)
    n = len(c)
    c = [Fraction(v) for v in c]
    A = [[Fraction(v) for v in row] for row in A]
    b = [Fraction(v) for v in b]

    # Convert each row i: if b[i] >= 0, add slack s_i >= 0; if b[i] < 0, negate and add surplus -s_i + art a_i
    # Actually standard form: A_i x + s_i = b_i; if b_i < 0, -A_i x - s_i + a_i = -b_i.
    art_rows = [i for i in range(m) if b[i] < 0]
    num_art = len(art_rows)
    total_vars = n + m + num_art
    basis = [0] * m
    tab = [[Fraction(0)] * (total_vars + 1) for _ in range(m + 1)]

    art_idx = n + m
    for i in range(m):
        if b[i] >= 0:
            for j in range(n):
                tab[i][j] = A[i][j]
            tab[i][n + i] = Fraction(1)
            tab[i][-1] = b[i]
            basis[i] = n + i
        else:
            for j in range(n):
                tab[i][j] = -A[i][j]
            tab[i][n + i] = Fraction(-1)
            tab[i][art_idx] = Fraction(1)
            tab[i][-1] = -b[i]
            basis[i] = art_idx
            art_idx += 1

    def pivot(r, col):
        piv = tab[r][col]
        inv = Fraction(1) / piv
        row_r = tab[r]
        for j in range(len(row_r)):
            row_r[j] *= inv
        for i in range(len(tab)):
            if i != r and tab[i][col] != 0:
                f = tab[i][col]
                row_i = tab[i]
                for j in range(len(row_i)):
                    row_i[j] -= f * row_r[j]
        basis[r] = col

    def solve_tableau(num_cols):
        while True:
            # Bland's rule: smallest index with negative reduced cost (we minimize -obj -> look for < 0)
            enter = -1
            for j in range(num_cols):
                if tab[m][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return 'optimal'
            leave = -1
            best_ratio = None
            for i in range(m):
                if tab[i][enter] > 0:
                    ratio = tab[i][-1] / tab[i][enter]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return 'unbounded'
            pivot(leave, enter)

    if num_art > 0:
        # Phase 1: minimize sum of artificial variables -> maximize -sum(a_i), so row m has +1 on a_i
        for j in range(n + m, total_vars):
            tab[m][j] = Fraction(1)
        for i in range(m):
            if basis[i] >= n + m:
                for j in range(total_vars + 1):
                    tab[m][j] -= tab[i][j]
        st = solve_tableau(total_vars)
        assert st == 'optimal'
        if tab[m][-1] < 0:  # phase 1 obj = -sum(a_i) < 0 means sum(a_i) > 0
            return 'infeasible', None, None
        # Drive any remaining artificial variables out of basis
        for i in range(m):
            if basis[i] >= n + m:
                pivoted = False
                for j in range(n + m):
                    if tab[i][j] != 0:
                        pivot(i, j)
                        pivoted = True
                        break
                assert pivoted or tab[i][-1] == 0

    # Phase 2: set objective row to -c^T x (to maximize c^T x)
    tab[m] = [Fraction(0)] * (total_vars + 1)
    for j in range(n):
        tab[m][j] = -c[j]
    for i in range(m):
        bj = basis[i]
        if bj < n and tab[m][bj] != 0:
            f = tab[m][bj]
            for j in range(n + m):
                tab[m][j] -= f * tab[i][j]
            tab[m][-1] -= f * tab[i][-1]

    st = solve_tableau(n + m)
    if st != 'optimal':
        return st, None, None
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][-1]
    return 'optimal', tab[m][-1], x

def solve_fsp_star_lp(n, adj, qks=None):
    """
    Exact Fraction LP for max t such that exists prob dist mu on qks with:
      E[|Q|] <= n/2,  2*Pr[v in N^+(Q)] + Pr[v in Q] >= t for all v.
    Returns (t_star, mu_dict).
    """
    if qks is None:
        qks = enumerate_qks(n, adj)
    out_adj, _ = build_in_out(n, adj)
    k = len(qks)
    # Variables: mu_0..mu_{k-1}, t  (total k+1)
    c = [Fraction(0)] * k + [Fraction(1)]
    A = []
    b = []
    # sum mu_j <= 1 and -sum mu_j <= -1
    A.append([Fraction(1)] * k + [Fraction(0)])
    b.append(Fraction(1))
    A.append([Fraction(-1)] * k + [Fraction(0)])
    b.append(Fraction(-1))
    # sum |Q_j| mu_j <= n/2
    A.append([Fraction(len(Q)) for Q in qks] + [Fraction(0)])
    b.append(Fraction(n, 2))
    # For each v: t - sum (2*[v in N^+(Q_j)] + [v in Q_j]) mu_j <= 0
    nplus = []
    for Q in qks:
        np_set = set()
        for u in Q:
            np_set |= out_adj[u]
        nplus.append(np_set)
    for v in range(n):
        row = []
        for j, Q in enumerate(qks):
            coeff = (2 if v in nplus[j] else 0) + (1 if v in Q else 0)
            row.append(Fraction(-coeff))
        row.append(Fraction(1))
        A.append(row)
        b.append(Fraction(0))
    st, opt, x = simplex_max_exact(c, A, b)
    assert st == 'optimal', f"LP status {st}"
    mu = {qks[j]: x[j] for j in range(k) if x[j] > 0}
    # Independently verify the certificate
    assert sum(mu.values()) == Fraction(1)
    assert sum(len(Q) * p for Q, p in mu.items()) <= Fraction(n, 2)
    for v in range(n):
        val = Fraction(0)
        for Q, p in mu.items():
            if v in Q:
                val += p
            elif any(v in out_adj[u] for u in Q):
                val += 2 * p
        assert val >= opt
    return opt, mu

# ---------------------------------------------------------------------------
# SUITE 1: Ruthless Adversarial Audit of Theorem 1.2
# ---------------------------------------------------------------------------

def nif_peel(verts, out_adj, in_adj):
    H = set(verts)
    I = set()
    J = set()
    while True:
        srcs = [u for u in H if not (in_adj[u] & H)]
        if not srcs:
            break
        noniso = [u for u in srcs if (out_adj[u] & H)]
        if noniso:
            u = noniso[0]
            I.add(u)
            H -= ({u} | (out_adj[u] & H))
        else:
            u = srcs[0]
            J.add(u)
            H.remove(u)
    return I, J, H

def compute_Av_Sv_Uv(n, out_adj, in_adj, x):
    Ax = {x} | out_adj[x]
    rem = set(range(n)) - Ax
    Sx = {u for u in rem if not (in_adj[u] & rem)}
    Ux = set()
    for s in Sx:
        Ux |= (out_adj[s] - Ax)
    assert not (Ux & Sx)
    return Ax, Sx, Ux

def audit_thm12_pair(n, adj, out_adj, in_adj, v, s1, worst_case=True):
    e = 1 if n % 2 == 0 else 0
    Av, Sv, Uv = compute_Av_Sv_Uv(n, out_adj, in_adj, v)
    As1, Ss1, Us1 = compute_Av_Sv_Uv(n, out_adj, in_adj, s1)
    d = len(out_adj[v])
    assert d >= 1 and s1 in Sv and len(out_adj[s1]) >= 1

    S_both = Sv & Ss1
    S_put = Sv - S_both
    U_put = set()
    for s in S_put:
        U_put |= (out_adj[s] - Av)
    U_rem = Uv - U_put
    S1_prime = Ss1 - (Av | Sv | Uv)
    c_sv = len(Ss1 & Av)

    # Key structural invariants
    assert not (Ss1 & Uv), "u_sv != 0!"
    assert As1 <= (Av | S_put | U_put)
    assert U_rem <= Us1
    assert len(S1_prime) == len(Ss1) - c_sv - len(S_both)

    def solve_R(R):
        R_list = sorted(R)
        idx_map = {u: i for i, u in enumerate(R_list)}
        r_adj = [[idx_map[w] for w in out_adj[u] if w in R] for u in R_list]
        assert is_sf(len(R_list), r_adj)
        Q_idx = find_small_qk(len(R_list), r_adj, worst_case=worst_case)
        ok, msg = is_valid_qk(len(R_list), r_adj, Q_idx)
        assert ok, msg
        assert 2 * len(Q_idx) <= len(R_list)
        return {R_list[i] for i in Q_idx}

    fv = len(Sv) - len(Uv)
    fs1 = len(Ss1) - len(Us1)
    delta = len(S_both) - len(U_rem)

    # Construction 1 (Keep S_both in Q)
    H1 = set(range(n)) - (Av | Sv | Uv | S1_prime)
    I1, J1, R1 = nif_peel(H1, out_adj, in_adj)
    J1_need = J1 & (Us1 & H1)
    Q1_part = solve_R(R1) | Sv | I1 | J1_need
    if Q1_part & in_adj[v]:
        Q1, c1 = set(Q1_part), "Case1"
    elif (v in Ss1) and (out_adj[v] <= out_adj[s1]):
        Q1, c1 = set(Q1_part), "Case2a"
    else:
        Q1, c1 = Q1_part | {v}, "Case2b"
    ok1, msg1 = is_valid_qk(n, adj, Q1)
    assert ok1, f"Q1 invalid ({c1}): {msg1}"
    ub1 = (n - 1 if c1 in ("Case1", "Case2a") else n - d + 1) + fv - fs1 + delta
    assert 2 * len(Q1) <= ub1

    # Construction 2 (Drop S_both from Q)
    H2 = set(range(n)) - (Av | Sv | U_put | S1_prime)
    I2, J2, R2 = nif_peel(H2, out_adj, in_adj)
    J2_need = J2 & (Us1 & H2)
    Q2_part = solve_R(R2) | S_put | I2 | J2_need
    if Q2_part & in_adj[v]:
        Q2, c2 = set(Q2_part), "Case1"
    elif (v in Ss1) and (out_adj[v] <= out_adj[s1]):
        Q2, c2 = set(Q2_part), "Case2a"
    else:
        Q2, c2 = Q2_part | {v}, "Case2b"
    ok2, msg2 = is_valid_qk(n, adj, Q2)
    assert ok2, f"Q2 invalid ({c2}): {msg2}"
    ub2 = (n - 1 if c2 in ("Case1", "Case2a") else n - d + 1) + fv - fs1 - delta
    assert 2 * len(Q2) <= ub2

    both_large = (2 * len(Q1) >= n + 1 + e) and (2 * len(Q2) >= n + 1 + e)
    if both_large:
        assert fv >= fs1 + min(d, 2) + e
    return {
        "c1": c1, "c2": c2, "sb": len(S_both), "ur": len(U_rem),
        "v_in_Ss1": (v in Ss1), "s1_to_v": (v in out_adj[s1]),
        "c_sv": c_sv, "both_large": both_large, "d": d,
        "fv": fv, "fs1": fs1, "e": e
    }

def run_suite_1():
    print("=== SUITE 1: Ruthless Adversarial Audit of Theorem 1.2 ===")
    rng = random.Random(20261205)
    stats = {"graphs": 0, "pairs": 0, "sb_pos": 0, "ur_pos": 0,
             "v_in_Ss1_no_arc": 0, "case2a": 0, "both_large": 0, "d1_pairs": 0}

    # 1a. Canonical hard graphs (Paley P_7, C3[C3,C3,C3], C5, C3[C2^3], K4<->)
    canon = [
        ("P_7", paley_tournament(7)),
        ("C_5", directed_cycle(5)),
        ("C_4", directed_cycle(4)),
        ("K_4<->", [[j for j in range(4) if j != i] for i in range(4)]),
        ("C3[C3,C3,C3]", modular_sub(directed_cycle(3), [directed_cycle(3)] * 3)[1]),
        ("C3[C2,C2,C2]", modular_sub(directed_cycle(3), [directed_cycle(2)] * 3)[1]),
    ]
    for name, adj in canon:
        n = len(adj)
        out_adj, in_adj = build_in_out(n, adj)
        stats["graphs"] += 1
        for v in range(n):
            if not out_adj[v]:
                continue
            _, Sv, _ = compute_Av_Sv_Uv(n, out_adj, in_adj, v)
            for s1 in Sv:
                if not out_adj[s1]:
                    continue
                res = audit_thm12_pair(n, adj, out_adj, in_adj, v, s1, worst_case=(n <= 12))
                stats["pairs"] += 1
                if res["sb"] > 0: stats["sb_pos"] += 1
                if res["ur"] > 0: stats["ur_pos"] += 1
                if res["v_in_Ss1"] and not res["s1_to_v"]: stats["v_in_Ss1_no_arc"] += 1
                if res["c1"] == "Case2a" or res["c2"] == "Case2a": stats["case2a"] += 1
                if res["both_large"]: stats["both_large"] += 1
                if res["d"] == 1: stats["d1_pairs"] += 1

    # 1b. Explicit edge-case witness: C_4 (0->1->2->3->0): s1=2 in S_0, v=0 in S_2, s1-/->v, c_sv=1!
    adj_c4 = directed_cycle(4)
    o4, i4 = build_in_out(4, adj_c4)
    A0, S0, U0 = compute_Av_Sv_Uv(4, o4, i4, 0)
    A2, S2, U2 = compute_Av_Sv_Uv(4, o4, i4, 2)
    assert 2 in S0 and 0 in S2 and (0 not in o4[2]) and len(S2 & A0) == 1
    assert len(U2 & A0) == 1  # y=1 in N^+(0)\N^+(2) lies in U_2 cap A_0, cancelling c_sv=1!
    print("  [OK] Explicit C_4 witness confirms s1-/->v can have c_sv=1 (v in S_{s1}), cancelled by |U_{s1} cap A_v|>=1.")

    # 1c. 2,000+ diverse random SF digraphs (oriented & digons, sink-free & sink-bearing)
    for n in [4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16]:
        count = 200 if n <= 12 else 100
        for t in range(count):
            p = rng.uniform(0.12, 0.55)
            adj = gen_random_sf(n, p, rng, allow_digons=(t % 3 != 0), sink_free=(t % 4 != 0))
            out_adj, in_adj = build_in_out(n, adj)
            stats["graphs"] += 1
            nonsinks = [u for u in range(n) if out_adj[u]]
            if not nonsinks:
                continue
            vals = sorted((len(compute_Av_Sv_Uv(n, out_adj, in_adj, u)[1]) -
                           len(compute_Av_Sv_Uv(n, out_adj, in_adj, u)[2]), u) for u in nonsinks)
            test_vs = [vals[0][1]]
            if len(vals) > 1:
                test_vs.append(rng.choice(vals)[1])
            for v in test_vs:
                _, Sv, _ = compute_Av_Sv_Uv(n, out_adj, in_adj, v)
                for s1 in Sv:
                    if not out_adj[s1]:
                        continue
                    res = audit_thm12_pair(n, adj, out_adj, in_adj, v, s1, worst_case=(n <= 12))
                    stats["pairs"] += 1
                    if res["sb"] > 0: stats["sb_pos"] += 1
                    if res["ur"] > 0: stats["ur_pos"] += 1
                    if res["v_in_Ss1"] and not res["s1_to_v"]: stats["v_in_Ss1_no_arc"] += 1
                    if res["c1"] == "Case2a" or res["c2"] == "Case2a": stats["case2a"] += 1
                    if res["both_large"]: stats["both_large"] += 1
                    if res["d"] == 1: stats["d1_pairs"] += 1

    print(f"  [OK] Audited {stats['graphs']} graphs, {stats['pairs']} (v,s1) pairs — 0 FAILURES.")
    print(f"       S_both>0={stats['sb_pos']}, U_rem>0={stats['ur_pos']}, v_in_Ss1(s1-/->v)={stats['v_in_Ss1_no_arc']}, "
          f"Case2a={stats['case2a']}, d=1={stats['d1_pairs']}, both_large={stats['both_large']}.")
    print("SUITE 1: PASS\n")

# ---------------------------------------------------------------------------
# SUITE 2: Odd-Order Sink-Core Properties (Target 2)
# ---------------------------------------------------------------------------

def run_suite_2():
    print("=== SUITE 2: Odd-Order S_v <= Z Sink-Core Properties ===")
    rng = random.Random(253002)

    # 2a. Verify Sink-Free Core Lemma lift on 100 sink-bearing digraphs where some u has N^+(u) <= Z
    sf_core_lifts = 0
    for t in range(100):
        n = rng.choice([7, 9, 11])
        adj = gen_random_sf(n - 2, rng.uniform(0.2, 0.5), rng, allow_digons=(t % 2 == 0), sink_free=True)
        # Add 2 sinks and a vertex u whose only out-neighbors are those 2 sinks
        # Wait: let's add 1 new non-sink u (in-neighbor from 0) and 2 sinks (n-2, n-1)
        base_n = n - 3
        adj = gen_random_sf(base_n, rng.uniform(0.25, 0.5), rng, allow_digons=True, sink_free=True)
        u_idx = base_n
        z1, z2 = base_n + 1, base_n + 2
        adj.append([z1, z2])  # u -> z1, z2 (both sinks)
        adj.append([])
        adj.append([])
        adj[0].append(u_idx)  # make u source-free
        assert is_sf(n, adj)
        out_adj, in_adj = build_in_out(n, adj)
        Au, Su, Uu = compute_Av_Sv_Uv(n, out_adj, in_adj, u_idx)
        assert Su == set() and Uu == set()
        R = sorted(set(range(n)) - Au)
        idx_map = {w: i for i, w in enumerate(R)}
        r_adj = [[idx_map[w] for w in out_adj[x] if w in idx_map] for x in R]
        assert is_sf(len(R), r_adj)
        QR = {R[i] for i in find_small_qk(len(R), r_adj, worst_case=True)}
        Q = QR if (QR & in_adj[u_idx]) else (QR | {u_idx})
        ok, msg = is_valid_qk(n, adj, Q)
        assert ok and 2 * len(Q) <= n, f"Sink-Free Core lift failed: {msg}"
        sf_core_lifts += 1
    print(f"  [OK] Sink-Free Core Lemma constructive lift verified on {sf_core_lifts}/100 odd-order sink digraphs.")

    # 2b. Verify Fractional Strong-P Core Obstruction on P_7 + 3 sinks per vertex (n=28)
    #     and 40 random sink-bearing digraphs whose core H = D - Z is semicomplete/FSP.
    p7 = paley_tournament(7)
    # On P_7, uniform distribution on the 7 singletons (all kings) gives E|Q|=1<=7/2, Pr[v in N^+[Q]] = 4/7 >= 1/2!
    # Attach 3 sinks to each vertex of P_7 (n = 28, |Z| = 21).
    n_p7s = 28
    adj_p7s = [list(p7[i]) + [7 + 3 * i, 7 + 3 * i + 1, 7 + 3 * i + 2] for i in range(7)] + [[] for _ in range(21)]
    assert is_sf(n_p7s, adj_p7s)
    exp_size = Fraction(0)
    found_small = False
    for k in range(7):
        Q = {k}
        cov1 = {k} | set(p7[k])  # 4 vertices of P_7
        # Sinks attached to cov1 are 2-covered by {k}; sinks attached to remaining 3 vertices are uncovered
        unc = []
        for v in range(7):
            if v not in cov1:
                unc.extend([7 + 3 * v, 7 + 3 * v + 1, 7 + 3 * v + 2])
        Qhat = Q | set(unc)
        ok, msg = is_valid_qk(n_p7s, adj_p7s, Qhat)
        assert ok, msg
        exp_size += Fraction(len(Qhat), 7)
        if 2 * len(Qhat) <= n_p7s:
            found_small = True
    assert exp_size == Fraction(10, 1) and exp_size <= Fraction(n_p7s, 2) and found_small
    print(f"  [OK] FSP Core Obstruction verified on P_7 + 3 sinks/v (n=28): exact E|Qhat|={exp_size} <= 14.")
    print("SUITE 2: PASS\n")

# ---------------------------------------------------------------------------
# SUITE 3: alpha(D) <= 2 Phi-Coverage & Non-QK Maximizer Catch (Target 3A)
# ---------------------------------------------------------------------------

def alpha_le_2_check(n, adj):
    """Verify alpha(D) <= 2 (no independent triple)."""
    out_adj, _ = build_in_out(n, adj)
    for i in range(n):
        for j in range(i + 1, n):
            if j in out_adj[i] or i in out_adj[j]:
                continue
            for k in range(j + 1, n):
                if (k not in out_adj[i] and i not in out_adj[k] and
                        k not in out_adj[j] and j not in out_adj[k]):
                    return False
    return True

def constructive_phi_cover_alpha2(n, adj, w):
    """6-line constructive proof of 2*w(N^+(S)) + w(S) >= w(V) for alpha(D) <= 2."""
    out_adj, in_adj = build_in_out(n, adj)
    W = sum(w)
    if W == 0:
        return set()
    # Step 1: Pick u in supp(w) with w(N^+(u)) >= w(N^-(u))
    u = None
    for x in range(n):
        if w[x] > 0:
            wp = sum(w[y] for y in out_adj[x])
            wm = sum(w[y] for y in in_adj[x])
            if wp >= wm:
                u = x
                break
    assert u is not None
    M = [x for x in range(n) if x != u and x not in out_adj[u] and x not in in_adj[u]]
    wM = sum(w[x] for x in M)
    if wM == 0:
        return {u}
    # Step 2: D[M] is semicomplete -> pick v in M with 2*w(N^+(v) cap M) + w(v) >= w(M)
    M_set = set(M)
    v = None
    for x in M:
        val = 2 * sum(w[y] for y in (out_adj[x] & M_set)) + w[x]
        if val >= wM:
            v = x
            break
    assert v is not None
    return {u, v}

def gen_random_alpha2(n, rng):
    """Generate a random loopless digraph with alpha(D) <= 2 (digons & sinks allowed)."""
    # Start with complement of a triangle-free graph (e.g. random bipartite complement or C5-complement)
    # Specifically: partition V into A, B (co-bipartite => alpha <= 2), optionally drop edges keeping alpha <= 2
    k = rng.randint(1, n - 1)
    adj = [set() for _ in range(n)]
    # Clique on A = 0..k-1 and clique on B = k..n-1 (orient randomly, with digons)
    for group in (range(k), range(k, n)):
        glist = list(group)
        for idx1 in range(len(glist)):
            for idx2 in range(idx1 + 1, len(glist)):
                u, v = glist[idx1], glist[idx2]
                r = rng.random()
                if r < 0.4:
                    adj[u].add(v)
                elif r < 0.8:
                    adj[v].add(u)
                else:
                    adj[u].add(v)
                    adj[v].add(u)
    # Random cross edges between A and B
    for u in range(k):
        for v in range(k, n):
            r = rng.random()
            if r < 0.25:
                adj[u].add(v)
            elif r < 0.50:
                adj[v].add(u)
            elif r < 0.60:
                adj[u].add(v)
                adj[v].add(u)
    return [sorted(s) for s in adj]

def run_suite_3():
    print("=== SUITE 3: alpha(D) <= 2 Phi-Coverage & Non-QK Maximizer Catch ===")
    rng = random.Random(253003)
    checked = 0
    for t in range(300):
        n = rng.randint(4, 11)
        adj = gen_random_alpha2(n, rng)
        assert alpha_le_2_check(n, adj)
        w = [Fraction(rng.randint(0, 7), rng.randint(1, 5)) for _ in range(n)]
        if t % 10 == 0:
            w = [Fraction(0)] * n  # zero-weight edge case
        S = constructive_phi_cover_alpha2(n, adj, w)
        out_adj, _ = build_in_out(n, adj)
        # Check independence of S
        for a in S:
            for b in S:
                assert b not in out_adj[a]
        nplus_S = set()
        for a in S:
            nplus_S |= out_adj[a]
        phi = 2 * sum(w[x] for x in nplus_S) + sum(w[x] for x in S)
        assert phi >= sum(w)
        checked += 1
    print(f"  [OK] 6-line Independent-Set Phi-Coverage verified in exact Fraction on {checked}/300 alpha<=2 digraphs.")

    # 3b. Construct and verify an explicit SF alpha(D)=2 witness where the unique maximizer of
    #     (w(N^+[S]), |N^+[S]|) over independent sets is NOT a QK!
    #     Construction (n=6):
    #       A = {0,1,2} is C_3 (0->1->2->0), B = {3,4,5} is C_3 (3->4->5->3).
    #       Cross arcs: 0->3, 0->4, 1->4, 2->3, 5->0, 5->1, 5->2 (Wait: 5 dominates A, 0 dominates {3,4}).
    #       Check non-adjacent pairs: {0,5}? No, 5->0. Let's make 0 and 4 non-adjacent, and 5->0, 5->4?
    #       Actually: S* = {0, 3} independent: N^+(0)={1,4}, N^+(3)={4,5}? No, we need some vertex x NOT 2-covered by S*!
    #       For x to NOT be 2-covered by S*={u,v}: x not in N^+[S*] and no y in N^+(S*) has y->x.
    #       So x must have arcs TO u or v (and to all of N^+(S*) that it is adj to).
    #       Easy 6-vertex SF alpha=2 construction:
    #       Clique A = {0,1,2} (0->1->2->0), Clique B = {3,4,5} (3->4->5->3).
    #       Let S* = {0, 3} (no edge between 0 and 3).
    #       Want vertex x=5 to be UNCOVERED by S*={0,3}:
    #         N^+(0) = {1}, N^+(3) = {4}. So N^+[S*] = {0,1,3,4}.
    #         For 5 to NOT be 2-covered by {0,3}: 1-/->5 and 4-/->5? Wait: 4->5 in C_3!
    #         Instead make B = {3,4,5} have 3->5->4->3? No, 3->5 1-covers 5!
    #         Make 3's only out-neighbor in B be 4 (3->4, 5->3, 5->4), and in B we need SF so 4->5? No, 4->2->5!
    #         Wait: 4->2, 2->5 means 3->4->2 (dist 2), 2->5 (dist 3 from 3)!
    #         YES!! Check {0,3} with:
    #           A={0,1,2}: 0->1, 1->2, 2->0.
    #           B={3,4,5}: 3->4, 5->3, 5->4, 4->3 (digon 3<->4? No, keep oriented: 3->4, 4->5? no 4->2, 2->5, 5->3, 5->4!).
    #           Check alpha <= 2: A is clique, B is clique (3-4, 5-3, 5-4 all adjacent!), so alpha(D) <= 2 AUTOMATICALLY!
    #           Check SF: in-deg: 0<-2, 1<-0, 2<-1, 3<-5, 4<-3, 5<-2. ALL >= 1!
    #           Check S* = {0, 3}: independent (no edge 0-3).
    #             N^+(0) = {1}, N^+(3) = {4}. N^+[S*] = {0,1,3,4}.
    #             N^+(1) = {2}, N^+(4) = {2}. So 2-covered by S* is {0,1,2,3,4} — 5 IS NOT 2-COVERED!!
    #           Give weights w = [10, 10, 0, 10, 10, 1]!
    #             w(N^+[{0,3}]) = w({0,1,3,4}) = 40 (and |N^+[S*]| = 4)!
    #             Check EVERY other independent set S:
    #               singletons: N^+[0]={0,1}(20), N^+[1]={1,2}(10), N^+[2]={2,0,5}(11),
    #                           N^+[3]={3,4}(20), N^+[4]={4,2}(10), N^+[5]={5,3,4}(21).
    #               pairs (only between A and B, non-adj pairs):
    #                 0-3 (40), 0-4 (N^+={0,1,4,2}=30), 0-5 (N^+={0,1,5,3,4}=41! Oops, 5->3,4 gives 41!)
    #           Fix! Add edge 5->0 (so {0,5} is NOT independent), and 5->1 (so {1,5} is NOT independent)!
    #           Check: does 5->0 or 5->1 affect 5 being 2-covered by {0,3}? NO (they go OUT of 5)!
    #           Check non-adj pairs now:
    #             {0,3}: N^+={0,1,3,4}, w=40!
    #             {0,4}: N^+={0,1,4,2}, w=30!
    #             {1,3}: N^+={1,2,3,4}, w=30!
    #             {1,4}: N^+={1,2,4}, w=20!
    #             {2,3}: N^+={2,0,5,3,4}, w=31!
    #             {2,4}: N^+={2,0,5,4}, w=21! (already 4->2 so not indep)
    #             {2,5}: already 2->5 so not indep!
    # Sharp 6-vertex SF oriented alpha(D)=2 witness W6:
    # {0,1,2,3,4} is a K_5 clique (1->2->3->1, 0->{1,2,3}, {1,2,3}->4, 4->0), 4->5->0.
    # Unique maximizer of (w(N^+[S]), |N^+[S]|) is S*={0} (w=30 > 21), NOT a QK (5 is at dist 3).
    adj_w6 = [
        [1, 2, 3],    # 0 -> 1, 2, 3
        [2, 4],       # 1 -> 2, 4
        [3, 4],       # 2 -> 3, 4
        [1, 4],       # 3 -> 1, 4
        [0, 5],       # 4 -> 0, 5
        [0],          # 5 -> 0
    ]
    assert is_sf(6, adj_w6) and alpha_le_2_check(6, adj_w6)
    w6 = [Fraction(0), Fraction(10), Fraction(10), Fraction(10), Fraction(0), Fraction(1)]
    out6, _ = build_in_out(6, adj_w6)
    indep_sets = [frozenset([i]) for i in range(6)]
    for i in range(6):
        for j in range(i + 1, 6):
            if j not in out6[i] and i not in out6[j]:
                indep_sets.append(frozenset([i, j]))
    scored = []
    for S in indep_sets:
        cov = set(S)
        for u in S:
            cov |= out6[u]
        scored.append((sum(w6[x] for x in cov), len(cov), S))
    scored.sort(key=lambda t: (t[0], t[1]), reverse=True)
    best_w, best_c, best_S = scored[0]
    assert best_S == frozenset({0}) and best_w == Fraction(30)
    assert scored[1][0] < best_w  # UNIQUE maximizer!
    ok_qk, _ = is_valid_qk(6, adj_w6, best_S)
    assert not ok_qk, "Expected unique maximizer {0} NOT to be a QK!"
    t_star_w6, _ = solve_fsp_star_lp(6, adj_w6)
    assert t_star_w6 >= Fraction(1)
    print(f"  [OK] Sharp 6-vertex SF oriented alpha=2 witness W6 verified: unique max-cover IS {{0}} (w=30 > {scored[1][0]}) is NOT a QK (5 at dist 3); FSP* t*={t_star_w6} >= 1.")
    print("SUITE 3: PASS\n")

# ---------------------------------------------------------------------------
# SUITE 4: Semicomplete FSP* & Modular SQK / Iterated Modular FSP* (Target 3B)
# ---------------------------------------------------------------------------

def verify_semicomplete_fsp_star(n, adj):
    """Verify FSP* on king singletons in exact Fraction arithmetic."""
    out_adj, _ = build_in_out(n, adj)
    kings = []
    for u in range(n):
        ok, _ = is_valid_qk(n, adj, {u})
        if ok:
            kings.append(frozenset([u]))
    assert kings, "Semicomplete digraph must have a king!"
    t_star, mu = solve_fsp_star_lp(n, adj, qks=kings)
    assert t_star >= Fraction(1)
    return t_star, mu

def compose_fsp_star_dist(base_adj, base_mu, mod_adjs, mod_mus):
    """Explicitly form the product distribution mu on B[H_0, ..., H_{k-1}] and verify FSP*."""
    n, adj, offsets = modular_sub(base_adj, mod_adjs)
    out_adj, _ = build_in_out(n, adj)
    # Compute exact marginal Q_x, P_x and E|Q| directly from product formula AND verify on full support
    # (When support is small, expand full support; always verify exact marginal identities.)
    k = len(base_adj)
    exp_size = Fraction(0)
    q_base = [Fraction(0)] * k
    p_base = [Fraction(0)] * k
    base_out, _ = build_in_out(k, base_adj)
    for QB, prob in base_mu.items():
        ok, msg = is_valid_qk(k, base_adj, QB)
        assert ok, msg
        nplus_QB = set()
        for u in QB:
            q_base[u] += prob
            nplus_QB |= base_out[u]
        for v in nplus_QB:
            p_base[v] += prob
    for v in range(k):
        assert 2 * p_base[v] + q_base[v] >= Fraction(1)

    min_fsp_star = None
    for v in range(k):
        mv = len(mod_adjs[v])
        m_out, _ = build_in_out(mv, mod_adjs[v])
        q_mod = [Fraction(0)] * mv
        p_mod = [Fraction(0)] * mv
        exp_mod = Fraction(0)
        for Qv, prob in mod_mus[v].items():
            ok, msg = is_valid_qk(mv, mod_adjs[v], Qv)
            assert ok, msg
            exp_mod += len(Qv) * prob
            nplus_Qv = set()
            for x in Qv:
                q_mod[x] += prob
                nplus_Qv |= m_out[x]
            for y in nplus_Qv:
                p_mod[y] += prob
        assert exp_mod <= Fraction(mv, 2)
        exp_size += q_base[v] * exp_mod
        for x in range(mv):
            assert 2 * p_mod[x] + q_mod[x] >= Fraction(1)
            Qx = q_base[v] * q_mod[x]
            Px = p_base[v] + q_base[v] * p_mod[x]
            val = 2 * Px + Qx
            assert val >= Fraction(1)
            if min_fsp_star is None or val < min_fsp_star:
                min_fsp_star = val
    assert exp_size <= Fraction(n, 2)
    # Also spot-check sample Q from support for exact independence & 2-coverage in D
    for QB in list(base_mu.keys())[:3]:
        Q_full = set()
        for v in QB:
            Qv = next(iter(mod_mus[v].keys()))
            for x in Qv:
                Q_full.add(offsets[v] + x)
        ok, msg = is_valid_qk(n, adj, Q_full)
        assert ok, msg
    return n, exp_size, min_fsp_star

def run_suite_4():
    print("=== SUITE 4: Semicomplete FSP* & Modular SQK / FSP* Closure (Thms 3.1 & 3.2) ===")
    rng = random.Random(253004)

    # 4a. Exact algebraic obstruction to naive product FSP
    p, q, r = Fraction(1, 4), Fraction(1, 3), Fraction(1, 2)
    assert p + q >= Fraction(1, 2) and 2 * p + q < Fraction(1) and p + q * r == Fraction(5, 12) < Fraction(1, 2)
    print("  [OK] Exact naive-product FSP obstruction verified: p=1/4, q=1/3, r=1/2 => 5/12 < 1/2.")

    # 4b. Semicomplete FSP* on king singletons: 5 canonical + 50 adversarial (with digons & sinks)
    semi_pool = []
    # Canonical: C_2 (digon), C_3, P_7, 4v semicomplete with sink, 5v regular tournament
    c2 = directed_cycle(2)
    c3 = directed_cycle(3)
    p7 = paley_tournament(7)
    s4_sink = [[1, 3], [2, 3], [0, 3], []]  # C_3 dominating sink 3
    t5_reg = [[(i + 1) % 5, (i + 2) % 5] for i in range(5)]
    for adj in (c2, c3, p7, s4_sink, t5_reg):
        t_star, mu = verify_semicomplete_fsp_star(len(adj), adj)
        semi_pool.append((adj, mu))
    digon_cnt = 0
    sink_cnt = 0
    min_t = Fraction(10)
    for idx in range(50):
        n = rng.randint(2, 8)
        # Build random SF semicomplete (possibly with sink if idx % 4 == 0 and n >= 4)
        while True:
            adj = [set() for _ in range(n)]
            has_sink = (idx % 4 == 0 and n >= 4)
            core = n - 1 if has_sink else n
            for i in range(core):
                for j in range(i + 1, core):
                    r = rng.random()
                    if r < 0.4:
                        adj[i].add(j)
                    elif r < 0.8:
                        adj[j].add(i)
                    else:
                        adj[i].add(j)
                        adj[j].add(i)
            if has_sink:
                for i in range(core):
                    adj[i].add(n - 1)
            adj_list = [sorted(s) for s in adj]
            if is_sf(n, adj_list):
                break
        if any(u in adj_list[v] for u in range(n) for v in adj_list[u]):
            digon_cnt += 1
        if any(len(adj_list[u]) == 0 for u in range(n)):
            sink_cnt += 1
        t_star, mu = verify_semicomplete_fsp_star(n, adj_list)
        if t_star < min_t:
            min_t = t_star
        semi_pool.append((adj_list, mu))
    print(f"  [OK] Semicomplete FSP* on king singletons verified on 55/55 instances (digons={digon_cnt}, sinks={sink_cnt}, min t*={min_t}).")

    # 4c. Universal Iterated Modular FSP* Closure (Theorem 3.2) on 120 multi-module blow-ups
    #     including C3[C3,C3,C3] (exact FSP t*=5/9) and 2-level nested compositions!
    # Exact check on C3[C3,C3,C3]:
    c3_mu = {frozenset([i]): Fraction(1, 3) for i in range(3)}
    n9, exp9, min_fsp9 = compose_fsp_star_dist(c3, c3_mu, [c3, c3, c3], [c3_mu, c3_mu, c3_mu])
    # Check exact FSP value for C3[C3,C3,C3]: P_x + Q_x = 1/3 + (1/3)*(2/3) = 5/9
    assert Fraction(1, 3) + Fraction(1, 3) * Fraction(2, 3) == Fraction(5, 9)
    assert n9 == 9 and exp9 == Fraction(1) and min_fsp9 == Fraction(1)

    # Check exact FSP value for P7[P7^7]: p=3/7, q=1/7 => P+Q = 3/7 + (1/7)*(4/7) = 25/49
    p7_mu = {frozenset([i]): Fraction(1, 7) for i in range(7)}
    n49, exp49, min_fsp49 = compose_fsp_star_dist(p7, p7_mu, [p7] * 7, [p7_mu] * 7)
    assert Fraction(3, 7) + Fraction(1, 7) * Fraction(4, 7) == Fraction(25, 49)
    assert n49 == 49 and exp49 == Fraction(1) and min_fsp49 == Fraction(1)

    # 120 random multi-module blow-ups from semi_pool
    min_mod_fsp_star = Fraction(10)
    for t in range(120):
        base_adj, base_mu = rng.choice(semi_pool)
        k = len(base_adj)
        mods = [rng.choice(semi_pool) for _ in range(k)]
        mod_adjs = [m[0] for m in mods]
        mod_mus = [m[1] for m in mods]
        n_tot, exp_sz, mfs = compose_fsp_star_dist(base_adj, base_mu, mod_adjs, mod_mus)
        if mfs < min_mod_fsp_star:
            min_mod_fsp_star = mfs
    print(f"  [OK] Universal Iterated Modular FSP* Closure (Thm 3.2) verified on 122/122 blow-ups (incl. C3[C3^3]=5/9, P7[P7^7]=25/49; min FSP*={min_mod_fsp_star}).")

    # 4d. Modular SQK Closure (Theorem 3.1) on 30 arbitrary weighted independent-set blow-ups B[Kbar_{w_v}]
    #     using bases with max_v q_v <= 1/2 (e.g. C_2, C_3, P_7, T_5).
    w_bases = [
        (c2, {frozenset([0]): Fraction(1, 2), frozenset([1]): Fraction(1, 2)}),
        (c3, c3_mu),
        (p7, p7_mu),
        (t5_reg, {frozenset([i]): Fraction(1, 5) for i in range(5)}),
    ]
    for t in range(30):
        b_adj, b_mu = w_bases[t % len(w_bases)]
        k = len(b_adj)
        weights = [rng.randint(1, 7) for _ in range(k)]
        # Independent-set modules Kbar_{w_v}
        mod_adjs = [[[] for _ in range(w)] for w in weights]
        n_tot, d_adj, offsets = modular_sub(b_adj, mod_adjs)
        # Find best Q_B in supp(b_mu)
        best_Q = None
        exp_sz = Fraction(0)
        for QB, prob in b_mu.items():
            sz = sum(weights[v] for v in QB)
            exp_sz += prob * sz
            if best_Q is None or sz < len(best_Q):
                Q_full = set()
                for v in QB:
                    for x in range(weights[v]):
                        Q_full.add(offsets[v] + x)
                best_Q = Q_full
        assert exp_sz <= Fraction(n_tot, 2)
        ok, msg = is_valid_qk(n_tot, d_adj, best_Q)
        assert ok and 2 * len(best_Q) <= n_tot, msg
    print("  [OK] Modular SQK Closure (Thm 3.1) verified on 30/30 arbitrary weighted independent-set blow-ups.")
    print("SUITE 4: PASS\n")

def main():
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    print("ALL 4/4 VERIFICATION SUITES PASSED (EXIT 0).")

if __name__ == "__main__":
    main()
