#!/usr/bin/env python3
"""Exact integer/Fraction verification for Lane 107 (alpha<=2 & Cograph Sim)."""

from fractions import Fraction
import random


def make_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def nplus_closed(out, S):
    res = set(S)
    for u in S:
        res |= out[u]
    return res


def npp(out, S):
    return nplus_closed(out, nplus_closed(out, S))


def is_indep(out, S):
    for u in S:
        if out[u] & S:
            return False
    return True


def all_qks(n, out):
    V = set(range(n))
    qks = []
    def dfs(idx, cur):
        if idx == n:
            if cur and npp(out, cur) == V:
                qks.append(frozenset(cur))
            return
        dfs(idx + 1, cur)
        if all((idx not in out[u]) and (u not in out[idx]) for u in cur):
            cur.add(idx)
            dfs(idx + 1, cur)
            cur.remove(idx)
    dfs(0, set())
    return qks


def solve_matrix_game_exact(A):
    """Exact Simplex with Fraction arithmetic for max_{x in Delta_k} min_i (A x)_i."""
    m = len(A)
    k = len(A[0])
    min_a = min(A[i][j] for i in range(m) for j in range(k))
    shift = (-min_a + Fraction(1)) if min_a <= 0 else Fraction(0)

    rows = k + 1
    cols = m + k + 1
    T = [[Fraction(0) for _ in range(cols)] for _ in range(rows)]
    basis = [m + j for j in range(k)]
    for j in range(k):
        for i in range(m):
            T[j][i] = A[i][j] + shift
        T[j][m + j] = Fraction(1)
        T[j][cols - 1] = Fraction(1)
    for i in range(m):
        T[k][i] = Fraction(-1)

    for _ in range(5000):
        enter = -1
        for c in range(cols - 1):
            if T[k][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(k):
            if T[r][enter] > 0:
                ratio = T[r][cols - 1] / T[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = T[leave][enter]
        T[leave] = [v / piv for v in T[leave]]
        for r in range(rows):
            if r == leave:
                continue
            f = T[r][enter]
            if f != 0:
                T[r] = [T[r][c] - f * T[leave][c] for c in range(cols)]
        basis[leave] = enter

    opt = T[k][cols - 1]
    val = Fraction(1) / opt - shift
    z = [Fraction(0)] * m
    for r in range(k):
        if basis[r] < m:
            z[basis[r]] = T[r][cols - 1]
    y = [T[k][m + j] for j in range(k)]
    sy = sum(y)
    sz = sum(z)
    x = [v / sy for v in y]
    w = [v / sz for v in z]
    # Verify exact saddle point
    for i in range(m):
        assert sum(A[i][j] * x[j] for j in range(k)) >= val
    for j in range(k):
        assert sum(w[i] * A[i][j] for i in range(m)) <= val
    return val, x, w


def verify_suite1_G8_refutation():
    print("[Suite 1] Verifying G8 refutation of Lane 105 Rectangular V x S_ok LP...")
    n = 8
    arcs = [
        (0, 1), (0, 4), (0, 5),
        (1, 2), (1, 5),
        (2, 0), (2, 6),
        (3, 7),
        (4, 1), (4, 2),
        (5, 2), (5, 4),
        (6, 3), (6, 7),
        (7, 0), (7, 2), (7, 4), (7, 5),
    ]
    out, inn = make_adj(n, arcs)
    # 1. Oriented (no digons), source-free, sink-free, strongly connected
    for u, v in arcs:
        assert u not in out[v], f"digon {u}-{v}"
    for u in range(n):
        assert len(inn[u]) >= 1 and len(out[u]) >= 1
        # BFS for strong connectivity
        vis = {u}
        q = [u]
        while q:
            x = q.pop()
            for y in out[x]:
                if y not in vis:
                    vis.add(y)
                    q.append(y)
        assert len(vis) == n

    # 2. Co-bipartite (hence alpha(G8) <= 2)
    C1 = {0, 1, 2, 4, 5}
    C2 = {3, 6, 7}
    assert C1 | C2 == set(range(n)) and not (C1 & C2)
    for C in (C1, C2):
        for u in C:
            for v in C:
                if u != v:
                    assert (v in out[u]) or (u in out[v])

    # 3. Compute exact M(u), B(u), M_QK(u), val_cov, and S_ok(G8)
    V = set(range(n))
    sok = []
    for u in range(n):
        Mu = sorted(V - out[u] - inn[u] - {u})
        Bu = V - npp(out, {u})
        if not Bu:
            sok.append(u)
            continue
        if not Mu:
            continue
        mqk = [x for x in Mu if not (Bu - npp(out, {x}))]
        if not mqk:
            assert u == 7, f"unexpected empty M_QK at {u}"
            continue
        A_m = [[Fraction(1) if (y == x or y in out[x]) else Fraction(0) for x in mqk] for y in Mu]
        val_m, _, _ = solve_matrix_game_exact(A_m)
        if u == 3:
            print(f"  u=3: M(3)={Mu}, B(3)={sorted(Bu)}, M_QK(3)={mqk}, val_cov={val_m}")
            assert val_m == Fraction(4, 9)
        if val_m >= Fraction(1, 2):
            sok.append(u)

    assert sok == [0, 1, 2, 4, 5, 6], f"unexpected S_ok: {sok}"

    # 4. Exact Rectangular V x S_ok LP value = 20/41 < 1/2
    A = []
    for v in range(n):
        row = []
        for u in sok:
            if v == u or v in out[u]:
                row.append(Fraction(1))
            elif u not in out[v]:
                row.append(Fraction(1, 2))
            else:
                row.append(Fraction(0))
        A.append(row)
    val, p_opt, w_opt = solve_matrix_game_exact(A)
    print(f"  Exact V x S_ok LP val = {val} (< 1/2!)")
    print(f"  Exact dual w* = {[str(x) for x in w_opt]}")
    assert val == Fraction(20, 41)
    assert w_opt == [Fraction(x, 41) for x in [9, 2, 11, 0, 7, 2, 0, 10]]

    # 5. Full Plain WLQK on G8 = 5/8 >= 1/2, plus explicit 2-QK mixture {2} & {0,6}
    qks = all_qks(n, out)
    A_full = [[Fraction(1) if v in nplus_closed(out, Q) else Fraction(0) for Q in qks] for v in range(n)]
    val_full, _, _ = solve_matrix_game_exact(A_full)
    print(f"  Exact full Plain WLQK on G8 = {val_full}")
    assert val_full == Fraction(5, 8)
    Q1, Q2 = frozenset({2}), frozenset({0, 6})
    assert Q1 in qks and Q2 in qks
    for v in range(n):
        cov = (Fraction(1, 2) if v in nplus_closed(out, Q1) else 0) + (Fraction(1, 2) if v in nplus_closed(out, Q2) else 0)
        assert cov >= Fraction(1, 2)

    # 6. Verify Theorem 1.2 (B-Covered Deletion) applies to u=7 via b=3 in G8
    M7 = V - out[7] - inn[7] - {7}
    B7 = V - npp(out, {7})
    assert B7 == {3} and M7 == {1}
    assert not ((inn[3] | {3}) & M7)
    assert (inn[3] | {3}) <= inn[7]
    print("  PASS Suite 1!")


def verify_suite2_alpha2_theorems():
    print("[Suite 2] Stress-verifying Theorems 1.2 (B-Covered Deletion) & 1.3 (Blocker-Pair QK)...")
    rng = random.Random(2026)
    bcov_checks = 0
    bpair_checks = 0
    for trial in range(400):
        n = rng.randint(5, 9)
        dig = (trial % 2 == 1)
        # Generate alpha <= 2 digraph
        non_adj = [set() for _ in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if rng.random() < 0.45 and not (non_adj[u] & non_adj[v]):
                non_adj[u].add(v)
                non_adj[v].add(u)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if j in non_adj[i]:
                    continue
                if dig and rng.random() < 0.25:
                    arcs.append((i, j))
                    arcs.append((j, i))
                elif rng.random() < 0.5:
                    arcs.append((i, j))
                else:
                    arcs.append((j, i))
        out, inn = make_adj(n, arcs)
        V = set(range(n))

        # Check Theorem 1.2 on every B-covered vertex
        for u in range(n):
            Mu = V - out[u] - inn[u] - {u}
            Bu = V - npp(out, {u})
            for b in Bu:
                if not ((inn[b] | {b}) & Mu):
                    bcov_checks += 1
                    assert (inn[b] | {b}) <= inn[u]
                    # Check Q(D - u) <= Q(D)
                    sub_nodes = [x for x in range(n) if x != u]
                    idx = {x: i for i, x in enumerate(sub_nodes)}
                    sub_arcs = [(idx[x], idx[y]) for x, y in arcs if x != u and y != u]
                    sub_out, _ = make_adj(n - 1, sub_arcs)
                    for Qsub in all_qks(n - 1, sub_out):
                        Qorig = {sub_nodes[i] for i in Qsub}
                        assert is_indep(out, Qorig) and npp(out, Qorig) == V
                    break

        # Check Theorem 1.3 (Blocker-Pair Universal QK Lemma)
        iss = [{u} for u in range(n)] + [{u, v} for u in range(n) for v in non_adj[u] if u < v]
        for I in iss:
            BI = V - npp(out, I)
            if len(BI) < 2:
                continue
            b_nodes = sorted(BI)
            b_idx = {x: i for i, x in enumerate(b_nodes)}
            b_arcs = [(b_idx[x], b_idx[y]) for x, y in arcs if x in BI and y in BI]
            b_out, _ = make_adj(len(b_nodes), b_arcs)
            NI = nplus_closed(out, I)
            for Qsub in all_qks(len(b_nodes), b_out):
                if len(Qsub) == 2:
                    bpair_checks += 1
                    Qstar = {b_nodes[i] for i in Qsub}
                    assert is_indep(out, Qstar)
                    assert npp(out, Qstar) == V
                    # N^+[I] <= N^+(Qstar)
                    nplus_open = set()
                    for q in Qstar:
                        nplus_open |= out[q]
                    assert NI <= nplus_open
    print(f"  Verified {bcov_checks} B-covered deletions and {bpair_checks} Blocker-Pair QK lifts (0 failures)!")
    print("  PASS Suite 2!")


def verify_suite3_cograph_refutation_and_thm22():
    print("[Suite 3] Verifying Cograph F_canon_lift refutation (n=8, val=2/5) & Theorem 2.2...")
    # 1. Exact n=8 F_canon_lift counterexample
    n = 8
    arcs = [
        (0, 2), (0, 3), (0, 5), (0, 6),
        (1, 2), (1, 3), (1, 6),
        (2, 3), (2, 5), (2, 7),
        (3, 4),
        (4, 0), (4, 1), (4, 2), (4, 6), (4, 7),
        (5, 1), (5, 6),
        (6, 2), (6, 3), (6, 7),
        (7, 0), (7, 1), (7, 3), (7, 5),
    ]
    out, inn = make_adj(n, arcs)
    V = set(range(n))
    # Canonical join parts: {0,1}, {2}, {3,4,5}, {6}, {7}
    parts = [{0, 1}, {2}, {3, 4, 5}, {6}, {7}]
    for i in range(len(parts)):
        for j in range(i + 1, len(parts)):
            for u in parts[i]:
                for v in parts[j]:
                    assert (v in out[u]) or (u in out[v])
    # Verify {3,4,5} is (3->4) disjoint union {5}
    assert 4 in out[3] and 3 not in out[4]
    assert 5 not in out[3] and 3 not in out[5] and 5 not in out[4] and 4 not in out[5]
    assert 1 not in out[0] and 0 not in out[1]

    def induced_qks(sub):
        nodes = sorted(sub)
        idx = {x: i for i, x in enumerate(nodes)}
        s_arcs = [(idx[x], idx[y]) for x, y in arcs if x in sub and y in sub]
        s_out, _ = make_adj(len(nodes), s_arcs)
        return [frozenset(nodes[i] for i in q) for q in all_qks(len(nodes), s_out)]

    flift = set()
    for p in parts:
        other = V - p
        for q in induced_qks(p):
            if npp(out, q) == V:
                flift.add(q)
            else:
                n1p = nplus_closed(out, q) & p
                wstar = other - nplus_closed(out, n1p)
                for qs in induced_qks(wstar):
                    flift.add(qs)
    qlist = sorted(flift, key=lambda s: sorted(s))
    A_lift = [[Fraction(1) if v in nplus_closed(out, q) else Fraction(0) for q in qlist] for v in range(n)]
    val_lift, _, _ = solve_matrix_game_exact(A_lift)
    print(f"  Cograph n=8 F_canon_lift exact val = {val_lift} (< 1/2!)")
    assert val_lift == Fraction(2, 5)

    qall = all_qks(n, out)
    A_all = [[Fraction(1) if v in nplus_closed(out, q) else Fraction(0) for q in qall] for v in range(n)]
    val_all, _, _ = solve_matrix_game_exact(A_all)
    print(f"  Cograph n=8 full Plain WLQK exact val = {val_all} (>= 1/2!)")
    assert val_all >= Fraction(1, 2)

    # 2. Stress-verify Theorem 2.2(b) explicit construction on 150 random source-free joins H = (I_a U C_1 U ... U C_m) bowtie B
    rng = random.Random(2027)
    thm22_checks = 0
    for trial in range(150):
        a = rng.randint(3, 6)
        m = rng.randint(1, 3)
        cliques = [rng.randint(2, 4) for _ in range(m)]
        b_sz = rng.randint(2, a)
        n_h = a + sum(cliques) + b_sz
        dig = (trial % 2 == 1)
        Ia = list(range(a))
        pos = a
        C_lists = []
        for sz in cliques:
            C_lists.append(list(range(pos, pos + sz)))
            pos += sz
        B = list(range(pos, n_h))
        D1 = list(range(pos))
        arcs_h = set()
        # Orient each clique C_j arbitrarily (sources allowed!)
        for C in C_lists:
            for i in range(len(C)):
                for j in range(i + 1, len(C)):
                    if dig and rng.random() < 0.25:
                        arcs_h.add((C[i], C[j])); arcs_h.add((C[j], C[i]))
                    elif rng.random() < 0.5:
                        arcs_h.add((C[i], C[j]))
                    else:
                        arcs_h.add((C[j], C[i]))
        # Orient B arbitrarily (not even a cograph!)
        for i in range(len(B)):
            for j in range(i + 1, len(B)):
                if rng.random() < 0.5:
                    continue
                if dig and rng.random() < 0.25:
                    arcs_h.add((B[i], B[j])); arcs_h.add((B[j], B[i]))
                elif rng.random() < 0.5:
                    arcs_h.add((B[i], B[j]))
                else:
                    arcs_h.add((B[j], B[i]))
        # Complete join D1 bowtie B
        for u in D1:
            for v in B:
                if dig and rng.random() < 0.25:
                    arcs_h.add((u, v)); arcs_h.add((v, u))
                elif rng.random() < 0.5:
                    arcs_h.add((u, v))
                else:
                    arcs_h.add((v, u))
        # Enforce: every b in B has an in-neighbor in Ia, and every x in Ia has an in-neighbor in B (so Ia is source-free in H)
        for b in B:
            if not any((x, b) in arcs_h for x in Ia):
                x = rng.choice(Ia)
                arcs_h.add((x, b))
        for x in Ia:
            if not any((b, x) in arcs_h for b in B):
                b = rng.choice(B)
                arcs_h.add((b, x))
        out_h, inn_h = make_adj(n_h, list(arcs_h))
        if any(len(inn_h[v]) == 0 for v in range(n_h)):
            continue
        thm22_checks += 1

        # Construct Theorem 2.2(b) explicit distribution
        Q0 = set()
        for b in B:
            ab = next(x for x in Ia if b in out_h[x])
            Q0.add(ab)
        rem = sorted(set(Ia) - Q0)
        X1 = set(rem[:len(rem) // 2])
        X2 = set(rem[len(rem) // 2:])
        # For each clique C_j, compute exact bipartisan distribution over kings of C_j
        mu_list = []
        for C in C_lists:
            C_set = set(C)
            kings = []
            for u in C:
                n1c = (out_h[u] & C_set) | {u}
                n2c = set(n1c)
                for y in n1c:
                    n2c |= (out_h[y] & C_set)
                if n2c == C_set:
                    kings.append(u)
            Ac = [[Fraction(1) if (v == u or v in out_h[u]) else Fraction(0) for u in kings] for v in C]
            vc, pc, _ = solve_matrix_game_exact(Ac)
            assert vc >= Fraction(1, 2)
            mu_list.append([(kings[i], pc[i]) for i in range(len(kings)) if pc[i] > 0])

        # Enumerate product distribution
        dist = [(Fraction(1, 2), Q0 | X1), (Fraction(1, 2), Q0 | X2)]
        for mu in mu_list:
            new_dist = []
            for pr, S in dist:
                for q, pq in mu:
                    new_dist.append((pr * pq, S | {q}))
            dist = new_dist

        assert sum(pr for pr, _ in dist) == Fraction(1)
        Vh = set(range(n_h))
        exp_sz = Fraction(0)
        cov_prob = [Fraction(0)] * n_h
        for pr, Q in dist:
            assert is_indep(out_h, Q)
            assert npp(out_h, Q) == Vh
            exp_sz += pr * len(Q)
            for v in nplus_closed(out_h, Q):
                cov_prob[v] += pr
        assert exp_sz <= Fraction(n_h, 2)
        for v in range(n_h):
            assert cov_prob[v] >= Fraction(1, 2)

    print(f"  Verified Theorem 2.2(b) exact Sim(H) distribution on {thm22_checks} random source-free joins (0 failures)!")
    print("  PASS Suite 3!")


if __name__ == "__main__":
    verify_suite1_G8_refutation()
    verify_suite2_alpha2_theorems()
    verify_suite3_cograph_refutation_and_thm22()
    print("\nALL 3 EXACT FRACTION VERIFICATION SUITES PASSED!")
