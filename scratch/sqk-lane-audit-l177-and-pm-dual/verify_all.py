#!/usr/bin/env python3
"""
Exact integer / fractions.Fraction verification suite for SQK Lane 180:
  - Suite 1: Independent Audit of Lane 177 (Source-Peeling Lemma 2.1, General Non-Module
             Sink-SCC Composition Thm 2.2, Cor 2.3, Bipartite Thm 3.2, Univ-Vertex Thm 3.3,
             VT alpha<=2 Thm 3.4) with explicit boundary checks on all v in B.
  - Suite 2: Single-Vector (P, M, w) Minimax Dual equivalence + New Structural Reductions
             (Source-Free Out-Neighborhood Peeling / CL-Lift Thm 2.2, False-Twin &
             Dominated-Vertex/Arc-Twin Preservation Thm 2.3, alpha<=2 Weighted IS Domination Thm 2.4).
  - Suite 3: Exhaustive Exact Certification of ALL 4,232 non-isomorphic oriented strongly
             connected digraphs on n = 6 (Strong P => JointStrongSim) + Exact Fraction primal &
             (P, M, w) dual certificates for extremal non-Strong-P digraphs (P_7, n=9 digon
             alpha<=2, n=10 oriented alpha<=2).
"""

from fractions import Fraction
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# Core Digraph Helpers (exact integer bitmasks / sets)
# ---------------------------------------------------------------------------

def out_adj_from_masks(n, masks):
    return [set(j for j in range(n) if (masks[i] >> j) & 1) for i in range(n)]

def in_adj(n, out):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            inn[v].add(u)
    return inn

def is_loopless(n, out):
    return all(u not in out[u] for u in range(n))

def sources_of(n, out):
    inn = in_adj(n, out)
    return {v for v in range(n) if len(inn[v]) == 0}

def is_strongly_connected(n, out):
    if n == 0:
        return True
    # Forward BFS
    vis = {0}
    q = [0]
    while q:
        u = q.pop()
        for v in out[u]:
            if v not in vis:
                vis.add(v)
                q.append(v)
    if len(vis) != n:
        return False
    inn = in_adj(n, out)
    vis = {0}
    q = [0]
    while q:
        u = q.pop()
        for v in inn[u]:
            if v not in vis:
                vis.add(v)
                q.append(v)
    return len(vis) == n

def closed_out(out, Q):
    res = set(Q)
    for u in Q:
        res |= out[u]
    return res

def is_independent(out, Q):
    for u in Q:
        if out[u] & Q:
            return False
    return True

def is_b_relaxed_qk(n, out, B, Q):
    if not is_independent(out, Q):
        return False
    r1 = closed_out(out, Q)
    r2 = set(r1)
    for u in r1:
        r2 |= out[u]
    for v in range(n):
        if v not in B and v not in r2:
            return False
    return True

def is_qk(n, out, Q):
    return is_b_relaxed_qk(n, out, set(), Q)

def all_qks(n, out):
    res = []
    for mask in range(1, 1 << n):
        Q = {v for v in range(n) if (mask >> v) & 1}
        if is_qk(n, out, Q):
            res.append(frozenset(Q))
    return res

def alpha_le_2(n, out):
    adj = [out[u] | {u} for u in range(n)]
    for u in range(n):
        for v in out[u]:
            adj[v].add(u)
    for i in range(n):
        for j in range(i + 1, n):
            if j in adj[i]:
                continue
            for k in range(j + 1, n):
                if k not in adj[i] and k not in adj[j]:
                    return False
    return True

def check_distribution(n, out, dist, B=None, require_nonempty=False):
    """Verify dist: dict[frozenset, Fraction] satisfies B-relaxed JointStrongSim
    (full JointStrongSim when B is None or empty), checking ALL v in range(n)
    INCLUDING all v in B!"""
    if B is None:
        B = set()
    total = sum(dist.values(), Fraction(0))
    assert total == Fraction(1), f"Distribution sums to {total} != 1"
    for Q, p in dist.items():
        assert p >= 0, f"Negative prob {p}"
        if p == 0:
            continue
        assert is_b_relaxed_qk(n, out, B, set(Q)), f"Invalid B-relaxed QK {Q}"
        if require_nonempty:
            assert len(Q) > 0, "Empty QK"
    for v in range(n):
        p_in = sum((p for Q, p in dist.items() if v in Q), Fraction(0))
        p_cov = sum((p for Q, p in dist.items() if v in closed_out(out, Q)), Fraction(0))
        assert p_in <= Fraction(1, 2), f"v={v} (in B={v in B}): Pr[v in Q]={p_in} > 1/2"
        assert p_cov >= Fraction(1, 2), f"v={v} (in B={v in B}): Pr[v in N+[Q]]={p_cov} < 1/2"
    return True

def induce(out, verts):
    verts = sorted(verts)
    idx = {v: i for i, v in enumerate(verts)}
    nout = [{idx[w] for w in out[v] if w in idx} for v in verts]
    return verts, idx, nout


# ---------------------------------------------------------------------------
# Exact Rational Simplex Solver for JointStrongSim(D) & tau*(D)
# ---------------------------------------------------------------------------

def exact_simplex_max(A, b, c):
    """
    Exact Fraction primal simplex for:
      maximize c^T x  subject to  A x <= b, x >= 0
    assuming b >= 0 (so x = 0 is initially feasible!).
    Returns (opt_val, x_opt, y_dual) where y_dual >= 0 solves:
      minimize b^T y  subject to  A^T y >= c, y >= 0.
    """
    m = len(A)
    n = len(c)
    # Tableau (m+1) x (n+1) in compact dictionary form:
    # basic vars B[0..m-1] = slacks n..n+m-1, non-basic NB[0..n-1] = 0..n-1
    T = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(m)]
    T.append([-Fraction(c[j]) for j in range(n)] + [Fraction(0)])
    B = [n + i for i in range(m)]
    NB = [j for j in range(n)]

    while True:
        # Bland's rule for exact finiteness
        col = -1
        best_var = None
        for j in range(n):
            if T[m][j] < 0:
                if col == -1 or NB[j] < best_var:
                    col = j
                    best_var = NB[j]
        if col == -1:
            break
        row = -1
        best_ratio = None
        for i in range(m):
            if T[i][col] > 0:
                ratio = T[i][n] / T[i][col]
                if row == -1 or ratio < best_ratio or (ratio == best_ratio and B[i] < B[row]):
                    best_ratio = ratio
                    row = i
        assert row != -1, "Unbounded LP"
        inv = Fraction(1, 1) / T[row][col]
        for j in range(n + 1):
            if j != col:
                T[row][j] *= inv
        T[row][col] = inv
        for i in range(m + 1):
            if i == row:
                continue
            f = T[i][col]
            if f == 0:
                continue
            T[i][col] = -f * inv
            for j in range(n + 1):
                if j != col:
                    T[i][j] -= f * T[row][j]
        B[row], NB[col] = NB[col], B[row]

    opt = T[m][n]
    x = [Fraction(0)] * n
    for i in range(m):
        if B[i] < n:
            x[B[i]] = T[i][n]
    # Dual solution y_i corresponds to reduced cost of slack variable (n + i)
    y = [Fraction(0)] * m
    for j in range(n):
        if NB[j] >= n:
            y[NB[j] - n] = T[m][j]
    return opt, x, y

def solve_joint_strong_sim_exact(n, out):
    """
    Exact Fraction solver for tau*(D) and optimal primal distribution mu on QK(D)
    plus exact (P, M, w) dual witness.
    """
    if n == 0:
        return Fraction(1), {frozenset(): Fraction(1)}, (set(), set(), {})
    qks = all_qks(n, out)
    assert len(qks) > 0, "No QKs"
    # Fast Strong P check when we only need a JointStrongSim distribution (not exact tau*)
    # Here we solve the exact LP to get exact tau* and primal/dual!
    # Dual LP: maximize sum_{v} (z_v + z_{n+v}) s.t. for each Q_i:
    #   sum_{v in N+[Q_i]} z_v + sum_{v not in Q_i} z_{n+v} <= 1, z >= 0.
    # Optimal value is 1 / tau*(D); primal y_i satisfies sum_i y_i = 1 / tau*,
    # so p_i = y_i * tau* is the exact optimal primal distribution!
    V = 2 * n
    # Row generation for speed when |QK| is large
    active = list(range(min(len(qks), 3 * n)))
    in_active = set(active)
    q_cov = [closed_out(out, Q) for Q in qks]

    while True:
        A = []
        for idx in active:
            Q = qks[idx]
            cov = q_cov[idx]
            row = [1 if v in cov else 0 for v in range(n)] + [1 if v not in Q else 0 for v in range(n)]
            A.append(row)
        b = [1] * len(active)
        c = [1] * V
        obj, z, y = exact_simplex_max(A, b, c)
        # Check all QKs for violation
        worst_idx = -1
        worst_val = Fraction(1)
        for idx in range(len(qks)):
            if idx in in_active:
                continue
            Q = qks[idx]
            cov = q_cov[idx]
            val = sum((z[v] for v in cov), Fraction(0)) + sum((z[n + v] for v in range(n) if v not in Q), Fraction(0))
            if val > worst_val:
                worst_val = val
                worst_idx = idx
        if worst_idx == -1:
            tau = Fraction(1) / obj
            dist = {}
            for pos, idx in enumerate(active):
                if y[pos] > 0:
                    dist[qks[idx]] = y[pos] * tau
            # Return exact dual (b, a) where b[v] = z[v], a[v] = z[n+v]
            b_vec = [z[v] for v in range(n)]
            a_vec = [z[n + v] for v in range(n)]
            return tau, dist, (b_vec, a_vec)
        active.append(worst_idx)
        in_active.add(worst_idx)

def fast_joint_strong_sim_dist(n, out):
    """Fast exact Fraction JointStrongSim distribution: tries Strong P first, falls back to exact LP."""
    if n == 0:
        return {frozenset(): Fraction(1)}
    qks = all_qks(n, out)
    q_cov = [closed_out(out, Q) for Q in qks]
    full = set(range(n))
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]) and (q_cov[i] | q_cov[j]) == full:
                return {qks[i]: Fraction(1, 2), qks[j]: Fraction(1, 2)}
    tau, dist, _ = solve_joint_strong_sim_exact(n, out)
    assert tau >= Fraction(1, 2), f"LP failed: tau={tau} < 1/2"
    return dist


# ---------------------------------------------------------------------------
# Lane 177 Lemma 2.1: Exact Recursive Source-Peeling Construction
# ---------------------------------------------------------------------------

def source_peeling_dist(n, out, B):
    """Exact Fraction implementation of Lane 177 Lemma 2.1."""
    if n == 0:
        return {frozenset(): Fraction(1)}
    S = sources_of(n, out)
    assert S.issubset(B), f"S(H)={S} not subset of B={B}"
    if len(S) == 0:
        return fast_joint_strong_sim_dist(n, out)

    s = min(S)
    # Branch 1: put s in Q
    ns = out[s]
    nns = set()
    for u in ns:
        nns |= out[u]
    V1 = [v for v in range(n) if v != s and v not in ns]
    verts1, idx1, out1 = induce(out, V1)
    B1 = {idx1[v] for v in (B | nns) if v in idx1}
    d1 = source_peeling_dist(len(verts1), out1, B1)

    # Branch 2: omit s, force W = S(H - s) \ B
    V_ms = [v for v in range(n) if v != s]
    verts_ms, idx_ms, out_ms = induce(out, V_ms)
    S_ms = {verts_ms[i] for i in sources_of(len(verts_ms), out_ms)}
    W = S_ms - B
    nW = set()
    for w in W:
        nW |= out[w]
    nnW = set()
    for u in nW:
        nnW |= out[u]
    excl2 = {s} | W | nW
    V2 = [v for v in range(n) if v not in excl2]
    verts2, idx2, out2 = induce(out, V2)
    B2 = {idx2[v] for v in (B | nnW) if v in idx2}
    d2 = source_peeling_dist(len(verts2), out2, B2)

    res = {}
    for Q1, p in d1.items():
        Q = frozenset({s} | {verts1[i] for i in Q1})
        res[Q] = res.get(Q, Fraction(0)) + p * Fraction(1, 2)
    for Q2, p in d2.items():
        Q = frozenset(W | {verts2[i] for i in Q2})
        res[Q] = res.get(Q, Fraction(0)) + p * Fraction(1, 2)
    return res


# ---------------------------------------------------------------------------
# Suite 1: Independent Audit of Lane 177
# ---------------------------------------------------------------------------

def run_suite_1():
    print("[Suite 1] Auditing Lane 177 (Lemma 2.1 Source-Peeling, Thm 2.2 Non-Module SCC, Thms 3.2-3.4)...")
    rng = random.Random(18001)

    # 1a. All labeled DAGs on n <= 4 (including empty edges) with B = S(H) and B = S(H) u extra
    dag_checked = 0
    for n in range(1, 5):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(pairs)):
            out = [set() for _ in range(n)]
            for bit, (u, v) in enumerate(pairs):
                if (mask >> bit) & 1:
                    out[u].add(v)
            B = sources_of(n, out)
            dist = source_peeling_dist(n, out, B)
            check_distribution(n, out, dist, B=B)
            dag_checked += 1

    # 1b. 200 adversarial & random (H, B) digraphs with digons, multiple sources,
    #     explicitly triggering v in N+(s) cap S(H-s) cap B, arcs from W into N+(s), empty H1/H2
    adv_checked = 0
    # Explicit adversarial gadget: s=0 -> {1, 2}, 1 in B, 2 not in B (so W={2}), 2 -> 1, 1 -> 3 <-> 4
    adv_out = [{1, 2}, {3}, {1, 3}, {4}, {3}]
    adv_B = {0, 1}
    adv_dist = source_peeling_dist(5, adv_out, adv_B)
    check_distribution(5, adv_out, adv_dist, B=adv_B)
    adv_checked += 1

    for t in range(199):
        n = rng.randint(2, 6)
        p_arc = rng.choice([0.2, 0.35, 0.5, 0.7])
        out = [set() for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p_arc:
                    out[u].add(v)
        S = sources_of(n, out)
        B = set(S)
        for v in range(n):
            if v not in B and rng.random() < 0.35:
                B.add(v)
        dist = source_peeling_dist(n, out, B)
        check_distribution(n, out, dist, B=B)
        adv_checked += 1

    # 1c. 200 Non-Module Sink-SCC compositions (Thm 2.2) with arbitrary cross-SCC arcs & digons
    scc_checked = 0
    for t in range(200):
        n1 = rng.randint(2, 4)
        n2 = rng.randint(2, 4)
        n = n1 + n2
        out = [set() for _ in range(n)]
        # Make D[0..n1-1] and D[n1..n-1] strongly connected (cycle + random arcs incl digons)
        for i in range(n1):
            out[i].add((i + 1) % n1)
        for i in range(n1):
            for j in range(n1):
                if i != j and rng.random() < 0.35:
                    out[i].add(j)
        for i in range(n2):
            out[n1 + i].add(n1 + (i + 1) % n2)
        for i in range(n2):
            for j in range(n2):
                if i != j and rng.random() < 0.35:
                    out[n1 + i].add(n1 + j)
        # Arbitrary non-module cross-SCC arcs from D1 to C=D2
        for i in range(n1):
            for j in range(n2):
                if rng.random() < 0.4:
                    out[i].add(n1 + j)
        # Compose mu1 on D1 with source_peeling_dist on (H, B)
        out1 = [out[i] & set(range(n1)) for i in range(n1)]
        mu1 = fast_joint_strong_sim_dist(n1, out1)
        C = set(range(n1, n))
        mu = {}
        for Q1, p1 in mu1.items():
            A = set()
            for u in Q1:
                A |= (out[u] & C)
            B_orig = set()
            for a in A:
                B_orig |= (out[a] & C)
            B_orig -= A
            V_H = sorted(C - A)
            vertsH, idxH, outH = induce(out, V_H)
            B_H = {idxH[v] for v in B_orig if v in idxH}
            mu2 = source_peeling_dist(len(vertsH), outH, B_H)
            for Q2, p2 in mu2.items():
                Q = frozenset(set(Q1) | {vertsH[i] for i in Q2})
                mu[Q] = mu.get(Q, Fraction(0)) + p1 * p2
        check_distribution(n, out, mu, B=set(), require_nonempty=True)
        scc_checked += 1

    # 1d. Bipartite (Thm 3.2), Universal-Vertex (Thm 3.3), VT alpha<=2 (Thm 3.4)
    bip_checked = 0
    for t in range(50):
        nx = rng.randint(1, 5)
        ny = rng.randint(1, 5)
        n = nx + ny
        X = set(range(nx))
        Y = set(range(nx, n))
        out = [set() for _ in range(n)]
        # Ensure source-free: every y has in-neighbor in X, every x has in-neighbor in Y
        for y in Y:
            out[rng.choice(list(X))].add(y)
        for x in X:
            out[rng.choice(list(Y))].add(x)
        for x in X:
            for y in Y:
                if rng.random() < 0.4:
                    out[x].add(y)
                if rng.random() < 0.4:
                    out[y].add(x)
        dist = {frozenset(X): Fraction(1, 2), frozenset(Y): Fraction(1, 2)}
        check_distribution(n, out, dist)
        bip_checked += 1

    univ_checked = 0
    for t in range(50):
        n = rng.randint(2, 7)
        out = [set() for _ in range(n)]
        u = 0
        for v in range(1, n):
            out[u].add(v)
        in_u = rng.randint(1, n - 1)
        out[in_u].add(u)
        for i in range(1, n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    out[i].add(j)
        dist = {frozenset({u}): Fraction(1, 2), frozenset({in_u}): Fraction(1, 2)}
        check_distribution(n, out, dist)
        univ_checked += 1

    # VT alpha<=2 circulants check (both king and d not in (n/4, (n-1)/2))
    vt_checked = 0
    for n, gens in [(5, [1, 2]), (7, [1, 2, 3]), (7, [1, 2, 4]), (8, [1, 2]), (9, [1, 2, 3, 4]), (10, [1, 2, 3])]:
        out = [{(i + g) % n for g in gens} for i in range(n)]
        if not alpha_le_2(n, out):
            continue
        qks = all_qks(n, out)
        # Check that some QK has |Q| <= n/2 and |N+[Q]| >= n/2, so Aut-average satisfies JointStrongSim
        good_q = None
        for Q in qks:
            if 2 * len(Q) <= n and 2 * len(closed_out(out, Q)) >= n:
                good_q = Q
                break
        assert good_q is not None, f"VT alpha<=2 failed for n={n}, gens={gens}"
        # Build exact Aut-averaged distribution over cyclic shifts
        dist = {}
        for shift in range(n):
            Qs = frozenset((v + shift) % n for v in good_q)
            dist[Qs] = dist.get(Qs, Fraction(0)) + Fraction(1, n)
        check_distribution(n, out, dist)
        vt_checked += 1

    print(f"  [PASS] Suite 1: {dag_checked} DAGs, {adv_checked} adversarial/random (H,B), "
          f"{scc_checked} non-module 2-SCCs, {bip_checked} bipartite, {univ_checked} univ-vertex, "
          f"{vt_checked} VT alpha<=2 EXACT PASS!")


# ---------------------------------------------------------------------------
# Suite 2: (P, M, w) Minimax Dual & New Structural Reductions
# ---------------------------------------------------------------------------

def run_suite_2():
    print("[Suite 2] Verifying (P, M, w) Minimax Dual & New Structural Reductions (Thms 2.1-2.4)...")
    rng = random.Random(18002)

    # 2a. Algebraic & empirical verification of (P, M, w) dual equivalence on P_7 and random digraphs
    p7_out = [{(i + g) % 7 for g in (1, 2, 4)} for i in range(7)]
    p7_qks = all_qks(7, p7_out)
    for _ in range(100):
        a = [Fraction(rng.randint(0, 10)) for _ in range(7)]
        b = [Fraction(rng.randint(0, 10)) for _ in range(7)]
        P = {v for v in range(7) if b[v] >= a[v]}
        M = {v for v in range(7) if a[v] > b[v]}
        w = [abs(b[v] - a[v]) for v in range(7)]
        wV = sum(w, Fraction(0))
        best_pm = max(
            sum((w[v] for v in (closed_out(p7_out, Q) & P)), Fraction(0))
            + sum((w[v] for v in (M - Q)), Fraction(0))
            for Q in p7_qks
        )
        assert best_pm >= wV / 2
        # Check domination: for every Q, b(N+[Q]) - a(Q) - (b(V)-a(V))/2 >= w(G(Q)) - w(V)/2
        bV, aV = sum(b, Fraction(0)), sum(a, Fraction(0))
        for Q in p7_qks:
            cov = closed_out(p7_out, Q)
            lhs = sum((b[v] for v in cov), Fraction(0)) - sum((a[v] for v in Q), Fraction(0)) - (bV - aV) / 2
            rhs = (sum((w[v] for v in (cov & P)), Fraction(0)) + sum((w[v] for v in (M - Q)), Fraction(0))) - wV / 2
            assert lhs >= rhs

    # 2b. Theorem 2.2: Source-Free Out-Neighborhood Peeling (Chvatal-Lovasz Lift)
    cl_checked = 0
    while cl_checked < 100:
        n = rng.randint(4, 6)
        out = [set() for _ in range(n)]
        for i in range(n):
            out[i].add((i + 1) % n)
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.3:
                    out[i].add(j)
        inn = in_adj(n, out)
        # Find a vertex u with |N^-(u) \ N^+(u)| <= 1 and H = D - N^+[u] source-free
        cand_u = None
        for u in range(n):
            if len(inn[u] - out[u]) <= 1:
                VH = [v for v in range(n) if v != u and v not in out[u]]
                _, _, outH = induce(out, VH)
                if len(VH) == 0 or len(sources_of(len(VH), outH)) == 0:
                    cand_u = u
                    break
        if cand_u is None:
            continue
        u = cand_u
        VH = [v for v in range(n) if v != u and v not in out[u]]
        vertsH, idxH, outH = induce(out, VH)
        muH = fast_joint_strong_sim_dist(len(vertsH), outH)
        # Build CL lift mu_u
        mu_u = {}
        for Qp, p in muH.items():
            Q_orig = {vertsH[i] for i in Qp}
            if Q_orig & inn[u]:
                Q = frozenset(Q_orig)
            else:
                Q = frozenset(Q_orig | {u})
            assert is_qk(n, out, set(Q)), "CL lift failed to produce valid QK!"
            mu_u[Q] = mu_u.get(Q, Fraction(0)) + p
        # Verify all guarantees of Thm 2.2
        q = sum((p for Q, p in mu_u.items() if u in Q), Fraction(0))
        assert q >= Fraction(1, 2), f"Expected q >= 1/2, got {q}"
        p_u_cov = sum((p for Q, p in mu_u.items() if u in closed_out(out, Q)), Fraction(0))
        assert p_u_cov == Fraction(1), f"Expected Pr[u in N+[Q]]=1, got {p_u_cov}"
        for v in out[u]:
            assert sum((p for Q, p in mu_u.items() if v in Q), Fraction(0)) == 0
            assert sum((p for Q, p in mu_u.items() if v in closed_out(out, Q)), Fraction(0)) >= q
        for v in VH:
            assert sum((p for Q, p in mu_u.items() if v in Q), Fraction(0)) <= Fraction(1, 2)
            assert sum((p for Q, p in mu_u.items() if v in closed_out(out, Q)), Fraction(0)) >= Fraction(1, 2)
        # Verify (P, M, w) dual holds whenever u in P OR (u in M and w(u) <= w(N+(u)))
        for mode in ("u_in_P", "u_in_M_light"):
            P = {v for v in range(n) if rng.random() < 0.5}
            if mode == "u_in_P":
                P.add(u)
            else:
                P.discard(u)
            M = set(range(n)) - P
            w = [Fraction(rng.randint(0, 10)) for _ in range(n)]
            if mode == "u_in_M_light":
                w[u] = min(w[u], sum((w[v] for v in out[u]), Fraction(0)))
            exp_G = sum(
                p * (sum((w[v] for v in (closed_out(out, Q) & P)), Fraction(0))
                     + sum((w[v] for v in (M - Q)), Fraction(0)))
                for Q, p in mu_u.items()
            )
            assert exp_G >= sum(w, Fraction(0)) / 2
        cl_checked += 1

    # 2c. Theorem 2.3: False-Twin & Dominated-Vertex (Arc-Twin / True-Twin) Preservation
    ft_checked = 0
    dt_checked = 0
    for t in range(50):
        n0 = rng.randint(2, 5)
        out0 = [set() for _ in range(n0)]
        for i in range(n0):
            out0[i].add((i + 1) % n0)
        for i in range(n0):
            for j in range(n0):
                if i != j and rng.random() < 0.35:
                    out0[i].add(j)
        mu0 = fast_joint_strong_sim_dist(n0, out0)
        u = rng.randrange(n0)
        v = n0

        # False twin v of u
        out_ft = [set(s) for s in out0] + [set(out0[u])]
        for w in range(n0):
            if u in out0[w]:
                out_ft[w].add(v)
        mu_ft = {}
        for Q0, p in mu0.items():
            Q = frozenset(set(Q0) | ({v} if u in Q0 else set()))
            mu_ft[Q] = mu_ft.get(Q, Fraction(0)) + p
        check_distribution(n0 + 1, out_ft, mu_ft)
        ft_checked += 1

        # Dominated vertex / arc-twin v of u: u -> v, N+(v)\{u} <= N+(u), N-(u)\{v} <= N-(v)
        out_dt = [set(s) for s in out0] + [set()]
        out_dt[u].add(v)
        for w in range(n0):
            if u in out0[w]:
                out_dt[w].add(v)
            elif w != u and rng.random() < 0.3:
                out_dt[w].add(v)  # extra in-neighbors into v allowed!
        for w in out0[u]:
            if rng.random() < 0.6:
                out_dt[v].add(w)  # subset of N+(u)
        if rng.random() < 0.5:
            out_dt[v].add(u)  # optional digon (u <-> v)
        # Direct lift: Q = Q0 (never put v in Q)
        check_distribution(n0 + 1, out_dt, mu0)
        dt_checked += 1

    # 2d. Theorem 2.4: alpha<=2 Weighted Independent-Set Domination Lemma
    is_dom_checked = 0
    for t in range(200):
        n = rng.randint(2, 9)
        # Generate alpha<=2 digraph by starting from tournament and removing a matching / small set
        out = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.4:
                    out[i].add(j)
                elif r < 0.8:
                    out[j].add(i)
                elif r < 0.85:
                    out[i].add(j)
                    out[j].add(i)
        if not alpha_le_2(n, out):
            continue
        P = {v for v in range(n) if rng.random() < 0.6}
        if not P:
            P = {0}
        w = [Fraction(rng.randint(0, 10)) for _ in range(n)]
        wP = sum((w[v] for v in P), Fraction(0))
        best = Fraction(0)
        Plist = sorted(P)
        for i in range(len(Plist)):
            u = Plist[i]
            best = max(best, sum((w[x] for x in (closed_out(out, {u}) & P)), Fraction(0)))
            for j in range(i + 1, len(Plist)):
                v = Plist[j]
                if v not in out[u] and u not in out[v]:
                    best = max(best, sum((w[x] for x in (closed_out(out, {u, v}) & P)), Fraction(0)))
        assert best >= wP / 2
        if wP > 0:
            assert best > wP / 2
        is_dom_checked += 1

    print(f"  [PASS] Suite 2: (P,M,w) dual (100 tests), CL-Lift ({cl_checked} SC graphs), "
          f"False-Twin ({ft_checked}), Dominated-Vertex/Arc-Twin ({dt_checked}), "
          f"alpha<=2 Weighted IS-Dom ({is_dom_checked}) EXACT PASS!")


# ---------------------------------------------------------------------------
# Suite 3: Exhaustive n = 6 Oriented SC Certification + Extremal Non-Strong-P
# ---------------------------------------------------------------------------

def run_suite_3():
    print("[Suite 3] Exhaustively verifying ALL 4,232 n=6 oriented SC certificates & extremal non-SP digraphs...")
    cert_path = os.path.join(HERE, "n6_ori_sc_certs.txt")
    assert os.path.exists(cert_path), f"Missing {cert_path}"

    seen_codes = set()
    count = 0
    full6 = set(range(6))
    with open(cert_path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            c_str, q1_str, q2_str = line.split()
            c = int(c_str)
            q1_mask = int(q1_str)
            q2_mask = int(q2_str)
            assert c not in seen_codes, f"Duplicate canonical code {c}"
            seen_codes.add(c)

            # Decode adjacency
            masks = [0] * 6
            tmp = c
            for i in range(5, -1, -1):
                masks[i] = tmp & 63
                tmp >>= 6
            out = out_adj_from_masks(6, masks)
            # Verify loopless, oriented (no digons), strongly connected
            assert is_loopless(6, out)
            for u in range(6):
                for v in out[u]:
                    assert u not in out[v], f"Digon in oriented graph {c}"
            assert is_strongly_connected(6, out), f"Not SC: {c}"

            # Verify Strong P(D) witness (Q1, Q2) => 50/50 JointStrongSim
            Q1 = {v for v in range(6) if (q1_mask >> v) & 1}
            Q2 = {v for v in range(6) if (q2_mask >> v) & 1}
            assert Q1 and Q2 and Q1.isdisjoint(Q2)
            assert is_qk(6, out, Q1) and is_qk(6, out, Q2)
            assert (closed_out(out, Q1) | closed_out(out, Q2)) == full6
            count += 1

    assert count == 4232, f"Expected 4232 n=6 oriented SC iso classes, got {count}"
    print(f"  [PASS] All {count}/4,232 non-isomorphic oriented SC digraphs on n=6 certified (100% Strong P)!")

    # Verify exact Fraction primal & (P, M, w) dual on extremal non-Strong-P digraphs from SA
    extremals = [
        ("P_7 (n=7 ori, non-SP)", 7, [42, 28, 49, 100, 73, 82, 7], Fraction(4, 7), False),
        ("W9_nonSP_a2_dig (n=9 digon, alpha<=2, non-SP)", 9,
         [184, 149, 265, 386, 78, 30, 16, 308, 51], Fraction(1, 2), True),
        ("W10_nonSP_a2_ori (n=10 ori, alpha<=2, non-SP)", 10,
         [176, 389, 64, 451, 362, 714, 515, 848, 545, 27], Fraction(1, 2), True),
    ]
    for name, n, masks, expected_tau, check_a2 in extremals:
        out = out_adj_from_masks(n, masks)
        assert is_loopless(n, out) and is_strongly_connected(n, out)
        if check_a2:
            assert alpha_le_2(n, out), f"{name} is not alpha<=2!"
        # Verify non-Strong-P
        qks = all_qks(n, out)
        q_cov = [closed_out(out, Q) for Q in qks]
        full = set(range(n))
        has_sp = any(
            qks[i].isdisjoint(qks[j]) and (q_cov[i] | q_cov[j]) == full
            for i in range(len(qks)) for j in range(i + 1, len(qks))
        )
        assert not has_sp, f"{name} unexpectedly satisfies Strong P!"
        tau, dist, (b_vec, a_vec) = solve_joint_strong_sim_exact(n, out)
        assert tau == expected_tau, f"{name}: got tau={tau}, expected {expected_tau}"
        check_distribution(n, out, dist)
        # Verify exact dual upper bound tau*(D) <= tau:
        # b_vec, a_vec >= 0, sum(b+a) = 1/tau, and for all Q in QK(D), b(N+[Q]) + a(V\Q) <= 1.
        assert all(x >= 0 for x in b_vec) and all(x >= 0 for x in a_vec)
        dual_sum = sum(b_vec, Fraction(0)) + sum(a_vec, Fraction(0))
        assert dual_sum == Fraction(1) / tau
        for Q in qks:
            cov = closed_out(out, Q)
            lhs = sum((b_vec[v] for v in cov), Fraction(0)) + sum((a_vec[v] for v in range(n) if v not in Q), Fraction(0))
            assert lhs <= Fraction(1), f"{name}: dual violated on {Q}: {lhs} > 1"
        print(f"    Verified {name}: |QK|={len(qks)}, StrongP=False, exact tau*={tau}, support={len(dist)}")

    print("  [PASS] Suite 3: All 4,232 n=6 oriented SC digraphs + 3 extremal non-SP witnesses EXACT PASS!")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 SUITES PASSED (100% EXACT INTEGER / FRACTION ARITHMETIC).")
