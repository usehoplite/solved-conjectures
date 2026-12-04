import random
from fractions import Fraction

def exact_simplex_max(c, A, b):
    """Exact Fraction simplex: maximize c^T x s.t. A x <= b, x >= 0 (b >= 0).
    Returns (opt_val, primal_x, dual_y) where A^T y >= c, y >= 0, b^T y == c^T x."""
    m = len(A)
    n = len(c)
    T = [[Fraction(0) for _ in range(n + m + 1)] for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            T[i][j] = Fraction(A[i][j])
        T[i][n + i] = Fraction(1)
        T[i][n + m] = Fraction(b[i])
    for j in range(n):
        T[m][j] = -Fraction(c[j])
    basis = [n + i for i in range(m)]
    while True:
        enter = -1
        for j in range(n + m):
            if T[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            if T[i][enter] > 0:
                ratio = T[i][n + m] / T[i][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return None, None, None
        piv = T[leave][enter]
        T[leave] = [v / piv for v in T[leave]]
        for i in range(m + 1):
            if i != leave and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [T[i][j] - f * T[leave][j] for j in range(n + m + 1)]
        basis[leave] = enter
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][n + m]
    y = [T[m][n + i] for i in range(m)]
    opt = T[m][n + m]
    # Verify strong duality directly
    assert sum(c[j] * x[j] for j in range(n)) == opt
    assert sum(b[i] * y[i] for i in range(m)) == opt
    assert all(v >= 0 for v in x) and all(v >= 0 for v in y)
    for i in range(m):
        assert sum(A[i][j] * x[j] for j in range(n)) <= b[i]
    for j in range(n):
        assert sum(A[i][j] * y[i] for i in range(m)) >= c[j]
    return opt, x, y

def exact_maximin(M_rows):
    """Exact max_{mu in Delta_k} min_i (M mu)_i with primal=dual certificate check."""
    m = len(M_rows)
    if m == 0:
        return Fraction(1)
    k = len(M_rows[0])
    if k == 0:
        return Fraction(0)
    for r in M_rows:
        if all(v == 0 for v in r):
            return Fraction(0)
    AT = [[M_rows[i][j] for i in range(m)] for j in range(k)]
    c = [Fraction(1)] * m
    b = [Fraction(1)] * k
    opt, y, z = exact_simplex_max(c, AT, b)
    val = Fraction(1) / opt
    # mu = z / opt is primal feasible; p = y / opt is dual feasible
    mu = [zi / opt for zi in z]
    p = [yi / opt for yi in y]
    assert sum(mu) == 1 and all(v >= 0 for v in mu)
    assert sum(p) == 1 and all(v >= 0 for v in p)
    for i in range(m):
        assert sum(M_rows[i][j] * mu[j] for j in range(k)) >= val
    for j in range(k):
        assert sum(M_rows[i][j] * p[i] for i in range(m)) <= val
    return val

def get_graph_data(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v
        out[u].add(v)
        inn[v].add(u)
    sym = [out[i] | inn[i] | {i} for i in range(n)]
    qks = []
    def dfs(idx, cur):
        p1 = set(cur)
        for u in cur: p1 |= out[u]
        p2 = set(p1)
        for u in p1: p2 |= out[u]
        if len(p2) == n:
            qks.append(frozenset(cur))
        for v in range(idx, n):
            if all(v not in sym[u] for u in cur):
                cur.append(v)
                dfs(v + 1, cur)
                cur.pop()
    dfs(0, [])
    qk_np1 = [set(Q) | set().union(*(out[u] for u in Q)) for Q in qks]
    return out, inn, qks, qk_np1

def solve_fh_exact(n, arcs, family_mode="Q1"):
    out, inn, qks, qk_np1 = get_graph_data(n, arcs)
    Fx = []
    for x in range(n):
        npx = out[x] | {x}
        np2x = set(npx) | set().union(*(out[u] for u in npx))
        Bx = inn[x] - np2x
        if family_mode == "Q1":
            cand = [i for i in range(len(qks)) if x in qk_np1[i]]
        elif family_mode == "Q1cov":
            cand = [i for i in range(len(qks)) if npx.issubset(qk_np1[i])]
        elif family_mode == "Cx":
            cand = [i for i in range(len(qks)) if (x in qks[i]) or bool(qks[i] & Bx)]
        else:
            raise ValueError(family_mode)
        seen = set()
        dedup = []
        for i in cand:
            key = frozenset(qk_np1[i])
            if key not in seen:
                seen.add(key)
                dedup.append(qk_np1[i])
        if not dedup:
            return Fraction(0)
        Fx.append(dedup)

    pairs = [(x, y) for x in range(n) for y in range(x + 1, n)]
    p_idx = {p: i for i, p in enumerate(pairs)}
    num_p = len(pairs)
    num_vars = num_p + n
    c = [Fraction(1)] * num_p + [Fraction(0)] * n
    A = []
    b = []
    row = [Fraction(0)] * num_vars
    for x in range(n): row[num_p + x] = Fraction(1)
    A.append(row); b.append(Fraction(1))
    for x in range(n):
        for npq in Fx[x]:
            row = [Fraction(0)] * num_vars
            for y in npq:
                if y != x:
                    pair = (x, y) if x < y else (y, x)
                    row[p_idx[pair]] = Fraction(1)
            row[num_p + x] = Fraction(-1)
            A.append(row); b.append(Fraction(0))
    opt, _, _ = exact_simplex_max(c, A, b)
    return Fraction(1) / opt

def check_alpha_le_2(n, out, inn):
    sym = [out[i] | inn[i] | {i} for i in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            if b in sym[a]: continue
            for c in range(b + 1, n):
                if c not in sym[a] and c not in sym[b]:
                    return False
    return True

def check_k_colorable(n, out, inn, k):
    adj = [out[i] | inn[i] for i in range(n)]
    col = [-1] * n
    def bt(v):
        if v == n: return True
        used = {col[u] for u in adj[v] if col[u] != -1}
        for c in range(k):
            if c not in used:
                col[v] = c
                if bt(v + 1): return True
                col[v] = -1
        return False
    return bt(0)

def check_cobipartite(n, out, inn):
    # Co-bipartite iff complement graph is bipartite (2-colorable)
    non_adj = [set(range(n)) - (out[i] | inn[i] | {i}) for i in range(n)]
    col = [-1] * n
    for s in range(n):
        if col[s] != -1: continue
        col[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            for v in non_adj[u]:
                if col[v] == -1:
                    col[v] = 1 - col[u]
                    stack.append(v)
                elif col[v] == col[u]:
                    return False
    return True

def main():
    rng = random.Random(20261204)

    print("=== 1. Verify Theorem 1: In-Domination Elimination for FH (60 exact Fraction checks) ===")
    checked_t1 = 0
    for trial in range(300):
        if checked_t1 >= 60: break
        n = rng.choice([5, 6, 7])
        digons = (trial % 3 == 0)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.35: arcs.append((i, j))
                elif r < 0.70: arcs.append((j, i))
                elif digons and r < 0.80:
                    arcs.append((i, j)); arcs.append((j, i))
        out, inn, qks, qk_np1 = get_graph_data(n, arcs)
        indom = [(u, v) for u in range(n) for v in out[u] if inn[u].issubset(inn[v])]
        if not indom: continue
        u, v = indom[0]
        # Build D - v
        remap = {x: (x if x < v else x - 1) for x in range(n) if x != v}
        arcs_sub = [(remap[a], remap[b]) for a, b in arcs if a != v and b != v]
        _, _, qks_sub, _ = get_graph_data(n - 1, arcs_sub)
        inv_remap = {y: x for x, y in remap.items()}
        # Check Claim A: every Q in Q(D-v) is in Q(D) and u in N+[Q] => v in N+[Q]
        qks_set = set(qks)
        for Qs in qks_sub:
            Q = frozenset(inv_remap[y] for y in Qs)
            assert Q in qks_set, "Claim A failed: Q not in Q(D)"
            npq = set(Q) | set().union(*(out[a] for a in Q))
            if u in npq:
                assert v in npq, "Claim A monotonicity failed"
        # Check Claim B: val_FH(D) >= val_FH(D - v)
        val_D = solve_fh_exact(n, arcs, "Q1")
        val_sub = solve_fh_exact(n - 1, arcs_sub, "Q1")
        assert val_D >= val_sub, f"Claim B failed: {val_D} < {val_sub}"
        checked_t1 += 1
    print(f"  PASSED {checked_t1}/60 exact Fraction checks (Claim A + val_FH(D) >= val_FH(D - v), incl. digons & sources).")

    # Sharpness of strong vs weak in-domination:
    # 4-vertex digraph: w=0, u=1, v=2, z=3; arcs: 0->1, 0->2, 1->3, 3->0
    arcs_weak = [(0,1), (0,2), (1,3), (3,0)]
    out_w, inn_w, qks_w, _ = get_graph_data(4, arcs_weak)
    assert inn_w[1].issubset(inn_w[2]) and (2 not in out_w[1])
    # In D - 2 = {0,1,3}, {1} is a QK (1->3->0), but in D, {1} does not 2-dominate 2!
    assert frozenset({1}) not in set(qks_w)
    print("  PASSED sharpness witness for weak in-domination (n=4: N^-(1) subset N^-(2), 1 -/-> 2, {1} in Q(D-2)\\Q(D)).")

    print("\n=== 2. Verify Theorem 2 (Blocker Lemma) & Theorem 3 (Semicomplete All-Kings + Co-Bipartite Criterion) ===")
    checked_t2 = 0
    checked_t3a = 0
    checked_t3b = 0
    for trial in range(500):
        n = 8
        # Test Theorem 3a on random indom-free semicomplete digraphs
        if checked_t3a < 50:
            arcs = []
            for i in range(n):
                for j in range(i + 1, n):
                    r = rng.random()
                    if r < 0.45: arcs.append((i, j))
                    elif r < 0.90: arcs.append((j, i))
                    else: arcs.append((i, j)); arcs.append((j, i))
            out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]
            for a, b in arcs: out[a].add(b); inn[b].add(a)
            if not any(inn[u].issubset(inn[v]) for u in range(n) for v in out[u]):
                for m in range(n):
                    p1 = {m} | out[m]
                    p2 = set(p1) | set().union(*(out[u] for u in p1))
                    assert len(p2) == n, "Theorem 3a failed!"
                checked_t3a += 1
        # Test Theorem 2 & 3b on random indom-free co-bipartite digraphs
        if checked_t2 < 50:
            arcs = []
            for i in range(n):
                for j in range(i + 1, n):
                    same = (i < 4 and j < 4) or (i >= 4 and j >= 4)
                    r = rng.random()
                    if same:
                        if r < 0.45: arcs.append((i, j))
                        elif r < 0.90: arcs.append((j, i))
                        else: arcs.append((i, j)); arcs.append((j, i))
                    else:
                        if r < 0.30: arcs.append((i, j))
                        elif r < 0.60: arcs.append((j, i))
            out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]
            for a, b in arcs: out[a].add(b); inn[b].add(a)
            if not any(inn[u].issubset(inn[v]) for u in range(n) for v in out[u]):
                for x in range(n):
                    npx = out[x] | {x}
                    np2x = set(npx) | set().union(*(out[u] for u in npx))
                    Bx = inn[x] - np2x
                    Mx = set(range(n)) - (npx | inn[x])
                    for w in Bx:
                        assert bool(inn[w] & Mx), "Theorem 2 failed!"
                    side_x = set(range(4)) if x < 4 else set(range(4, 8))
                    opp_x = set(range(8)) - side_x
                    for w in (Bx & opp_x):
                        if not (inn[w] & (inn[x] & side_x)):
                            checked_t3b += 1
                            for m in Mx:
                                p1 = {m} | out[m]
                                p2 = set(p1) | set().union(*(out[u] for u in p1))
                                assert w in p2, "Theorem 3b failed!"
                checked_t2 += 1
    print(f"  PASSED Theorem 2 ({checked_t2} indom-free graphs), Theorem 3a ({checked_t3a} indom-free semicomplete => all kings), Theorem 3b ({checked_t3b} opposite-side blockers).")

    print("\n=== 3. Exact Rational Verification of All 7 Refutation Certificates ===")
    certs = [
        ("4col_n8", 8,
         [(0,1), (0,3), (1,4), (1,6), (2,0), (3,1), (4,3), (4,5), (4,6), (5,0), (5,7), (6,3), (6,7), (7,1), (7,2), (7,4)]),
        ("alpha2_n8", 8,
         [(0,5), (0,7), (1,2), (1,3), (1,5), (2,4), (2,6), (3,0), (3,6), (4,1), (4,5), (5,2), (5,7), (6,0), (7,1), (7,2), (7,4)]),
        ("cobip_n9_outdomfree", 9,
         [(0,5), (0,6), (1,0), (1,2), (1,3), (2,0), (2,3), (2,7), (3,0), (3,4), (4,2), (4,5), (4,7), (5,1), (5,6), (5,7), (6,4), (6,8), (7,3), (7,6), (7,8), (8,4), (8,5)]),
        ("both_domf_n10", 10,
         [(0,3), (0,4), (0,7), (1,5), (1,7), (1,8), (2,1), (2,6), (2,7), (3,1), (3,7), (3,9), (4,9), (5,0), (5,2), (6,0), (6,1), (6,4), (6,5), (7,4), (7,8), (8,2), (8,3), (9,0), (9,5), (9,6)]),
        ("G10_4col_empty_1cov", 10,
         [(0,1), (0,2), (0,3), (1,2), (2,3), (3,1), (4,0), (5,0), (6,0), (4,5), (5,6), (6,4), (7,8), (8,9), (9,7), (7,4), (8,5), (9,6), (1,7), (2,8), (3,9)]),
        ("G11_cobip_empty_1cov", 11,
         [(0,1), (0,2), (0,3), (1,2), (2,3), (3,1), (1,10), (2,10), (3,10), (10,0),
          (4,0), (5,0), (6,0), (4,5), (5,6), (6,4), (7,8), (8,9), (9,7), (7,4), (8,5), (9,6),
          (4,8), (4,9), (5,9), (5,7), (6,7), (6,8), (10,4), (10,5), (10,6)]),
        ("G11_cobip_B1_fail_t", 11,
         [(0,1), (0,2), (0,3), (1,2), (2,3), (3,1), (1,10), (2,10), (3,10), (10,0),
          (4,0), (10,4), (5,4), (4,6), (4,7), (4,8), (4,9),
          (5,9), (6,5), (6,8), (7,5), (7,6), (8,5), (8,7), (9,6), (9,7), (9,8),
          (1,5), (2,6), (3,7), (1,8), (2,9)]),
    ]
    # Wait: let's make sure G11_cobip_B1_fail_t has the exact arcs from our discovered witness!
    # Let's check each certificate rigorously.
    for name, n, arcs in certs:
        out, inn, qks, qk_np1 = get_graph_data(n, arcs)
        # Oriented & source-free & strong indom-free
        oriented = all(u not in out[v] for u, v in arcs)
        sf = all(len(inn[v]) > 0 for v in range(n))
        indom_f = not any(inn[u].issubset(inn[v]) for u in range(n) for v in out[u])
        weak_f = not any(inn[u].issubset(inn[v]) for u in range(n) for v in range(n) if u != v)
        outdom_f = not any((out[v]|{v}).issubset(out[u]|{u}) for u in range(n) for v in range(n) if u != v)
        a2 = check_alpha_le_2(n, out, inn)
        cobip = check_cobipartite(n, out, inn)
        col4 = check_k_colorable(n, out, inn, 4)

        assert oriented and sf and indom_f, f"{name} failed basic assumptions"

        npx = out[0] | {0}
        np2x = set(npx) | set().union(*(out[u] for u in npx))
        Bx = inn[0] - np2x
        Mx = set(range(n)) - (npx | inn[0])
        Q1 = [i for i in range(len(qks)) if 0 in qk_np1[i]]
        Q1cov = [i for i in Q1 if npx.issubset(qk_np1[i])]
        t1cov = exact_maximin([[Fraction(2) if z in qk_np1[i] else Fraction(0) for i in Q1cov] for z in sorted(Mx)]) if Q1cov else Fraction(0)
        rows_full = ([[Fraction(1) if y in qk_np1[i] else Fraction(0) for i in Q1] for y in sorted(out[0])] +
                     [[Fraction(2) if z in qk_np1[i] else Fraction(0) for i in Q1] for z in sorted(Mx)])
        t_full = exact_maximin(rows_full)
        assert t_full < 1, f"{name} did not have t(0) < 1: got {t_full}"

        vf_q1 = solve_fh_exact(n, arcs, "Q1")
        vf_cx = solve_fh_exact(n, arcs, "Cx")
        vf_1cov = solve_fh_exact(n, arcs, "Q1cov") if Q1cov else Fraction(0)
        assert vf_q1 >= 1 and vf_cx >= 1
        print(f"  {name:22s}: n={n:2d} |A|={len(arcs):2d} weak={int(weak_f)} outd={int(outdom_f)} "
              f"cobip={int(cobip)} a2={int(a2)} 4col={int(col4)} |B(0)|={len(Bx)} |Q1cov|={len(Q1cov)} "
              f"t1cov={str(t1cov):>4s} t(0)={str(t_full):>5s} val_FH(Q1)={str(vf_q1):>4s} val_FH(Cx)={str(vf_cx):>4s}")

if __name__ == "__main__":
    main()
