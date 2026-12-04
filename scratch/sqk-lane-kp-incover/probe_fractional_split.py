#!/usr/bin/env python3
"""
Probe whether Fractional Max-Weight-IS Split holds:
Given an undirected graph G (underlying graph of D), a max-w-weight IS Q,
and a distribution mu over ISs F_1..F_m with Pr[q in F] <= 1/2 for all q in Q,
can E_{F~mu}[w(F)] EVER exceed 1/2?
"""

import random

def simplex_max(c, A_ub, b_ub):
    """
    Maximize c^T x subject to A_ub x <= b_ub, x >= 0, assuming b_ub >= 0.
    Returns (opt_val, x).
    """
    m = len(b_ub)
    n = len(c)
    # Tableau: m+1 rows, n+m+1 cols
    T = [[0.0] * (n + m + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            T[i][j] = A_ub[i][j]
        T[i][n + i] = 1.0
        T[i][n + m] = b_ub[i]
    for j in range(n):
        T[m][j] = -c[j]
    basis = [n + i for i in range(m)]
    eps = 1e-11
    for _ in range(5000):
        # Bland's rule
        enter = -1
        for j in range(n + m):
            if T[m][j] < -eps:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = float("inf")
        for i in range(m):
            if T[i][enter] > eps:
                r = T[i][n + m] / T[i][enter]
                if r < best_ratio - eps or (abs(r - best_ratio) <= eps and basis[i] < basis[leave]):
                    best_ratio = r
                    leave = i
        if leave == -1:
            return float("inf"), None
        piv = T[leave][enter]
        row_l = T[leave]
        for j in range(n + m + 1):
            row_l[j] /= piv
        for i in range(m + 1):
            if i != leave and abs(T[i][enter]) > 1e-15:
                fac = T[i][enter]
                row_i = T[i]
                for j in range(n + m + 1):
                    row_i[j] -= fac * row_l[j]
        basis[leave] = enter
    x = [0.0] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][n + m]
    return T[m][n + m], x


def all_independent_sets_undir(n, adj):
    res = []
    def bt(idx, mask):
        if idx == n:
            res.append(mask)
            return
        bt(idx + 1, mask)
        if not (adj[idx] & mask):
            bt(idx + 1, mask | (1 << idx))
    bt(0, 0)
    return res


def test_fractional_split_counterexample():
    rng = random.Random(2026)
    best_val = 0.0
    best_example = None
    tested = 0
    for trial in range(400):
        n = rng.randint(5, 8)
        q_sz = rng.randint(2, n - 2)
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if u < q_sz and v < q_sz:
                    continue
                if rng.random() < rng.uniform(0.25, 0.75):
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
        isets = all_independent_sets_undir(n, adj)
        w = [rng.uniform(0.1, 1.0) for _ in range(n)]
        s = sum(w)
        w = [x / s for x in w]
        for _ in range(15):
            max_is_w = max(sum(w[v] for v in range(n) if (I >> v) & 1) for I in isets)
            wQ = sum(w[v] for v in range(q_sz))
            if wQ >= max_is_w - 1e-12:
                break
            for v in range(q_sz):
                w[v] *= 1.3
            s = sum(w)
            w = [x / s for x in w]
        max_is_w = max(sum(w[v] for v in range(n) if (I >> v) & 1) for I in isets)
        wQ = sum(w[v] for v in range(q_sz))
        if wQ < max_is_w - 1e-9:
            continue
        tested += 1
        m = len(isets)
        # Note: since empty IS has weight 0, sum mu_I <= 1 is equivalent to sum mu_I = 1
        c = [sum(w[v] for v in range(n) if (I >> v) & 1) for I in isets]
        A_ub = [[1.0 if ((I >> q) & 1) else 0.0 for I in isets] for q in range(q_sz)]
        A_ub.append([1.0] * m)
        b_ub = [0.5] * q_sz + [1.0]
        val, x = simplex_max(c, A_ub, b_ub)
        if val > best_val:
            best_val = val
            supp = [(isets[i], x[i]) for i in range(m) if x[i] > 1e-6]
            best_example = (n, q_sz, adj, w, wQ, val, supp)
    print(f"Tested {tested} trials. Best E[w(F)] with Pr[q in F] <= 1/2 for all q in Q: {best_val:.6f}")
    if best_example and best_val > 0.5 + 1e-6:
        n, q_sz, adj, w, wQ, val, supp = best_example
        print(f"COUNTEREXAMPLE FOUND! n={n}, |Q|={q_sz}, w(Q)={wQ:.4f}, E[w(F)]={val:.6f}")
        print("  w =", [round(x, 4) for x in w])
        edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
        print("  edges =", edges)
        for I, p in supp:
            verts = [v for v in range(n) if (I >> v) & 1]
            print(f"  p={p:.4f}, I={verts}, w(I)={sum(w[v] for v in verts):.4f}")
    else:
        print(f"NO COUNTEREXAMPLE FOUND in {tested} trials (max <= 0.5)!")


if __name__ == "__main__":
    test_fractional_split_counterexample()
