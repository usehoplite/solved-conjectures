#!/usr/bin/env python3
"""Exact rational (Fraction) verification and LP solver for Chvatal-Lovasz Lifted Expectation."""

from fractions import Fraction
from typing import List, Tuple, Dict, Optional


def popcount(x: int) -> int:
    return x.bit_count()


def enumerate_qks(n: int, adj: List[int]) -> List[int]:
    """Enumerate all quasi-kernels of digraph on 0..n-1 with out-neighborhood bitmasks adj."""
    if n == 0:
        return [0]
    full = (1 << n) - 1
    out1 = [adj[v] | (1 << v) for v in range(n)]
    out2 = [0] * n
    for v in range(n):
        m = out1[v]
        a = adj[v]
        while a:
            lb = a & -a
            u = lb.bit_length() - 1
            m |= out1[u]
            a ^= lb
        out2[v] = m

    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)

    qks = []

    def dfs(v: int, cur: int, forbidden: int, dom2: int):
        if dom2 == full:
            qks.append(cur)
            return
        if v == n:
            return
        rem_cov = dom2
        rem = (~forbidden) & (((1 << n) - 1) ^ ((1 << v) - 1))
        tmp = rem
        while tmp:
            lb = tmp & -tmp
            u = lb.bit_length() - 1
            rem_cov |= out2[u]
            tmp ^= lb
        if rem_cov != full:
            return
        if not ((forbidden >> v) & 1):
            dfs(v + 1, cur | (1 << v), forbidden | undir[v] | (1 << v), dom2 | out2[v])
        dfs(v + 1, cur, forbidden, dom2)

    dfs(0, 0, 0, 0)
    return qks


def induced_subgraph(n: int, adj: List[int], keep_mask: int) -> Tuple[int, List[int], List[int]]:
    verts = [v for v in range(n) if (keep_mask >> v) & 1]
    k = len(verts)
    pos = {v: i for i, v in enumerate(verts)}
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        m = adj[u] & keep_mask
        sm = 0
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            sm |= (1 << pos[v])
            m ^= lb
        sub_adj[i] = sm
    return k, sub_adj, verts


def closed_out_mask(adj: List[int], qmask: int) -> int:
    m = qmask
    t = qmask
    while t:
        lb = t & -t
        u = lb.bit_length() - 1
        m |= adj[u]
        t ^= lb
    return m


def is_source_free(n: int, adj: List[int]) -> bool:
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True


def is_indom_free(n: int, adj: List[int]) -> bool:
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_mask[v] |= (1 << u)
    for u in range(n):
        for v in range(n):
            if u != v and ((adj[u] >> v) & 1):
                if (in_mask[u] & ~in_mask[v]) == 0:
                    return False
    return True


def independence_number(n: int, adj: List[int]) -> int:
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    best = 0

    def dfs(sz: int, avail: int):
        nonlocal best
        if sz + popcount(avail) <= best:
            return
        if avail == 0:
            if sz > best:
                best = sz
            return
        lb = avail & -avail
        u = lb.bit_length() - 1
        dfs(sz + 1, avail & ~undir[u] & ~lb)
        dfs(sz, avail & ~lb)

    dfs(0, (1 << n) - 1)
    return best


def exact_simplex_min(c: List[Fraction], A_ge: List[List[Fraction]], b_ge: List[Fraction],
                      A_eq: List[List[Fraction]], b_eq: List[Fraction]) -> Tuple[Optional[Fraction], Optional[List[Fraction]]]:
    n_vars = len(c)
    n_ge = len(A_ge)
    n_eq = len(A_eq)
    total_orig = n_vars + n_ge

    rows = []
    rhs = []
    for i in range(n_ge):
        row = [Fraction(v) for v in A_ge[i]] + [Fraction(0)] * n_ge
        row[n_vars + i] = Fraction(-1)
        b_i = Fraction(b_ge[i])
        if b_i < 0:
            row = [-v for v in row]
            b_i = -b_i
        rows.append(row)
        rhs.append(b_i)

    for i in range(n_eq):
        row = [Fraction(v) for v in A_eq[i]] + [Fraction(0)] * n_ge
        b_i = Fraction(b_eq[i])
        if b_i < 0:
            row = [-v for v in row]
            b_i = -b_i
        rows.append(row)
        rhs.append(b_i)

    m = len(rows)
    if m == 0:
        if any(v < 0 for v in c):
            return None, None
        return Fraction(0), [Fraction(0)] * n_vars

    n_tot = total_orig + m
    tab = []
    for i in range(m):
        r = rows[i] + [Fraction(0)] * m + [rhs[i]]
        r[total_orig + i] = Fraction(1)
        tab.append(r)

    basis = [total_orig + i for i in range(m)]
    obj = [Fraction(0)] * (n_tot + 1)
    for i in range(m):
        for j in range(n_tot + 1):
            obj[j] -= tab[i][j]
    for i in range(m):
        obj[total_orig + i] = Fraction(0)

    def pivot(tab, obj, basis, pr, pc):
        pv = tab[pr][pc]
        row_p = tab[pr]
        if pv != 1:
            row_p = [v / pv for v in row_p]
            tab[pr] = row_p
        for i in range(len(tab)):
            if i == pr:
                continue
            f = tab[i][pc]
            if f != 0:
                ri = tab[i]
                for j in range(len(ri)):
                    if row_p[j] != 0:
                        ri[j] -= f * row_p[j]
        f = obj[pc]
        if f != 0:
            for j in range(len(obj)):
                if row_p[j] != 0:
                    obj[j] -= f * row_p[j]
        basis[pr] = pc

    def run_simplex(tab, obj, basis, active_cols):
        m_r = len(tab)
        while True:
            pc = -1
            for j in range(active_cols):
                if obj[j] < 0:
                    pc = j
                    break
            if pc == -1:
                return True
            pr = -1
            best_ratio = None
            for i in range(m_r):
                a = tab[i][pc]
                if a > 0:
                    ratio = tab[i][-1] / a
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pr]):
                        best_ratio = ratio
                        pr = i
            if pr == -1:
                return False
            pivot(tab, obj, basis, pr, pc)

    run_simplex(tab, obj, basis, n_tot)
    if -obj[-1] > 0:
        return None, None

    for i in range(m):
        if basis[i] >= total_orig:
            pc = -1
            for j in range(total_orig):
                if tab[i][j] != 0:
                    pc = j
                    break
            if pc != -1:
                pivot(tab, obj, basis, i, pc)

    new_tab = []
    new_basis = []
    for i in range(m):
        if basis[i] >= total_orig:
            continue
        new_tab.append(tab[i][:total_orig] + [tab[i][-1]])
        new_basis.append(basis[i])
    tab = new_tab
    basis = new_basis
    m2 = len(tab)

    c_full = [Fraction(v) for v in c] + [Fraction(0)] * n_ge
    obj2 = c_full + [Fraction(0)]
    for i in range(m2):
        cb = c_full[basis[i]]
        if cb != 0:
            ri = tab[i]
            for j in range(total_orig + 1):
                if ri[j] != 0:
                    obj2[j] -= cb * ri[j]

    ok = run_simplex(tab, obj2, basis, total_orig)
    if not ok:
        return None, None

    x = [Fraction(0)] * total_orig
    for i in range(m2):
        x[basis[i]] = tab[i][-1]
    opt_val = -obj2[-1]
    return opt_val, x[:n_vars]


def cl_lift_exact_analysis(n: int, adj: List[int], w: Optional[List[Fraction]] = None) -> Dict:
    full = (1 << n) - 1
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_mask[v] |= (1 << u)

    p_star = []
    E_min = []
    E_max = []
    D_min = []
    D_max = []

    for x in range(n):
        hx_mask = full & ~(adj[x] | (1 << x))
        k, sub_adj, orig_verts = induced_subgraph(n, adj, hx_mask)
        if k == 0:
            p_star.append(Fraction(0))
            if w is not None:
                cov = adj[x] | (1 << x)
                val = sum(w[v] for v in range(n) if (cov >> v) & 1)
                E_min.append(val)
                E_max.append(val)
                D_min.append(val)
                D_max.append(val)
            continue

        sub_qks = enumerate_qks(k, sub_adj)
        m_q = len(sub_qks)
        hits_in = []
        lift_cov_masks = []
        sub_cov_masks = []
        for sq in sub_qks:
            oq = 0
            for i in range(k):
                if (sq >> i) & 1:
                    oq |= (1 << orig_verts[i])
            hit = 1 if (oq & in_mask[x]) != 0 else 0
            hits_in.append(hit)
            lifted = oq if hit else (oq | (1 << x))
            lift_cov_masks.append(closed_out_mask(adj, lifted))
            sub_cov_masks.append(closed_out_mask(sub_adj, sq))

        A_ge = []
        b_ge = []
        for i in range(k):
            row = [Fraction(1) if ((sub_cov_masks[q] >> i) & 1) else Fraction(0) for q in range(m_q)]
            A_ge.append(row)
            b_ge.append(Fraction(1, 2))
        A_eq = [[Fraction(1)] * m_q]
        b_eq = [Fraction(1)]

        c_p = [Fraction(h) for h in hits_in]
        val_p, _ = exact_simplex_min(c_p, A_ge, b_ge, A_eq, b_eq)
        p_star.append(val_p)

        if w is not None:
            lift_vals = [sum(w[v] for v in range(n) if (cm >> v) & 1) for cm in lift_cov_masks]
            val_emin, _ = exact_simplex_min(lift_vals, A_ge, b_ge, A_eq, b_eq)
            val_emax_neg, _ = exact_simplex_min([-v for v in lift_vals], A_ge, b_ge, A_eq, b_eq)
            E_min.append(val_emin)
            E_max.append(-val_emax_neg if val_emax_neg is not None else None)

            w_hx = sum(w[v] for v in orig_verts)
            det_vals = []
            for q in range(m_q):
                sub_w = sum(w[orig_verts[i]] for i in range(k) if (sub_cov_masks[q] >> i) & 1)
                if 2 * sub_w >= w_hx:
                    det_vals.append(lift_vals[q])
            D_min.append(min(det_vals) if det_vals else None)
            D_max.append(max(det_vals) if det_vals else None)

    res = {"p_star": p_star, "min_p_star": min(p_star)}
    if w is not None:
        res["E_min"] = E_min
        res["E_max"] = E_max
        res["D_min"] = D_min
        res["D_max"] = D_max
        res["CL_Avg_Emin"] = sum(w[x] * E_min[x] for x in range(n))
        res["CL_Max_Emin"] = max(E_min)
        res["CL_Avg_Emax"] = sum(w[x] * E_max[x] for x in range(n))
        res["CL_Max_Emax"] = max(E_max)
        res["CL_Avg_Dmin"] = sum(w[x] * D_min[x] for x in range(n))
        res["CL_Max_Dmin"] = max(D_min)
        res["CL_Avg_Dmax"] = sum(w[x] * D_max[x] for x in range(n))
        res["CL_Max_Dmax"] = max(D_max)
    return res
