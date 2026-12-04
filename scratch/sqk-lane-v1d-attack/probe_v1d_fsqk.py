from fractions import Fraction
import random

def all_qks(n, out):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        indep = True
        n1 = mask
        m = mask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            if out[u] & mask:
                indep = False
                break
            n1 |= out[u]
        if not indep:
            continue
        n2 = n1
        m1 = n1 & ~mask
        while m1:
            u = (m1 & -m1).bit_length() - 1
            m1 &= m1 - 1
            n2 |= out[u]
        if n2 == full:
            qks.append((mask, n1))
    return qks

def exact_v1d_fsqk(n, out, t):
    """
    Exact rational LP for min lambda s.t.
    sum_i p_i = 1, p_i >= 0, sum_{i: v in Q_i} p_i <= lambda for all v,
    where Q_i ranges over QKs with t in N^+[Q_i].
    We solve the dual: max sum_v w_v s.t. w_v >= 0, sum_v w_v = 1? No,
    min lambda <=> max { min_i sum_{v in Q_i} w_v : w >= 0, sum_v w_v = 1 }
    <=> max z s.t. z <= sum_{v in Q_i} w_v for all i, sum_v w_v = 1, w_v >= 0.
    Equivalently, primal: min sum_i x_i? No, min lambda:
    Let y_i = p_i / lambda >= 0. Then sum_{i: v in Q_i} y_i <= 1 for all v, and we MAXIMIZE sum_i y_i!
    Then lambda = 1 / max(sum_i y_i)!
    Standard simplex in exact Fraction for:
      max sum_j y_j
      s.t. A y <= 1, y >= 0
    where A_{v, j} = 1 if v in Q_j else 0!
    """
    qks = [mask for (mask, n1) in all_qks(n, out) if (n1 >> t) & 1]
    if not qks:
        return None
    m = len(qks)
    # Build simplex tableau: n constraints (rows 0..n-1), m + n vars (y_0..y_{m-1}, s_0..s_{n-1}), RHS col m+n
    # Row n is objective: -sum y_j = 0 (we want to maximize sum y_j, so minimize -sum y_j; enter col with most negative cost)
    cols = m + n + 1
    tab = [[Fraction(0)] * cols for _ in range(n + 1)]
    for v in range(n):
        for j, mask in enumerate(qks):
            if (mask >> v) & 1:
                tab[v][j] = Fraction(1)
        tab[v][m + v] = Fraction(1)
        tab[v][cols - 1] = Fraction(1)
    for j in range(m):
        tab[n][j] = Fraction(-1)

    basis = [m + v for v in range(n)]
    while True:
        # Bland's rule: first negative entry in objective row
        enter = -1
        for c in range(m + n):
            if tab[n][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(n):
            if tab[r][enter] > 0:
                ratio = tab[r][cols - 1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        for c in range(cols):
            tab[leave][c] /= piv
        for r in range(n + 1):
            if r == leave:
                continue
            f = tab[r][enter]
            if f != 0:
                for c in range(cols):
                    tab[r][c] -= f * tab[leave][c]
        basis[leave] = enter

    max_sum_y = tab[n][cols - 1]
    return Fraction(1, 1) / max_sum_y

def is_local_in_king(n, out, u):
    # N^-(u) subseteq N^{++}[u]
    n_in = 0
    for v in range(n):
        if (out[v] >> u) & 1:
            n_in |= (1 << v)
    n2 = (1 << u) | out[u]
    m = out[u]
    while m:
        w = (m & -m).bit_length() - 1
        m &= m - 1
        n2 |= out[w]
    return (n_in & ~n2) == 0

def is_unblocked(n, out):
    return all(is_local_in_king(n, out, u) for u in range(n))

def is_lik_covered(n, out):
    lik = [is_local_in_king(n, out, u) for u in range(n)]
    for v in range(n):
        if not any(lik[u] and ((out[u] >> v) & 1) for u in range(n)):
            return False
    return True

def is_source_free(n, out):
    for v in range(n):
        if not any((out[u] >> v) & 1 for u in range(n)):
            return False
    return True

# 1. Exhaustive n=3, 4 all source-free digraphs
for n in [3, 4]:
    choices = (1 << (n - 1)) - 1
    in_masks = []
    for v in range(n):
        ms = []
        for c in range(1, choices + 1):
            mask = 0
            bit = 0
            for u in range(n):
                if u == v: continue
                if (c >> bit) & 1: mask |= (1 << u)
                bit += 1
            ms.append(mask)
        in_masks.append(ms)
    total = 0
    fails_all = 0
    fails_unb = 0
    fails_lik = 0
    ex_all = None
    ex_unb = None
    ex_lik = None
    def rec(v, sel):
        global total, fails_all, fails_unb, fails_lik, ex_all, ex_unb, ex_lik
        if v == n:
            total += 1
            out = [0] * n
            for y in range(n):
                m = sel[y]
                while m:
                    x = (m & -m).bit_length() - 1
                    m &= m - 1
                    out[x] |= (1 << y)
            unb = is_unblocked(n, out)
            lik = is_lik_covered(n, out)
            for t in range(n):
                val = exact_v1d_fsqk(n, out, t)
                if val > Fraction(1, 2):
                    fails_all += 1
                    if ex_all is None: ex_all = (list(out), t, val)
                    if unb:
                        fails_unb += 1
                        if ex_unb is None: ex_unb = (list(out), t, val)
                    if lik:
                        fails_lik += 1
                        if ex_lik is None: ex_lik = (list(out), t, val)
            return
        for im in in_masks[v]:
            sel[v] = im
            rec(v + 1, sel)
    rec(0, [0] * n)
    print(f"Exhaustive n={n} ({total} sf): V1D-FSQK>1/2 pairs: all={fails_all}, unblocked={fails_unb}, lik_cov={fails_lik}")
    if ex_all: print("  ex_all:", ex_all)
    if ex_unb: print("  ex_unb:", ex_unb)
    if ex_lik: print("  ex_lik:", ex_lik)

# 2. Random sampling for n=5..8 (unblocked, lik-covered, general)
rng = random.Random(42)
for n in [5, 6, 7, 8]:
    cnt_unb = 0
    fail_unb = 0
    cnt_lik = 0
    fail_lik = 0
    ex_unb = None
    ex_lik = None
    for _ in range(3000):
        p = rng.uniform(0.25, 0.7)
        out = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    out[u] |= (1 << v)
        if not is_source_free(n, out):
            continue
        unb = is_unblocked(n, out)
        lik = is_lik_covered(n, out)
        if not unb and not lik:
            continue
        if unb: cnt_unb += 1
        if lik: cnt_lik += 1
        for t in range(n):
            val = exact_v1d_fsqk(n, out, t)
            if val > Fraction(1, 2):
                if unb:
                    fail_unb += 1
                    if ex_unb is None: ex_unb = (list(out), t, val)
                if lik:
                    fail_lik += 1
                    if ex_lik is None: ex_lik = (list(out), t, val)
    print(f"Random n={n}: unb={cnt_unb} (fails={fail_unb}), lik_cov={cnt_lik} (fails={fail_lik})")
    if ex_unb: print("  ex_unb:", ex_unb)
    if ex_lik: print("  ex_lik:", ex_lik)
