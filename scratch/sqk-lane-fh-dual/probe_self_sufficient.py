#!/usr/bin/env python3
"""Test vertex self-sufficiency (S(x) >= T(x) for all W) on co-bipartite, C5-blowups, and 4-colorable digraphs."""
from fractions import Fraction
import random
from exact_dual_lp import get_qks, qk_cov1, blockers, simplex_exact

def check_vertex_self_sufficient(n, x, out_m, in_m, q1_x):
    """
    Check if there exists mu_x in Delta(q1_x) such that:
      Pr[y in cov] >= 1   for all y in N^+(x)
      Pr[y in cov] >= 1/2 for all y in M(x)
    Equivalently, maximize t s.t. Pr[y] >= t on N^+(x) and Pr[y] >= t/2 on M(x).
    Returns exact Fraction t_max (>= 1 iff self-sufficient).
    """
    full = (1 << n) - 1
    nx_out = out_m[x]
    mx = full & ~(out_m[x] | in_m[x] | (1 << x))
    if nx_out == 0 and mx == 0:
        return Fraction(1)
    uniq = sorted(set(q1_x))
    k = len(uniq)
    # vars: 0 is t, 1..k are mu_i
    c = [Fraction(0)] * (k + 1)
    c[0] = Fraction(1)
    A_ub = []
    b_ub = []
    for y in range(n):
        if (nx_out >> y) & 1:
            row = [Fraction(0)] * (k + 1)
            row[0] = Fraction(1)
            for i, cov in enumerate(uniq):
                if (cov >> y) & 1:
                    row[1 + i] = Fraction(-1)
            A_ub.append(row)
            b_ub.append(Fraction(0))
        elif (mx >> y) & 1:
            row = [Fraction(0)] * (k + 1)
            row[0] = Fraction(1, 2)
            for i, cov in enumerate(uniq):
                if (cov >> y) & 1:
                    row[1 + i] = Fraction(-1)
            A_ub.append(row)
            b_ub.append(Fraction(0))
    A_eq = [[Fraction(0)] + [Fraction(1)] * k]
    b_eq = [Fraction(1)]
    res = simplex_exact(c, A_ub, b_ub, A_eq, b_eq)
    return res[0]

def run_family(name, gen_fn, trials):
    all_ss = 0
    some_def = 0
    all_def = 0
    min_t = Fraction(10)
    max_def_frac = 0.0
    for t in range(trials):
        n, arcs = gen_fn(t)
        out_m = [0] * n; in_m = [0] * n
        for u, v in arcs:
            out_m[u] |= (1 << v); in_m[v] |= (1 << u)
        qks = get_qks(n, out_m, in_m)
        covs = [qk_cov1(q, out_m) for q in qks]
        def_cnt = 0
        for x in range(n):
            q1_x = [c for c in covs if (c >> x) & 1]
            tx = check_vertex_self_sufficient(n, x, out_m, in_m, q1_x)
            if tx < min_t:
                min_t = tx
            if tx < 1:
                def_cnt += 1
        if def_cnt == 0:
            all_ss += 1
        else:
            some_def += 1
            if def_cnt == n:
                all_def += 1
            if def_cnt / n > max_def_frac:
                max_def_frac = def_cnt / n
    print(f"{name} (trials={trials}): all_self_suff={all_ss}, some_def={some_def}, all_def={all_def}, max_def_frac={max_def_frac:.2f}, min_t={min_t} ({float(min_t):.4f})")

if __name__ == "__main__":
    rng = random.Random(42)
    def gen_cobip(t):
        k = 4
        n = 8
        arcs = []
        for a, b in [(0, k), (k, n)]:
            for i in range(a, b):
                for j in range(i + 1, b):
                    if rng.random() < 0.5: arcs.append((i, j))
                    else: arcs.append((j, i))
        p = 0.25 + 0.55 * (t % 5) / 4.0
        for i in range(k):
            for j in range(k, n):
                r = rng.random()
                if r < p / 2: arcs.append((i, j))
                elif r < p: arcs.append((j, i))
        return n, arcs

    def gen_c5(t):
        n = 10
        arcs = []
        p = 0.1 + 0.4 * (t % 4) / 3.0
        for i in range(n):
            for j in range(i + 1, n):
                d = ((j // 2) - (i // 2) + 5) % 5
                if d in (0, 1, 4) or rng.random() < p:
                    if rng.random() < 0.5: arcs.append((i, j))
                    else: arcs.append((j, i))
        return n, arcs

    def gen_4col(t):
        n = 8
        arcs = []
        p = 0.35 + 0.5 * (t % 5) / 4.0
        for i in range(n):
            for j in range(i + 1, n):
                if (i % 4) == (j % 4): continue
                r = rng.random()
                if r < p / 2: arcs.append((i, j))
                elif r < p: arcs.append((j, i))
        return n, arcs

    run_family("CoBip(4,4)", gen_cobip, 150)
    run_family("C5-blowup(10)", gen_c5, 80)
    run_family("4-Colorable(8)", gen_4col, 150)
