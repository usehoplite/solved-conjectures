#!/usr/bin/env python3
"""Dissect deficient vertices (t(x) < 1) in CoBip, C5-blowup, and 4-colorable digraphs."""
from fractions import Fraction
import random
from exact_dual_lp import get_qks, qk_cov1, blockers, solve_fh_exact
from probe_self_sufficient import check_vertex_self_sufficient

def mask_to_list(m, n):
    return [i for i in range(n) if (m >> i) & 1]

def inspect_family(name, gen_fn, trials, max_show=3):
    print(f"================ {name} ================")
    shown = 0
    for t in range(trials):
        n, arcs = gen_fn(t)
        out_m = [0] * n; in_m = [0] * n
        for u, v in arcs:
            out_m[u] |= (1 << v); in_m[v] |= (1 << u)
        qks = get_qks(n, out_m, in_m)
        covs = [qk_cov1(q, out_m) for q in qks]
        defs = []
        for x in range(n):
            q1_x = [c for c in covs if (c >> x) & 1]
            tx = check_vertex_self_sufficient(n, x, out_m, in_m, q1_x)
            if tx < 1:
                defs.append((x, tx))
        if defs:
            q1 = [[c for c in covs if (c >> x) & 1] for x in range(n)]
            val, mu, W = solve_fh_exact(n, q1)
            print(f"Instance trial={t}: exact val_FH={val}, |Q|={len(qks)}, deficient={defs}")
            for x, tx in defs:
                bx = mask_to_list(blockers(x, out_m, in_m), n)
                nx_out = mask_to_list(out_m[x], n)
                full = (1 << n) - 1
                mx = mask_to_list(full & ~(out_m[x] | in_m[x] | (1 << x)), n)
                in_q = [mask_to_list(q, n) for q in qks if (q >> x) & 1]
                in_q1 = [mask_to_list(q, n) for q, c in zip(qks, covs) if (c >> x) & 1]
                print(f"  def v={x}: t={tx}, B={bx}, N+={nx_out}, M={mx}")
                print(f"    QKs containing {x}: {in_q}")
                print(f"    All Q_1({x}): {in_q1}")
                # Check if x is in-dominated!
                indom_by = [u for u in range(n) if u != x and ((in_m[u] | (1 << u)) & (in_m[x] | (1 << x))) == (in_m[u] | (1 << u))]
                print(f"    In-dominated by: {indom_by}")
            shown += 1
            if shown >= max_show:
                break

if __name__ == "__main__":
    rng = random.Random(42)
    def gen_cobip(t):
        k = 4; n = 8; arcs = []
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

    def gen_4col(t):
        n = 8; arcs = []
        p = 0.35 + 0.5 * (t % 5) / 4.0
        for i in range(n):
            for j in range(i + 1, n):
                if (i % 4) == (j % 4): continue
                r = rng.random()
                if r < p / 2: arcs.append((i, j))
                elif r < p: arcs.append((j, i))
        return n, arcs

    inspect_family("CoBip(4,4)", gen_cobip, 150, 3)
    inspect_family("4-Colorable(8)", gen_4col, 150, 3)
