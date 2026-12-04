#!/usr/bin/env python3
"""Stress test S2b-FSQK (Direct Scarf on A_{v,Q} = 1[v in Q]) with zero rows dropped."""
from fractions import Fraction
import random
import sys
sys.path.insert(0, "scratch/sqk-lane-scarf-fkernel")
from test_target1_scarf import scarf_solve, make_digraph, all_quasi_kernels, d4_star, paley7, cycle_digraph

def test_s2b_on_graph(adj, name=""):
    n = len(adj)
    qks = all_quasi_kernels(adj)
    nQ = len(qks)
    np_v = [adj[v] | {v} for v in range(n)]
    n_plus_Q = [set().union(*(np_v[u] for u in Q)) for Q in qks]
    # Keep only rows v that appear in at least one QK
    active_v = [v for v in range(n) if any(v in Q for Q in qks)]
    A = [[1 if v in Q else 0 for Q in qks] for v in active_v]
    b = [1] * len(active_v)
    results = {}
    for pname, keyfn in [
        ("small|Q|", lambda q: (len(qks[q]), q)),
        ("large|Q|", lambda q: (-len(qks[q]), q)),
        ("large|N+|", lambda q: (-len(n_plus_Q[q]), q)),
        ("small|N+|", lambda q: (len(n_plus_Q[q]), q)),
    ]:
        prefs = [sorted([q for q in range(nQ) if A[r][q] > 0], key=keyfn) for r in range(len(active_v))]
        x, _, _ = scarf_solve(A, b, prefs)
        sx = sum(x)
        max_p = max(sum(x[q] for q in range(nQ) if A[r][q] > 0) for r in range(len(active_v))) / sx
        results[pname] = (sx, max_p)
    return results, nQ

def main():
    rng = random.Random(12345)
    fails = {k: 0 for k in ["small|Q|", "large|Q|", "large|N+|", "small|N+|"]}
    first_fail = {}
    tested = 0
    for n in [4, 5, 6, 7, 8]:
        trials = 40 if n <= 7 else 20
        for t in range(trials):
            p = rng.uniform(0.2, 0.7)
            while True:
                arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < p]
                adj = make_digraph(n, arcs)
                if all(any(v in adj[u] for u in range(n)) for v in range(n)):
                    break
            qks = all_quasi_kernels(adj)
            if len(qks) > 60:
                continue
            tested += 1
            res, nQ = test_s2b_on_graph(adj)
            for pname, (sx, max_p) in res.items():
                if max_p > Fraction(1, 2):
                    fails[pname] += 1
                    if pname not in first_fail:
                        first_fail[pname] = (n, arcs, sx, max_p, nQ)
    print(f"Tested {tested} random source-free digraphs (n=4..8):")
    for pname in fails:
        print(f"  {pname:10s}: fails = {fails[pname]}")
        if pname in first_fail:
            n, arcs, sx, max_p, nQ = first_fail[pname]
            print(f"    First fail: n={n}, |Q|={nQ}, sum(x)={sx}, maxP={max_p}, arcs={arcs}")

if __name__ == "__main__":
    main()
