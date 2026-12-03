#!/usr/bin/env python3
"""Exact verification of all proved theorems and counterexamples in this lane."""

from __future__ import annotations
import random
from wlqk_lab import Digraph, circulant, directed_cycle, verify_family_wlqk
from stress_tests import build_f1, build_f2, has_strongly_safe_arc, lexicographic_product
from break_tests import is_strongly_connected


def verify_counterexamples() -> None:
    print("=== 1. Verifying exact counterexamples to universal strongly-safe arc addition ===")
    c3_c3 = Digraph(6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)])
    c9_14 = circulant(9, [1, 4])
    c4_c3 = lexicographic_product(directed_cycle(4), directed_cycle(3))
    for name, g in [("C3+C3", c3_c3), ("C9(1,4)", c9_14), ("C4[C3]", c4_c3)]:
        sinks = sum(1 for v in range(g.n) if g.out_mask[v] == 0)
        indom = len(g.in_domination_pairs())
        sc = is_strongly_connected(g)
        _, safe_ori = has_strongly_safe_arc(g, allow_2cycles=False)
        _, safe_all = has_strongly_safe_arc(g, allow_2cycles=True)
        t, _ = verify_family_wlqk(g, g.all_qks())
        print(
            f"  {name:8s}: n={g.n:2d}, |E|={len(g.arcs()):2d}, sc={sc}, sinks={sinks}, indom={indom}, "
            f"safe_nonedge={len(safe_ori)}, safe_any_arc={len(safe_all)}, val={t:.6f}"
        )
        assert sinks == 0 and indom == 0 and len(safe_ori) == 0

    print("\n=== 2. Verifying 6-vertex in-domination-free counterexample to F2(D, S, T) ===")
    g_f2 = Digraph(
        6,
        [(0, 1), (1, 2), (1, 5), (2, 0), (2, 5), (3, 1), (3, 2), (4, 1), (5, 3), (5, 4)],
    )
    s_mask = 1 << 5
    f2 = build_f2(g_f2, s_mask)
    t_f2, w_f2 = verify_family_wlqk(g_f2, f2)
    t_all, _ = verify_family_wlqk(g_f2, g_f2.all_qks())
    print(
        f"  g_f2: n=6, S={{5}}, T={{0..4}}, sinks={sum(1 for v in range(6) if g_f2.out_mask[v]==0)}, "
        f"indom={len(g_f2.in_domination_pairs())}, |F2|={len(f2)}, val(F2)={t_f2:.6f}, val(all)={t_all:.6f}"
    )
    assert len(g_f2.in_domination_pairs()) == 0
    assert t_f2 == 0.0

    print("\n=== 3. Verifying 7-vertex blocker for Theorem 3.4 Step (1) on {v} U Q(M(v)) ===")
    g_blk = Digraph(7, [(4, 5), (5, 6), (6, 4), (1, 0), (2, 0), (3, 0), (6, 1), (4, 2), (5, 3)])
    indom_to_0 = [(w, v) for (w, v) in g_blk.in_domination_pairs() if v == 0]
    mv = g_blk.non_neighbors(1 << 0)
    sub, verts = g_blk.induced(mv)
    valid_ext = 0
    for q_sub in sub.all_qks():
        q_orig = 1
        for i, orig_u in enumerate(verts):
            if (q_sub >> i) & 1:
                q_orig |= (1 << orig_u)
        if g_blk.is_qk(q_orig):
            valid_ext += 1
    print(f"  g_blk: n=7, indom_into_0={indom_to_0}, |Q(D[M(0)])|={len(sub.all_qks())}, valid_extensions={valid_ext}")
    assert len(indom_to_0) == 0 and valid_ext == 0

    print("\n=== 4. Testing Generalized Break Theorem (D[S] no cycle >= 3, D[T] semicomplete) ===")
    rng = random.Random(2026)
    for trial in range(300):
        n_t = rng.choice([3, 4, 5])
        n_s = rng.choice([2, 3, 4])
        n = n_t + n_s
        arcs = []
        # Semicomplete on T (with 2-cycles)
        for u in range(n_t):
            for v in range(u + 1, n_t):
                r = rng.random()
                if r < 0.4:
                    arcs.append((u, v))
                elif r < 0.8:
                    arcs.append((v, u))
                else:
                    arcs.append((u, v))
                    arcs.append((v, u))
        # No cycle >= 3 on S: partition S into SCCs of size 1..2 (symmetric inside, topological between)
        s_verts = list(range(n_t, n))
        # Pair up some adjacent vertices as 2-cycles
        scc_id = {}
        cur_scc = 0
        i = 0
        while i < len(s_verts):
            if i + 1 < len(s_verts) and rng.random() < 0.45:
                u, v = s_verts[i], s_verts[i + 1]
                arcs.append((u, v))
                arcs.append((v, u))
                scc_id[u] = cur_scc
                scc_id[v] = cur_scc
                i += 2
            else:
                scc_id[s_verts[i]] = cur_scc
                i += 1
            cur_scc += 1
        for u in s_verts:
            for v in s_verts:
                if scc_id[u] < scc_id[v] and rng.random() < 0.45:
                    arcs.append((u, v))
        # Cross arcs between S and T (2-cycles allowed)
        for u in range(n_t):
            for s in s_verts:
                r = rng.random()
                if r < 0.25:
                    arcs.append((u, s))
                elif r < 0.50:
                    arcs.append((s, u))
                elif r < 0.60:
                    arcs.append((u, s))
                    arcs.append((s, u))
        g = Digraph(n, arcs)
        # Build generalized special 2-kernels: K <= S, or K = {v} U A for v in T and ANY 1-kernel A of D[M(v)]
        t_mask = (1 << n_t) - 1
        spec = set()
        for q in g.all_qks():
            if (q & t_mask) == 0:
                spec.add(q)
        for v in range(n_t):
            mv = g.non_neighbors(1 << v)
            sub_m, verts_m = g.induced(mv)
            # Find all 1-kernels of sub_m
            for q_sub in sub_m.all_qks():
                if sub_m.is_kernel(q_sub):
                    q_orig = 1 << v
                    for idx, orig_u in enumerate(verts_m):
                        if (q_sub >> idx) & 1:
                            q_orig |= (1 << orig_u)
                    if g.is_qk(q_orig):
                        spec.add(q_orig)
        t_spec, _ = verify_family_wlqk(g, list(spec))
        assert t_spec >= 0.5 - 1e-7, f"Failed on trial {trial}: t_spec={t_spec}"
    print("  All 300 random (no-cycle>=3, semicomplete) digraphs passed special-2-kernel WLQK (val >= 1/2)!")


if __name__ == "__main__":
    verify_counterexamples()
