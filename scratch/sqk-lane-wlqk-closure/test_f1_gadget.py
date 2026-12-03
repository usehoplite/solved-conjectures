#!/usr/bin/env python3
"""Test explicit gadgets against F1(D) and check weak/convex safe arc additions."""

from __future__ import annotations
import itertools
from wlqk_lab import Digraph, circulant, directed_cycle, verify_family_wlqk
from stress_tests import build_f1, lexicographic_product


def test_f1_blocker_gadget() -> None:
    print("=== Testing explicit F1(D) blocker gadget ===")
    arcs = [
        (4, 5), (5, 6), (6, 4),
        (1, 0), (2, 0), (3, 0),
        (6, 1), (4, 2), (5, 3),
    ]
    g = Digraph(7, arcs)
    f1 = build_f1(g)
    f1_seed0 = [q for q in f1 if (q >> 0) & 1]
    t_f1, w_f1 = verify_family_wlqk(g, f1)
    t_all, _ = verify_family_wlqk(g, g.all_qks())
    print(f"  Basic 7-vtx gadget: |F1|={len(f1)}, F1 containing 0: {len(f1_seed0)}, val(F1)={t_f1:.6f}, val(all)={t_all:.6f}")
    for q in f1:
        if (g.closed_out(q) >> 0) & 1:
            verts = [i for i in range(7) if (q >> i) & 1]
            print(f"    7-vtx F1 QK covering 0: Q={verts}, N+[Q]={[i for i in range(7) if (g.closed_out(q)>>i)&1]}")

    print("\n=== Scanning circulants on n=7..13 for val(F1) < 1/2 or F1 = empty ===")
    found_any = False
    for n in range(7, 14):
        half = (n - 1) // 2
        for deg in (2, 3):
            if deg > half:
                continue
            for gens in itertools.combinations(range(1, n), deg):
                if any((n - s) in gens for s in gens):
                    continue
                g = circulant(n, gens)
                f1 = build_f1(g)
                if not f1:
                    print(f"  EMPTY F1!! C_{n}{gens}: |F1|=0, |QKs|={len(g.all_qks())}, indom={len(g.in_domination_pairs())}")
                    found_any = True
                else:
                    t_f1, _ = verify_family_wlqk(g, f1)
                    if t_f1 < 0.5 - 1e-7:
                        t_all, _ = verify_family_wlqk(g, g.all_qks())
                        print(f"  F1 < 1/2!! C_{n}{gens}: |F1|={len(f1)}, val(F1)={t_f1:.6f}, val(all)={t_all:.6f}")
                        found_any = True
    if not found_any:
        print("  No circulant on n=7..13 with deg in {2,3} had F1 empty or val(F1) < 1/2!")


def test_weak_safe_arcs(name: str, g: Digraph) -> None:
    t_d, _ = verify_family_wlqk(g, g.all_qks())
    monotone = 0
    strict_inc = 0
    total_missing = 0
    for u in range(g.n):
        for v in range(g.n):
            if u == v or g.has_arc(u, v) or g.has_arc(v, u):
                continue
            total_missing += 1
            g2 = g.add_arc(u, v)
            t_d2, _ = verify_family_wlqk(g2, g2.all_qks())
            if t_d2 <= t_d + 1e-7:
                monotone += 1
            else:
                strict_inc += 1
    print(
        f"  {name:10s}: val(D)={t_d:.6f}, missing non-edge arcs={total_missing}, "
        f"val-monotone(val(D')<=val(D))={monotone}, strict-increase={strict_inc}"
    )


if __name__ == "__main__":
    test_f1_blocker_gadget()
    print("\n=== Value-monotonicity of arc addition on C9(1,4), C3+C3, C4[C3] ===")
    test_weak_safe_arcs("C3+C3", Digraph(6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]))
    test_weak_safe_arcs("C9(1,4)", circulant(9, [1, 4]))
    test_weak_safe_arcs("C4[C3]", lexicographic_product(directed_cycle(4), directed_cycle(3)))
