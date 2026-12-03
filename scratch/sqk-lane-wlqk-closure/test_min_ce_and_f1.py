#!/usr/bin/env python3
"""Analyze the F1(D) strict gap, test F1 amplification, and test minimum-counterexample reductions."""

from __future__ import annotations
import random
from typing import List, Tuple
from wlqk_lab import Digraph, random_oriented, verify_family_wlqk
from stress_tests import build_f1


def has_c1_safe_arc(g: Digraph) -> List[Tuple[int, int]]:
    """Nonadjacent (u, v) with N^+(v) <= N^+(u) and N^-(u) <= N^{<=2,-}(v)."""
    n = g.n
    reach2_in = [0] * n
    for x in range(n):
        r2 = g.reach2(1 << x)
        for v in range(n):
            if (r2 >> v) & 1:
                reach2_in[v] |= (1 << x)
    res = []
    for u in range(n):
        for v in range(n):
            if u == v or g.has_arc(u, v) or g.has_arc(v, u):
                continue
            if (g.out_mask[v] & ~g.out_mask[u]) == 0 and (g.in_mask[u] & ~reach2_in[v]) == 0:
                res.append((u, v))
    return res


def has_nonadj_dom(g: Digraph) -> List[Tuple[int, int]]:
    """Nonadjacent (u, v) with N^-(u) <= N^-(v) and N^+(v) <= N^+(u)."""
    res = []
    for u in range(g.n):
        for v in range(g.n):
            if u == v or g.has_arc(u, v) or g.has_arc(v, u):
                continue
            if (g.in_mask[u] & ~g.in_mask[v]) == 0 and (g.out_mask[v] & ~g.out_mask[u]) == 0:
                res.append((u, v))
    return res


def inspect_trial1196() -> None:
    print("=== Inspecting trial=1196 (strict gap val(F1)=2/3 < 3/4=val(all)) ===")
    arcs = [
        (0, 1), (0, 5), (0, 8), (1, 6), (2, 3), (2, 7), (2, 8),
        (3, 4), (3, 6), (3, 8), (4, 5), (4, 8), (5, 2), (5, 3),
        (5, 6), (5, 7), (6, 0), (7, 0), (7, 1), (8, 6), (8, 7),
    ]
    g = Digraph(9, arcs)
    f1 = build_f1(g)
    t_f1, w_f1 = verify_family_wlqk(g, f1)
    t_all, w_all = verify_family_wlqk(g, g.all_qks())
    print(f"  n=9, |F1|={len(f1)}, |all|={len(g.all_qks())}, val(F1)={t_f1:.6f}, val(all)={t_all:.6f}")
    print(f"  w_f1={[round(x, 4) for x in w_f1]}")
    print(f"  indom={g.in_domination_pairs()}")
    print(f"  F1 QKs:")
    for q in f1:
        qs = [i for i in range(9) if (q >> i) & 1]
        cs = [i for i in range(9) if (g.closed_out(q) >> i) & 1]
        print(f"    Q={qs} -> N+[Q]={cs}")


def test_targeted_f1_refutation() -> None:
    """
    Construct a digraph where a set of vertices has NO F1-QK covering >= 1/2 of them!
    Idea: Take a C3 = {0, 1, 2}. Wait: if 0, 1, 2 are in a C3, any QK containing one of them covers 2/3.
    Instead, take an INDEPENDENT SET I = {0, 1, 2} (weight 1/3 each), or a single vertex 0 (weight 1)!
    Earlier we saw: to keep 0 out of N^+[Q] for ALL Q in F1(D):
    - 0 cannot be a seed (blocked by C3 in M(0) + matching to N^-(0)={1,2,3}).
    - 1, 2, 3 cannot be in any Q in F1(D).
    - 0 cannot be in Q(M(v)) for any valid seed v!
    Let's test building this explicitly with 10..12 vertices and checking val(F1)!
    """
    print("\n=== Testing explicit 2-level gadget for val(F1) < 1/2 ===")
    # Suppose 0 has N^-(0) = {1, 2, 3}, C3 = {4, 5, 6} with 4->5->6->4 and 6->1, 4->2, 5->3.
    # To stop 1, 2, 3 from being in Q in F1(D), let vertex 7 have 7->1, 7->2, 7->3,
    # AND let 7 be adjacent to 0? No, if 0->7 then 0->7->1 2-covers 1!
    # What if 7 is NOT a single vertex, but a C3 = {7, 8, 9} where 7->1, 8->2, 9->3?
    # Let's test 10 vertices: 0, {1,2,3}->0, {4,5,6} C3 -> {1,2,3}, {7,8,9} C3 with 7->1,8->2,9->3 and 0->7,8,9?
    # No, 0->7->1 would 2-cover 1! So make 7,8,9 nonadjacent to 0, or 7->4, 8->5, 9->6!
    # Actually, let's do hill-climbing specifically on val(F1) on n=10, 11 starting from the 7-vtx gadget + extra vertices!
    base_arcs = [
        (4, 5), (5, 6), (6, 4),
        (1, 0), (2, 0), (3, 0),
        (6, 1), (4, 2), (5, 3),
    ]
    rng = random.Random(777)
    best_val = 1.0
    best_g = None
    best_w = None
    for n in (9, 10, 11):
        for tr in range(25):
            arcs = set(base_arcs)
            # Add random arcs involving new vertices 7..n-1 (and optionally between 1..6)
            for u in range(n):
                for v in range(u + 1, n):
                    if u >= 7 or v >= 7:
                        if rng.random() < 0.45:
                            arcs.add((u, v) if rng.random() < 0.5 else (v, u))
            g = Digraph(n, list(arcs))
            cur_val, cur_w = verify_family_wlqk(g, build_f1(g))
            for _ in range(150):
                u = rng.randrange(n)
                v = rng.randrange(n - 1)
                if v >= u:
                    v += 1
                # Don't destroy base_arcs
                if (u, v) in base_arcs or (v, u) in base_arcs:
                    continue
                a2 = set(g.arcs())
                if (u, v) in a2:
                    a2.remove((u, v))
                    if rng.random() < 0.5:
                        a2.add((v, u))
                elif (v, u) in a2:
                    a2.remove((v, u))
                    if rng.random() < 0.5:
                        a2.add((u, v))
                else:
                    a2.add((u, v) if rng.random() < 0.5 else (v, u))
                g2 = Digraph(n, list(a2))
                v2, w2 = verify_family_wlqk(g2, build_f1(g2))
                if v2 <= cur_val:
                    g, cur_val, cur_w = g2, v2, w2
                    if cur_val < best_val - 1e-9:
                        best_val = cur_val
                        best_g = g
                        best_w = cur_w
                        if best_val < 0.5 - 1e-7:
                            print(
                                f"  *** FOUND F1 < 1/2!! n={n} val(F1)={best_val:.6f} "
                                f"val(all)={verify_family_wlqk(g, g.all_qks())[0]:.6f} "
                                f"|F1|={len(build_f1(g))} indom={len(g.in_domination_pairs())} "
                                f"arcs={g.arcs()} w={[round(x,4) for x in best_w]}"
                            )
                            return
    print(f"  Seeded hill-climb (n=9..11) best val(F1) = {best_val:.6f}")
    if best_g is not None:
        print(f"    n={best_g.n}, |F1|={len(build_f1(best_g))}, val(all)={verify_family_wlqk(best_g, best_g.all_qks())[0]:.6f}, w={[round(x,4) for x in best_w]}")


def test_reducible_fraction() -> None:
    """Check what fraction of random oriented graphs are irreducible under:
    (1) sink-free, (2) in-domination-free, (3) C1-safe-arc-free (includes nonadj-dom-free)."""
    print("\n=== Irreducible fraction under sink-free + indom-free + C1-safe-arc-free ===")
    rng = random.Random(2026)
    for n in (5, 6, 7, 8):
        tot = 2000
        non_tourn = 0
        no_sink = 0
        no_indom = 0
        no_c1 = 0
        for _ in range(tot):
            g = random_oriented(n, 0.55, rng)
            if len(g.arcs()) == n * (n - 1) // 2:
                continue
            non_tourn += 1
            if any(g.out_mask[v] == 0 for v in range(n)):
                continue
            no_sink += 1
            if g.in_domination_pairs():
                continue
            no_indom += 1
            if has_c1_safe_arc(g):
                continue
            no_c1 += 1
        print(f"  n={n}: non_tourn={non_tourn}, sink_free={no_sink}, +indom_free={no_indom}, +C1_free={no_c1}")


if __name__ == "__main__":
    inspect_trial1196()
    test_targeted_f1_refutation()
    test_reducible_fraction()
