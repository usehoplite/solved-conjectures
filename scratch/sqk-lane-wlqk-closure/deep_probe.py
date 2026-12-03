#!/usr/bin/env python3
"""Deep probe of (1) strongly-safe arcs in strongly-connected indom-free digraphs
and (2) F1(D) = { {v} U Q(M(v)) }."""

from __future__ import annotations
import random
from wlqk_lab import Digraph, circulant, directed_cycle, random_oriented, verify_family_wlqk
from stress_tests import build_f1, has_strongly_safe_arc, lexicographic_product
from break_tests import is_strongly_connected


def test_strongly_safe_deep() -> None:
    print("=== Deep test: Strongly connected, indom-free non-tournaments with 0 strongly-safe arcs ===")
    # First test C4[C3] (n=12), C3+C3 with 2 cross arcs, C3+C3+C3 ring, circulants, etc.
    candidates = []
    # C3 + C3 with 0->3 and 3->1 (strongly connected)
    c3_c3_sc1 = Digraph(6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(4,1)])
    candidates.append(("C3+C3_sc1", c3_c3_sc1))
    c3_c3_sc2 = Digraph(6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(3,1)])
    candidates.append(("C3+C3_sc2", c3_c3_sc2))
    # C3[I2]? No, I2 has indom? Let's check C3[C3] (n=9)
    c3_c3_lex = lexicographic_product(directed_cycle(3), directed_cycle(3))
    candidates.append(("C3[C3]", c3_c3_lex))
    # C4[C3] (n=12)
    c4_c3 = lexicographic_product(directed_cycle(4), directed_cycle(3))
    candidates.append(("C4[C3]", c4_c3))
    # C6, C8, C9(1,4), C8(1,3)
    candidates.append(("C6", directed_cycle(6)))
    candidates.append(("C8", directed_cycle(8)))
    candidates.append(("C8(1,3)", circulant(8, [1, 3])))
    candidates.append(("C9(1,4)", circulant(9, [1, 4])))

    for name, g in candidates:
        sc = is_strongly_connected(g)
        indom = len(g.in_domination_pairs())
        has_safe, safe_list = has_strongly_safe_arc(g, allow_2cycles=False)
        print(f"  {name:12s} n={g.n:2d} sc={sc} indom={indom:2d} strong_safe={len(safe_list)}")

    # Now random search + hill-climb to minimize number of strongly-safe arcs!
    rng = random.Random(20261203)
    tested = 0
    zero_safe = 0
    min_safe = 999
    for _ in range(10000):
        n = rng.choice([6, 7, 8])
        p = rng.uniform(0.4, 0.8)
        g = random_oriented(n, p, rng)
        if not is_strongly_connected(g):
            continue
        if g.in_domination_pairs():
            continue
        if len(g.arcs()) == n * (n - 1) // 2:
            continue
        tested += 1
        has_safe, safe_list = has_strongly_safe_arc(g, allow_2cycles=False)
        if len(safe_list) < min_safe:
            min_safe = len(safe_list)
        if not has_safe:
            zero_safe += 1
            if zero_safe <= 5:
                _, safe2 = has_strongly_safe_arc(g, allow_2cycles=True)
                t_val, _ = verify_family_wlqk(g, g.all_qks())
                print(
                    f"  ZERO strong-safe! n={n} |E|={len(g.arcs())} val={t_val:.6f} "
                    f"safe_2cyc={len(safe2)} arcs={g.arcs()}"
                )
    print(f"  Random strongly-connected indom-free non-tournaments: tested={tested}, min_safe={min_safe}, zero_safe={zero_safe}")


def test_f1_gap() -> None:
    print("\n=== Testing if val(F1(D)) is EVER < val(Q(D)) or < 1/2 ===")
    rng = random.Random(101)
    strict_gaps = 0
    f1_lt_half = 0
    max_gap = 0.0
    for trial in range(2000):
        n = rng.choice([6, 7, 8, 9])
        p = rng.uniform(0.25, 0.65)
        g = random_oriented(n, p, rng)
        f1 = build_f1(g)
        t_f1, w_f1 = verify_family_wlqk(g, f1)
        if t_f1 < 0.999:
            t_all, _ = verify_family_wlqk(g, g.all_qks())
            gap = t_all - t_f1
            if gap > 1e-6:
                strict_gaps += 1
                if gap > max_gap:
                    max_gap = gap
                    print(
                        f"  STRICT GAP trial={trial} n={n} val(F1)={t_f1:.6f} "
                        f"val(all)={t_all:.6f} gap={gap:.6f} |F1|={len(f1)} |all|={len(g.all_qks())} "
                        f"indom={len(g.in_domination_pairs())} arcs={g.arcs()}"
                    )
            if t_f1 < 0.5 - 1e-7:
                f1_lt_half += 1
    print(f"  2000 random oriented graphs: strict_gaps={strict_gaps}, max_gap={max_gap:.6f}, f1_lt_half={f1_lt_half}")

    # Hill-climb specifically on gap = val(all) - val(F1) AND on val(F1) for n=9!
    print("  Hill-climbing on val(F1) for n=9 (15 trials x 150 steps)...")
    best_val = 1.0
    best_g = None
    for _ in range(15):
        g = random_oriented(9, 0.45, rng)
        cur_val, _ = verify_family_wlqk(g, build_f1(g))
        for _ in range(150):
            u = rng.randrange(9)
            v = rng.randrange(8)
            if v >= u:
                v += 1
            arcs = set(g.arcs())
            if (u, v) in arcs:
                arcs.remove((u, v))
                if rng.random() < 0.5:
                    arcs.add((v, u))
            elif (v, u) in arcs:
                arcs.remove((v, u))
                if rng.random() < 0.5:
                    arcs.add((u, v))
            else:
                arcs.add((u, v) if rng.random() < 0.5 else (v, u))
            g2 = Digraph(9, list(arcs))
            v2, _ = verify_family_wlqk(g2, build_f1(g2))
            if v2 <= cur_val:
                g, cur_val = g2, v2
                if cur_val < best_val - 1e-9:
                    best_val = cur_val
                    best_g = g
                    if best_val < 0.5 - 1e-7:
                        print(f"  FOUND F1 < 1/2 on n=9! val(F1)={best_val:.6f} arcs={g.arcs()}")
                        return
    print(f"  Hill-climb n=9 best val(F1) = {best_val:.6f}")
    if best_g is not None:
        print(f"  best_g val(all) = {verify_family_wlqk(best_g, best_g.all_qks())[0]:.6f}, indom={len(best_g.in_domination_pairs())}")


if __name__ == "__main__":
    test_strongly_safe_deep()
    test_f1_gap()
