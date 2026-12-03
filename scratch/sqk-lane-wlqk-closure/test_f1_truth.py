#!/usr/bin/env python3
"""Decisive search for whether F1(D) can be empty or fail WLQK (< 1/2)."""

from __future__ import annotations
import random
from typing import List, Tuple
from wlqk_lab import Digraph, verify_family_wlqk
from stress_tests import build_f1
from analyze_f1_and_arcs import count_valid_seeds


def hillclimb_orientations(name: str, n: int, edges: List[Tuple[int, int]], trials: int = 60, steps: int = 300) -> None:
    rng = random.Random(42)
    best_seeds = n
    best_val = 1.0
    best_g_seeds = None
    best_g_val = None

    for tr in range(trials):
        dirs = [rng.randint(0, 1) for _ in edges]
        g = Digraph(n, [(u, v) if d == 0 else (v, u) for (u, v), d in zip(edges, dirs)])
        cur_seeds = count_valid_seeds(g)
        for _ in range(steps):
            idx = rng.randrange(len(edges))
            dirs[idx] ^= 1
            g2 = Digraph(n, [(u, v) if d == 0 else (v, u) for (u, v), d in zip(edges, dirs)])
            s2 = count_valid_seeds(g2)
            if s2 <= cur_seeds:
                g, cur_seeds = g2, s2
                if cur_seeds < best_seeds:
                    best_seeds = cur_seeds
                    best_g_seeds = g
                    if best_seeds == 0:
                        print(f"  *** FOUND EMPTY F1 on {name}!! indom={len(g.in_domination_pairs())} arcs={g.arcs()}")
                        return
            else:
                dirs[idx] ^= 1

        # Also check val(F1) at the end of the trajectory
        f1 = build_f1(g)
        t, w = verify_family_wlqk(g, f1)
        if t < best_val:
            best_val = t
            best_g_val = (g, f1, w)
            if best_val < 0.5 - 1e-7:
                print(
                    f"  *** FOUND F1 < 1/2 on {name}!! val(F1)={best_val:.6f} "
                    f"val(all)={verify_family_wlqk(g, g.all_qks())[0]:.6f} "
                    f"|F1|={len(f1)} arcs={g.arcs()} w={[round(x,3) for x in w]}"
                )
                return

    print(f"  {name}: best_valid_seeds={best_seeds}/{n}, best_val(F1)={best_val:.6f}")
    if best_g_seeds is not None:
        f1 = build_f1(best_g_seeds)
        t, _ = verify_family_wlqk(best_g_seeds, f1)
        print(f"    at min-seeds graph: |F1|={len(f1)}, val(F1)={t:.6f}, indom={len(best_g_seeds.in_domination_pairs())}")


def main() -> None:
    # 1. complement(Q_3), n=8
    q3_non = {(min(u, u ^ (1 << b)), max(u, u ^ (1 << b))) for u in range(8) for b in range(3)}
    q3_edges = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u, v) not in q3_non]
    hillclimb_orientations("complement(Q_3)", 8, q3_edges, trials=80, steps=250)

    # 2. complement(Petersen), n=10
    pet_non = set()
    for i in range(5):
        for u, v in [(i, (i + 1) % 5), (i, 5 + i), (5 + i, 5 + (i + 2) % 5)]:
            pet_non.add((min(u, v), max(u, v)))
    pet_edges = [(u, v) for u in range(10) for v in range(u + 1, 10) if (u, v) not in pet_non]
    hillclimb_orientations("complement(Petersen)", 10, pet_edges, trials=60, steps=250)

    # 3. complement(C_5 x K_2) (5-prism, 3-regular, triangle-free! n=10)
    p5_non = set()
    for i in range(5):
        for u, v in [(i, (i + 1) % 5), (5 + i, 5 + (i + 1) % 5), (i, 5 + i)]:
            p5_non.add((min(u, v), max(u, v)))
    p5_edges = [(u, v) for u in range(10) for v in range(u + 1, 10) if (u, v) not in p5_non]
    hillclimb_orientations("complement(5-prism)", 10, p5_edges, trials=60, steps=250)

    # 4. complement(K_{4,4} minus matching) = 3-regular bipartite on n=8? That's Q_3!
    #    How about complement(K_{5,5} minus 2-factor = 3-regular bipartite on n=10)?
    #    Or complement(Heawood graph)? n=14, M(v)=triangle, maybe slightly slow, let's try n=12:
    #    complement(C_6 x K_2) (6-prism, 3-regular, triangle-free, n=12)
    p6_non = set()
    for i in range(6):
        for u, v in [(i, (i + 1) % 6), (6 + i, 6 + (i + 1) % 6), (i, 6 + i)]:
            p6_non.add((min(u, v), max(u, v)))
    p6_edges = [(u, v) for u in range(12) for v in range(u + 1, 12) if (u, v) not in p6_non]
    hillclimb_orientations("complement(6-prism)", 12, p6_edges, trials=40, steps=250)


if __name__ == "__main__":
    main()
