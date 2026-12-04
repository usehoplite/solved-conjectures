from fractions import Fraction
import random
from exact_lp import is_oriented, is_source_free
from inspect_g7_and_g6a5 import analyze_small_fsqk


def main():
    # Try to break Direct-2Step-U U A5-pruned (with D-pruning) by mutating G7_CLAnyV_pruned_CE
    # and G6_A5 + cyclic back-arcs!
    # On G7_CLAnyV_pruned_CE, A5-pruned = 2/3, Direct-2Step-U = 0 (via Q=[1], [2], [1,3]).
    # Why did Direct-2Step-U succeed on G7_CLAnyV_pruned_CE?
    # Because 1 and 2 are kings of D (N++[1] = V, N++[2] = V)!
    # What if we block ALL of U={0,1,2,3} from being kings by adding a small cycle or modifying arcs?
    # Let's test ALL 2^9 back-arc masks on G6_A5 (where U={0,1,2} is K3_digon, Q0={3,4,5}, i->i+3)!
    best_union = Fraction(0)
    best_mask = None
    for mask in range(1 << 9):
        adj = [
            (1 << 1) | (1 << 2) | (1 << 3),
            (1 << 0) | (1 << 2) | (1 << 4),
            (1 << 0) | (1 << 1) | (1 << 5),
            0,
            0,
            0,
        ]
        bit = 0
        for qi in range(3):
            for u in range(3):
                if (mask >> bit) & 1:
                    adj[3 + qi] |= (1 << u)
                bit += 1
        # Quick check: Direct-2Step-U U A5-pruned
        # Only run full analyze if no singleton u in U is a king!
        from exact_lp import two_step_out_nbrs
        if any(two_step_out_nbrs(6, adj, 1 << u) == 63 for u in range(3)):
            continue
        _, v_u = analyze_small_fsqk(f"G6_A5 mask={mask}", 6, adj, 0b111000)
        if v_u is not None and v_u > best_union:
            best_union = v_u
            best_mask = mask
    print(f"Exhaustive G6_A5 back-arc masks without U-king: best Direct-2Step-U U A5-pruned = {best_union} (mask={best_mask})")


if __name__ == "__main__":
    main()
