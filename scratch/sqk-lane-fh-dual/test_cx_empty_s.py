#!/usr/bin/env python3
"""Test if C_0 can be empty when S = N^-(0) cap N^{++}[0] != empty."""
import random
from exact_dual_lp import get_qks, blockers, qk_cov1
from probe_self_sufficient import check_vertex_self_sufficient
from inspect_hard_cobip import is_indom_free, mask_to_list

def test_empty_c0():
    rng = random.Random(2026)
    # Try n=5,6,7,8 with forced 3-cycle 0 -> 1 -> 2 -> 0 (so 2 in S) and 3 in B(0) (3 -> 0, 1 -/-> 3)
    for n in [5, 6, 7, 8]:
        found = None
        for t in range(15000):
            out_m = [0] * n; in_m = [0] * n
            def add(u, v):
                out_m[u] |= (1 << v); in_m[v] |= (1 << u)
            add(0, 1); add(1, 2); add(2, 0) # 2 in S
            add(3, 0) # 3 -> 0
            add(2, 3) # 2 -> 3 (S dominates B(0))
            # Random other arcs (forbid 1->3 and 0->3 so 3 stays in B(0))
            p = 0.4 + 0.4 * (t % 4) / 3.0
            for u in range(n):
                for v in range(u + 1, n):
                    if ((out_m[u] >> v) & 1) or ((out_m[v] >> u) & 1):
                        continue
                    if u == 0 and v == 3: continue
                    if u == 1 and v == 3: continue
                    if rng.random() < p:
                        if rng.random() < 0.5: add(u, v)
                        else: add(v, u)
            b0 = blockers(0, out_m, in_m)
            if b0 == 0: continue
            qks = get_qks(n, out_m, in_m)
            c0 = [q for q in qks if (q & 1) or (q & b0)]
            if len(c0) == 0:
                found = (n, out_m, in_m, b0, qks)
                break
        if found:
            n, out_m, in_m, b0, qks = found
            arcs = [(u, v) for u in range(n) for v in range(n) if (out_m[u] >> v) & 1]
            print(f"[FOUND EMPTY C_0!] n={n}, B(0)={mask_to_list(b0, n)}, |Q|={len(qks)}")
            print("  arcs:", arcs)
            print("  QKs:", [mask_to_list(q, n) for q in qks])
            print("  sf:", all(in_m[x] != 0 for x in range(n)), "indom_free:", is_indom_free(n, out_m, in_m))
            # Check alpha(D)
            alpha = max(bin(q).count("1") for q in qks)
            print("  max |Q|:", alpha)
            return
        else:
            print(f"n={n}: 0 empty C_0 in 15,000 trials")

if __name__ == "__main__":
    test_empty_c0()
