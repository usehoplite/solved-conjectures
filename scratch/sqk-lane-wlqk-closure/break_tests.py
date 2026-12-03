#!/usr/bin/env python3
"""Targeted refutation and structural analysis scripts for WLQK closure."""

from __future__ import annotations
import random
from typing import List, Optional
from wlqk_lab import Digraph, random_oriented, verify_family_wlqk
from stress_tests import build_f1, build_f2, has_strongly_safe_arc


def is_strongly_connected(g: Digraph) -> bool:
    for s in range(g.n):
        seen = 1 << s
        frontier = 1 << s
        while frontier:
            nxt = 0
            m = frontier
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                nxt |= g.out_mask[u]
                m ^= lsb
            frontier = nxt & ~seen
            seen |= frontier
        if seen != g.all_mask:
            return False
    return True


def hillclimb_f1(n: int, trials: int = 25, steps: int = 200, seed: int = 7) -> None:
    print(f"=== Hill-climbing to minimize val(F1(D)) on n={n} oriented graphs ===")
    rng = random.Random(seed)
    best_val = 1.0
    best_g: Optional[Digraph] = None
    best_w: List[float] = []

    for _ in range(trials):
        g = random_oriented(n, rng.uniform(0.3, 0.65), rng)
        f1 = build_f1(g)
        cur_val, cur_w = verify_family_wlqk(g, f1)
        for _ in range(steps):
            u = rng.randrange(n)
            v = rng.randrange(n - 1)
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
            g2 = Digraph(n, list(arcs))
            f1_2 = build_f1(g2)
            v2, w2 = verify_family_wlqk(g2, f1_2)
            if v2 <= cur_val:
                g, cur_val, cur_w = g2, v2, w2
                if cur_val < best_val - 1e-9:
                    best_val = cur_val
                    best_g = g
                    best_w = cur_w
                    if best_val < 0.5 - 1e-7:
                        print(
                            f"  FOUND F1 COUNTEREXAMPLE! n={n} val(F1)={best_val:.6f} "
                            f"val(all)={verify_family_wlqk(g, g.all_qks())[0]:.6f} "
                            f"|F1|={len(f1_2)} indom={len(g.in_domination_pairs())} "
                            f"arcs={g.arcs()} w={[round(x,4) for x in best_w]}"
                        )
                        return
    print(f"  Best val(F1) found on n={n}: {best_val:.6f}")
    if best_g is not None:
        print(
            f"  Example: |F1|={len(build_f1(best_g))}, val(all)={verify_family_wlqk(best_g, best_g.all_qks())[0]:.6f}, "
            f"indom={len(best_g.in_domination_pairs())}, arcs={best_g.arcs()}, w={[round(x,4) for x in best_w]}"
        )


def test_f2_indom_free() -> None:
    print("\n=== Test F2(D, S, T) on IN-DOMINATION-FREE, SINK-FREE generalized-break digraphs ===")
    rng = random.Random(314)
    tested = 0
    fails = 0
    for _ in range(5000):
        n_t = rng.choice([4, 5, 6])
        n_s = rng.choice([1, 2, 3])
        n = n_t + n_s
        arcs = []
        for u in range(n_t):
            for v in range(u + 1, n_t):
                if rng.random() < 0.65:
                    arcs.append((u, v) if rng.random() < 0.5 else (v, u))
        for i in range(n_t, n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    arcs.append((i, j))
        for u in range(n_t):
            for s in range(n_t, n):
                if rng.random() < 0.55:
                    arcs.append((u, s) if rng.random() < 0.5 else (s, u))
        g = Digraph(n, arcs)
        if any(g.out_mask[v] == 0 for v in range(n)):
            continue
        if g.in_domination_pairs():
            continue
        t_is_tourn = True
        for u in range(n_t):
            for v in range(u + 1, n_t):
                if not g.has_arc(u, v) and not g.has_arc(v, u):
                    t_is_tourn = False
                    break
            if not t_is_tourn:
                break
        if t_is_tourn:
            continue
        tested += 1
        s_mask = sum(1 << i for i in range(n_t, n))
        f2 = build_f2(g, s_mask)
        t_f2, w_f2 = verify_family_wlqk(g, f2)
        if t_f2 < 0.5 - 1e-7:
            fails += 1
            if fails <= 5:
                t_all, _ = verify_family_wlqk(g, g.all_qks())
                print(
                    f"  F2 INDOM-FREE FAIL: n_t={n_t} n_s={n_s} |F2|={len(f2)} "
                    f"val(F2)={t_f2:.6f} val(all)={t_all:.6f} arcs={g.arcs()} w={[round(x,3) for x in w_f2]}"
                )
    print(f"  Tested {tested} indom-free sink-free non-break digraphs: F2 fails={fails}")


def test_strongly_connected_no_safe_arc() -> None:
    print("\n=== Search for STRONGLY CONNECTED, indom-free, non-semicomplete digraphs with 0 strongly-safe arcs ===")
    rng = random.Random(2718)
    tested = 0
    zero_safe = 0
    for _ in range(4000):
        n = rng.choice([5, 6, 7])
        p = rng.uniform(0.35, 0.75)
        g = random_oriented(n, p, rng)
        if not is_strongly_connected(g):
            continue
        if g.in_domination_pairs():
            continue
        if len(g.arcs()) == n * (n - 1) // 2:
            continue
        tested += 1
        has_safe, _ = has_strongly_safe_arc(g, allow_2cycles=False)
        if not has_safe:
            zero_safe += 1
            if zero_safe <= 5:
                _, safe2 = has_strongly_safe_arc(g, allow_2cycles=True)
                t_val, _ = verify_family_wlqk(g, g.all_qks())
                print(
                    f"  ZERO strong-safe non-edge arc! n={n} |E|={len(g.arcs())} "
                    f"val={t_val:.6f} safe_with_2cyc={len(safe2)} arcs={g.arcs()}"
                )
    print(f"  Tested {tested} strongly-connected indom-free non-tournaments: zero_safe={zero_safe}")


if __name__ == "__main__":
    hillclimb_f1(6, trials=25, steps=200, seed=1)
    hillclimb_f1(7, trials=25, steps=200, seed=2)
    hillclimb_f1(8, trials=25, steps=200, seed=3)
    test_f2_indom_free()
    test_strongly_connected_no_safe_arc()
