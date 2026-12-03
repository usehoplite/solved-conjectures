#!/usr/bin/env python3
"""Search for digraphs with all seeds blocked in F1(D), and classify strongly-safe arcs."""

from __future__ import annotations
import random
from typing import List, Tuple
from wlqk_lab import Digraph, random_oriented, verify_family_wlqk
from stress_tests import build_f1, has_strongly_safe_arc


def count_valid_seeds(g: Digraph) -> int:
    """Number of vertices v such that exists Q' in Q(D[M(v)]) with {v} U Q' in Q(D)."""
    cnt = 0
    for v in range(g.n):
        mv = g.non_neighbors(1 << v)
        sub, verts = g.induced(mv)
        ok = False
        for q_sub in sub.all_qks():
            q_orig = 1 << v
            for i, orig_u in enumerate(verts):
                if (q_sub >> i) & 1:
                    q_orig |= (1 << orig_u)
            if g.is_qk(q_orig):
                ok = True
                break
        if ok:
            cnt += 1
    return cnt


def search_empty_f1(n: int, trials: int = 30, steps: int = 400, seed: int = 11) -> None:
    print(f"=== Searching for minimum valid seeds in F1(D) on n={n} ===")
    rng = random.Random(seed)
    best_seeds = n
    best_g = None
    for _ in range(trials):
        g = random_oriented(n, 0.55, rng)
        cur = count_valid_seeds(g)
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
            c2 = count_valid_seeds(g2)
            if c2 <= cur:
                g, cur = g2, c2
                if cur < best_seeds:
                    best_seeds = cur
                    best_g = g
                    if best_seeds == 0:
                        print(f"  FOUND EMPTY F1(D) on n={n}!! indom={len(g.in_domination_pairs())} arcs={g.arcs()}")
                        return
    if best_g is not None:
        f1 = build_f1(best_g)
        t_f1, w_f1 = verify_family_wlqk(best_g, f1)
        t_all, _ = verify_family_wlqk(best_g, best_g.all_qks())
        print(
            f"  Best on n={n}: min_valid_seeds={best_seeds}/{n}, |F1|={len(f1)}, "
            f"val(F1)={t_f1:.6f}, val(all)={t_all:.6f}, indom={len(best_g.in_domination_pairs())}"
        )
        if t_f1 < 0.5 - 1e-7:
            print(f"  *** FOUND F1 < 1/2!! arcs={best_g.arcs()} w={[round(x,3) for x in w_f1]}")


def check_sufficient_safe_arc_conditions() -> None:
    """
    Test several clean structural conditions for a missing non-edge arc u -> v
    to be strongly safe in general digraphs D:
      Cond 1: N_D^-(u) subseteq N_D^{<=2,-}(v) AND N_D^+(v) subseteq N_D^+(u)
      Cond 2: N_D^+(v) subseteq N_D^+(u) (alone? expect false when q->u and v->q')
      Cond 3: N_D^-(u) subseteq N_D^-(v) (every in-neighbor of u is already an in-neighbor of v)
              AND N_D^+(v) subseteq N_D^+(u)
      Cond 4: u is in NO QK of D' (wait: hard to check locally)
    """
    print("\n=== Testing sufficient structural conditions for strongly-safe non-edge arcs ===")
    rng = random.Random(2026)
    cond_stats = {
        "C1 (N-(u)<=N<=2-(v) & N+(v)<=N+(u))": [0, 0],  # [total, safe]
        "C2 (N+(v)<=N+(u) only)": [0, 0],
        "C3 (N-(u)<=N-(v) only)": [0, 0],
        "C4 (N-(u)<=N-(v) & N+(v)<=N+(u))": [0, 0],
        "C5 (v is sink: N+(v)=empty)": [0, 0],
    }
    for _ in range(300):
        n = rng.choice([5, 6, 7])
        g = random_oriented(n, rng.uniform(0.3, 0.7), rng)
        qks_d = g.all_qks()
        covers_d = [g.closed_out(q) for q in qks_d]
        # Precompute reach2_in[v] = mask of vertices that can reach v in <= 2 steps
        reach2_in = [0] * n
        for x in range(n):
            r2 = g.reach2(1 << x)
            for v in range(n):
                if (r2 >> v) & 1:
                    reach2_in[v] |= (1 << x)
        for u in range(n):
            for v in range(n):
                if u == v or g.has_arc(u, v) or g.has_arc(v, u):
                    continue
                c_out = (g.out_mask[v] & ~g.out_mask[u]) == 0
                c_in1 = (g.in_mask[u] & ~g.in_mask[v]) == 0
                c_in2 = (g.in_mask[u] & ~reach2_in[v]) == 0
                c_sink = g.out_mask[v] == 0
                if not (c_out or c_in1 or c_sink):
                    continue
                g2 = g.add_arc(u, v)
                safe = True
                for q2 in g2.all_qks():
                    cov2 = g2.closed_out(q2)
                    if not any((cov & cov2) == cov2 for cov in covers_d):
                        safe = False
                        break
                if c_in2 and c_out:
                    cond_stats["C1 (N-(u)<=N<=2-(v) & N+(v)<=N+(u))"][0] += 1
                    cond_stats["C1 (N-(u)<=N<=2-(v) & N+(v)<=N+(u))"][1] += int(safe)
                if c_out:
                    cond_stats["C2 (N+(v)<=N+(u) only)"][0] += 1
                    cond_stats["C2 (N+(v)<=N+(u) only)"][1] += int(safe)
                if c_in1:
                    cond_stats["C3 (N-(u)<=N-(v) only)"][0] += 1
                    cond_stats["C3 (N-(u)<=N-(v) only)"][1] += int(safe)
                if c_in1 and c_out:
                    cond_stats["C4 (N-(u)<=N-(v) & N+(v)<=N+(u))"][0] += 1
                    cond_stats["C4 (N-(u)<=N-(v) & N+(v)<=N+(u))"][1] += int(safe)
                if c_sink:
                    cond_stats["C5 (v is sink: N+(v)=empty)"][0] += 1
                    cond_stats["C5 (v is sink: N+(v)=empty)"][1] += int(safe)
    for k, (tot, sf) in cond_stats.items():
        print(f"  {k:40s}: {sf}/{tot} strongly safe")


if __name__ == "__main__":
    search_empty_f1(8, trials=25, steps=300, seed=1)
    search_empty_f1(9, trials=20, steps=300, seed=2)
    search_empty_f1(10, trials=15, steps=250, seed=3)
    check_sufficient_safe_arc_conditions()
