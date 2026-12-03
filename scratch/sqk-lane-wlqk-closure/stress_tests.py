#!/usr/bin/env python3
"""Stress-test candidate generalizations of Nguyen-Scott-Seymour Theorem 3.4."""

from __future__ import annotations
import random
from typing import List, Sequence, Tuple
from wlqk_lab import (
    Digraph,
    add_private_sinks,
    circulant,
    directed_cycle,
    random_oriented,
    verify_family_wlqk,
)


def lexicographic_product(g: Digraph, h: Digraph) -> Digraph:
    arcs = []
    for u in range(g.n):
        for a in range(h.n):
            for b in range(h.n):
                if h.has_arc(a, b):
                    arcs.append((u * h.n + a, u * h.n + b))
            for v in range(g.n):
                if g.has_arc(u, v):
                    for b in range(h.n):
                        arcs.append((u * h.n + a, v * h.n + b))
    return Digraph(g.n * h.n, arcs)


def cartesian_product(g: Digraph, h: Digraph) -> Digraph:
    arcs = []
    for u in range(g.n):
        for a in range(h.n):
            for v in range(g.n):
                if g.has_arc(u, v):
                    arcs.append((u * h.n + a, v * h.n + a))
            for b in range(h.n):
                if h.has_arc(a, b):
                    arcs.append((u * h.n + a, u * h.n + b))
    return Digraph(g.n * h.n, arcs)


def disjoint_union(g: Digraph, h: Digraph) -> Digraph:
    arcs = g.arcs() + [(u + g.n, v + g.n) for u, v in h.arcs()]
    return Digraph(g.n + h.n, arcs)


def petersen_edges() -> List[Tuple[int, int]]:
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((i, 5 + i))
        edges.append((5 + i, 5 + (i + 2) % 5))
    return edges


def random_orientation_of(n: int, edges: Sequence[Tuple[int, int]], rng: random.Random) -> Digraph:
    arcs = []
    for u, v in edges:
        if rng.random() < 0.5:
            arcs.append((u, v))
        else:
            arcs.append((v, u))
    return Digraph(n, arcs)


def build_f1(g: Digraph) -> List[int]:
    """F1(D) = { {v} U Q' : v in V, Q' in Q(D[M(v)]), {v} U Q' in Q(D) }."""
    f1 = set()
    for v in range(g.n):
        mv = g.non_neighbors(1 << v)
        sub, verts = g.induced(mv)
        for q_sub in sub.all_qks():
            q_orig = 1 << v
            for i, orig_u in enumerate(verts):
                if (q_sub >> i) & 1:
                    q_orig |= (1 << orig_u)
            if g.is_qk(q_orig):
                f1.add(q_orig)
    return list(f1)


def build_f2(g: Digraph, s_mask: int) -> List[int]:
    """
    For V = S U T with D[S] acyclic:
    F2(D, S, T) = { K in Q(D) : K subseteq S }
                U { K_T U A(M_S(K_T)) in Q(D) : K_T in Q(D[T]) }.
    """
    t_mask = g.all_mask ^ s_mask
    f2 = set()
    for q in g.all_qks():
        if (q & t_mask) == 0:
            f2.add(q)
    sub_t, verts_t = g.induced(t_mask)
    for qt_sub in sub_t.all_qks():
        qt = 0
        for i, orig_u in enumerate(verts_t):
            if (qt_sub >> i) & 1:
                qt |= (1 << orig_u)
        ms = g.non_neighbors(qt) & s_mask
        a_ms = g.unique_kernel_acyclic(ms)
        cand = qt | a_ms
        if g.is_qk(cand):
            f2.add(cand)
    return list(f2)


def has_strongly_safe_arc(g: Digraph, allow_2cycles: bool = False) -> Tuple[bool, List[Tuple[int, int]]]:
    qks_d = g.all_qks()
    covers_d = [g.closed_out(q) for q in qks_d]
    safe = []
    for u in range(g.n):
        for v in range(g.n):
            if u == v or g.has_arc(u, v):
                continue
            if not allow_2cycles and g.has_arc(v, u):
                continue
            g2 = g.add_arc(u, v)
            ok = True
            for q2 in g2.all_qks():
                cov2 = g2.closed_out(q2)
                if not any((cov & cov2) == cov2 for cov in covers_d):
                    ok = False
                    break
            if ok:
                safe.append((u, v))
    return bool(safe), safe


def test_structured_families() -> None:
    print("=== Structured adversarial digraphs: F1(D) and strongly-safe arcs ===")
    rng = random.Random(123)
    graphs: List[Tuple[str, Digraph]] = [
        ("C5", directed_cycle(5)),
        ("C7", directed_cycle(7)),
        ("C3+C3", disjoint_union(directed_cycle(3), directed_cycle(3))),
        ("C3xC3", cartesian_product(directed_cycle(3), directed_cycle(3))),
        ("C4[C3]", lexicographic_product(directed_cycle(4), directed_cycle(3))),
        ("C5[K2]", lexicographic_product(directed_cycle(5), Digraph(2, [(0, 1)]))),
        ("C5(1,2)", circulant(5, [1, 2])),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C9(1,2)", circulant(9, [1, 2])),
        ("C9(1,3)", circulant(9, [1, 3])),
        ("C10(1,3)", circulant(10, [1, 3])),
        ("C5+1sink", add_private_sinks(directed_cycle(5), 1)),
    ]
    for i in range(10):
        graphs.append((f"Petersen_ori_{i}", random_orientation_of(10, petersen_edges(), rng)))

    for name, g in graphs:
        f1 = build_f1(g)
        t_f1, w_f1 = verify_family_wlqk(g, f1)
        indom = len(g.in_domination_pairs())
        sinks = sum(1 for v in range(g.n) if g.out_mask[v] == 0)
        if g.n <= 10:
            has_safe, safe_list = has_strongly_safe_arc(g, allow_2cycles=False)
            safe_str = f"strong_safe={len(safe_list)}"
        else:
            safe_str = "strong_safe=skip"
        flag = " <--- F1 FAIL!" if t_f1 < 0.5 - 1e-7 else ""
        print(
            f"  {name:16s} n={g.n:2d} indom={indom:2d} sinks={sinks} "
            f"|F1|={len(f1):3d} val(F1)={t_f1:.6f} {safe_str}{flag}"
        )


def test_f1_adversarial_search() -> None:
    print("\n=== Adversarial search for F1(D) < 1/2 ===")
    rng = random.Random(2026)
    min_val = 1.0
    min_info = None
    fails = 0
    for trial in range(1500):
        n = rng.randint(5, 10)
        p = rng.uniform(0.2, 0.7)
        if trial % 3 == 0:
            arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < p / 2]
            g = Digraph(n, arcs)
        else:
            g = random_oriented(n, p, rng)
        f1 = build_f1(g)
        t_f1, w_f1 = verify_family_wlqk(g, f1)
        if t_f1 < min_val:
            min_val = t_f1
            min_info = (trial, n, g.arcs(), len(f1), t_f1, [round(x, 4) for x in w_f1])
        if t_f1 < 0.5 - 1e-7:
            fails += 1
            if fails <= 5:
                t_all, _ = verify_family_wlqk(g, g.all_qks())
                print(
                    f"  F1 FAIL trial={trial} n={n} |F1|={len(f1)} val(F1)={t_f1:.6f} "
                    f"val(all)={t_all:.6f} arcs={g.arcs()} w={[round(x,3) for x in w_f1]}"
                )
    print(f"  Random 1500 digraphs: F1 fails={fails}, min val(F1)={min_val:.6f}")
    if min_info:
        print(f"  Min F1 example: trial={min_info[0]} n={min_info[1]} |F1|={min_info[3]} val={min_info[4]:.6f} w={min_info[5]}")


def test_f2_generalized_break() -> None:
    print("\n=== Test F2(D, S, T) for D[S] acyclic, D[T] non-tournament ===")
    rng = random.Random(999)
    fails = 0
    tested = 0
    for trial in range(600):
        n_t = rng.choice([4, 5, 6])
        n_s = rng.choice([2, 3, 4])
        n = n_t + n_s
        arcs = []
        for u in range(n_t):
            for v in range(u + 1, n_t):
                if rng.random() < 0.55:
                    arcs.append((u, v) if rng.random() < 0.5 else (v, u))
        for i in range(n_t, n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    arcs.append((i, j))
        for u in range(n_t):
            for s in range(n_t, n):
                if rng.random() < 0.45:
                    arcs.append((u, s) if rng.random() < 0.5 else (s, u))
        g = Digraph(n, arcs)
        s_mask = sum(1 << i for i in range(n_t, n))
        tested += 1
        f2 = build_f2(g, s_mask)
        t_f2, w_f2 = verify_family_wlqk(g, f2)
        if t_f2 < 0.5 - 1e-7:
            fails += 1
            if fails <= 5:
                t_all, _ = verify_family_wlqk(g, g.all_qks())
                print(
                    f"  F2 FAIL trial={trial} n_t={n_t} n_s={n_s} |F2|={len(f2)} "
                    f"val(F2)={t_f2:.6f} val(all)={t_all:.6f} arcs={g.arcs()}"
                )
    print(f"  Tested {tested} generalized-break digraphs: F2 fails={fails}")


if __name__ == "__main__":
    test_structured_families()
    test_f1_adversarial_search()
    test_f2_generalized_break()
