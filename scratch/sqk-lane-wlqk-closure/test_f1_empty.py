#!/usr/bin/env python3
"""Search for digraphs where F1(D) = { {v} U Q(M(v)) } is empty or has val(F1(D)) < 1/2."""

from __future__ import annotations
import itertools
import random
from wlqk_lab import Digraph, circulant, verify_family_wlqk
from stress_tests import build_f1


def seed0_has_f1(g: Digraph) -> bool:
    mv = g.non_neighbors(1)
    sub, verts = g.induced(mv)
    for q_sub in sub.all_qks():
        q_orig = 1
        for i, orig_u in enumerate(verts):
            if (q_sub >> i) & 1:
                q_orig |= (1 << orig_u)
        if g.is_qk(q_orig):
            return True
    return False


def scan_circulants() -> None:
    print("=== Scanning oriented circulants up to n=18 for EMPTY F1(D) ===")
    found = 0
    for n in range(7, 19):
        half = (n - 1) // 2
        for deg in range(2, half + 1):
            m_size = n - 1 - 2 * deg
            if m_size < 3 or m_size > 9:
                continue
            pairs = list(range(1, half + 1))
            cnt = 0
            for chosen in itertools.combinations(pairs, deg):
                for signs in itertools.product((0, 1), repeat=deg):
                    if signs[0] == 1:
                        continue
                    gens = [s if sg == 0 else n - s for s, sg in zip(chosen, signs)]
                    cnt += 1
                    if cnt > 400:
                        break
                    g = circulant(n, gens)
                    if not seed0_has_f1(g):
                        print(f"  FOUND EMPTY F1!! C_{n}{gens} (|M(0)|={m_size}, indom={len(g.in_domination_pairs())})")
                        found += 1
                        if found >= 5:
                            return
                if cnt > 400:
                    break
    print(f"  Total empty-F1 circulants found: {found}")


def scan_cayley_z3_zm() -> None:
    print("\n=== Scanning Cayley digraphs on Z_m x Z_3 (m=3,4,5) for EMPTY F1(D) ===")
    found = 0
    for m in (3, 4, 5):
        n = 3 * m
        elems = [(a, b) for a in range(m) for b in range(3) if not (a == 0 and b == 0)]
        pairs = []
        seen = set()
        for a, b in elems:
            if (a, b) in seen:
                continue
            inv = ((-a) % m, (-b) % 3)
            if inv == (a, b):
                continue
            seen.add((a, b))
            seen.add(inv)
            pairs.append(((a, b), inv))
        rng = random.Random(m * 100 + 7)
        for _ in range(1500):
            gens = [(0, 1)]
            for p0, p1 in pairs:
                if p0 == (0, 1) or p1 == (0, 1):
                    continue
                r = rng.random()
                if r < 0.3:
                    gens.append(p0)
                elif r < 0.6:
                    gens.append(p1)
            m_size = n - 1 - 2 * len(gens)
            if m_size < 3 or m_size > 9:
                continue
            arcs = []
            for a in range(m):
                for b in range(3):
                    u = a * 3 + b
                    for da, db in gens:
                        v = ((a + da) % m) * 3 + ((b + db) % 3)
                        arcs.append((u, v))
            g = Digraph(n, arcs)
            if not seed0_has_f1(g):
                print(f"  FOUND EMPTY F1!! Cayley(Z_{m}xZ_3, {gens}) (n={n}, |M(0)|={m_size}, indom={len(g.in_domination_pairs())})")
                found += 1
                if found >= 5:
                    return
    print(f"  Total empty-F1 Cayley(Z_m x Z_3) found: {found}")


def test_triangle_nonneighborhoods() -> None:
    print("\n=== Testing orientations of complement(Q_3) (n=8) and complement(Petersen) (n=10) ===")
    rng = random.Random(555)
    q3_nonedges = set()
    for u in range(8):
        for b in range(3):
            v = u ^ (1 << b)
            q3_nonedges.add((min(u, v), max(u, v)))
    q3_edges = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u, v) not in q3_nonedges]
    print(f"  Testing 5000 random orientations of complement(Q_3) (n=8, |E|={len(q3_edges)})...")
    min_f1_val = 1.0
    empty_cnt = 0
    lt_half_cnt = 0
    for _ in range(5000):
        arcs = [(u, v) if rng.random() < 0.5 else (v, u) for u, v in q3_edges]
        g = Digraph(8, arcs)
        f1 = build_f1(g)
        if not f1:
            empty_cnt += 1
            if empty_cnt <= 3:
                print(f"  EMPTY F1 on complement(Q_3)!! indom={len(g.in_domination_pairs())} arcs={g.arcs()}")
        else:
            t, w = verify_family_wlqk(g, f1)
            if t < min_f1_val:
                min_f1_val = t
            if t < 0.5 - 1e-7:
                lt_half_cnt += 1
                if lt_half_cnt <= 3:
                    t_all, _ = verify_family_wlqk(g, g.all_qks())
                    print(
                        f"  F1 < 1/2 on complement(Q_3)!! val(F1)={t:.6f} val(all)={t_all:.6f} "
                        f"|F1|={len(f1)} indom={len(g.in_domination_pairs())} arcs={g.arcs()} w={[round(x,3) for x in w]}"
                    )
    print(f"  complement(Q_3) results: empty={empty_cnt}, val<1/2={lt_half_cnt}, min_val={min_f1_val:.6f}")

    pet_nonedges = set()
    for i in range(5):
        for u, v in [(i, (i + 1) % 5), (i, 5 + i), (5 + i, 5 + (i + 2) % 5)]:
            pet_nonedges.add((min(u, v), max(u, v)))
    pet_edges = [(u, v) for u in range(10) for v in range(u + 1, 10) if (u, v) not in pet_nonedges]
    print(f"  Testing 2000 random orientations of complement(Petersen) (n=10, |E|={len(pet_edges)})...")
    min_f1_val = 1.0
    empty_cnt = 0
    lt_half_cnt = 0
    for _ in range(2000):
        arcs = [(u, v) if rng.random() < 0.5 else (v, u) for u, v in pet_edges]
        g = Digraph(10, arcs)
        f1 = build_f1(g)
        if not f1:
            empty_cnt += 1
            if empty_cnt <= 3:
                print(f"  EMPTY F1 on complement(Petersen)!! indom={len(g.in_domination_pairs())} arcs={g.arcs()}")
        else:
            t, w = verify_family_wlqk(g, f1)
            if t < min_f1_val:
                min_f1_val = t
            if t < 0.5 - 1e-7:
                lt_half_cnt += 1
                if lt_half_cnt <= 3:
                    t_all, _ = verify_family_wlqk(g, g.all_qks())
                    print(
                        f"  F1 < 1/2 on complement(Petersen)!! val(F1)={t:.6f} val(all)={t_all:.6f} "
                        f"|F1|={len(f1)} indom={len(g.in_domination_pairs())} arcs={g.arcs()} w={[round(x,3) for x in w]}"
                    )
    print(f"  complement(Petersen) results: empty={empty_cnt}, val<1/2={lt_half_cnt}, min_val={min_f1_val:.6f}")


if __name__ == "__main__":
    scan_circulants()
    scan_cayley_z3_zm()
    test_triangle_nonneighborhoods()
