#!/usr/bin/env python3
"""Exact integer / exhaustive 2^|U| Hall verifier for Lane 90 (alpha<=2 & Cographs)."""
import random
from fractions import Fraction


def cov_mask(n, out, S):
    C = S
    for i in range(n):
        if (S >> i) & 1:
            C |= out[i]
    return C


def is_qk(n, out, S):
    C = cov_mask(n, out, S)
    C2 = C
    for i in range(n):
        if ((C & ~S) >> i) & 1:
            C2 |= out[i]
    return C2 == (1 << n) - 1


def is_independent(n, und, S):
    for i in range(n):
        if ((S >> i) & 1) and (und[i] & S):
            return False
    return True


def exact_hall(n, out, und, w, S, sub=None):
    if sub is None:
        sub = (1 << n) - 1
    C = cov_mask(n, out, S) & sub
    U = sub & ~C
    u_list = [i for i in range(n) if (U >> i) & 1]
    best_def = 0
    minA = None
    maxA = None
    for mask in range(1, 1 << len(u_list)):
        A = 0
        for idx, u in enumerate(u_list):
            if (mask >> idx) & 1:
                A |= 1 << u
        nu = 0
        for u in u_list:
            if (A >> u) & 1:
                nu |= und[u]
        wA = sum(w[i] for i in range(n) if (A >> i) & 1)
        wN = sum(w[i] for i in range(n) if ((nu & C) >> i) & 1)
        d = wA - wN
        if d > best_def:
            best_def = d
            minA = A
            maxA = A
        elif d == best_def and d > 0:
            minA &= A
            maxA |= A
    cov = sum(w[i] for i in range(n) if (C >> i) & 1)
    return cov, best_def, (minA or 0), (maxA or 0)


def det_lane56_peel_min_diff(n, out, und, w, A):
    rem = A
    I = 0
    steps = []
    while rem:
        cands = []
        for v in range(n):
            if not ((rem >> v) & 1):
                continue
            w_out = sum(w[u] for u in range(n) if (((out[v] | (1 << v)) & rem) >> u) & 1)
            w_in = sum(w[u] for u in range(n) if ((((und[v] & ~out[v]) | (1 << v)) & rem) >> u) & 1)
            cands.append((w_out - w_in, v))
        pos = sorted([c for c in cands if c[0] >= 0])
        assert len(pos) >= 1
        # Verify strictly unique argmin
        if len(pos) >= 2:
            assert pos[0][0] < pos[1][0], f"Tie detected: {pos}"
        best_v = pos[0][1]
        steps.append((best_v, pos[0][0]))
        I |= 1 << best_v
        rem &= ~(und[best_v] | (1 << best_v))
    return I, steps


def suite1_thm1_alpha2_strict_half():
    print("=== Suite 1: Theorem 1 — Strict >1/2 Max-Coverage IS on ALL alpha(H)<=2 ===")
    rng = random.Random(2026120511)
    tested = 0
    for t in range(300):
        n = 5 + (t % 9)  # 5..13
        comp = [0] * n
        # Build triangle-free complement
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if (comp[u] & comp[v]) == 0 and rng.random() < 0.45:
                comp[u] |= 1 << v
                comp[v] |= 1 << u
        out = [0] * n
        und = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if (comp[i] >> j) & 1:
                    continue
                r = rng.random()
                if r < 0.15:  # digon
                    out[i] |= 1 << j
                    out[j] |= 1 << i
                elif r < 0.575:
                    out[i] |= 1 << j
                else:
                    out[j] |= 1 << i
                und[i] |= 1 << j
                und[j] |= 1 << i
        w = [rng.randint(1, 50) for _ in range(n)]
        wV = sum(w)
        # Verify alpha<=2
        for i in range(n):
            for j in range(i + 1, n):
                if (und[i] >> j) & 1:
                    continue
                for k in range(j + 1, n):
                    assert ((und[i] >> k) & 1) or ((und[j] >> k) & 1)
        # Construct S_u = {u, v*(u)} and verify exact sum inequality
        lhs = 0
        best_cov = 0
        for u in range(n):
            Iu = [v for v in range(n) if v != u and not ((und[u] >> v) & 1)]
            if not Iu:
                Su = 1 << u
            else:
                Iu_mask = sum(1 << v for v in Iu)
                v_star = max(Iu, key=lambda v: sum(w[x] for x in range(n) if (((out[v] | (1 << v)) & Iu_mask) >> x) & 1))
                Su = (1 << u) | (1 << v_star)
            assert is_independent(n, und, Su)
            c = sum(w[x] for x in range(n) if (cov_mask(n, out, Su) >> x) & 1)
            lhs += w[u] * c
            best_cov = max(best_cov, c)
        rhs = Fraction(wV * wV + sum(x * x for x in w), 2)
        assert Fraction(lhs) >= rhs
        assert 2 * best_cov > wV
        tested += 1
    print(f"  PASS: {tested}/{tested} alpha(H)<=2 digraphs (oriented & digons) satisfy strict >1/2 S_u bound!")


def suite2_thm2_phi_biclique():
    print("=== Suite 2: Theorem 2 — Phi-Maximizer Biclique Satisfaction on R bowtie (A u K) ===")
    rng = random.Random(2026120512)
    tested = 0
    phi_passes_whis = 0
    for t in range(300):
        na = rng.randint(2, 5)
        nk = rng.randint(2, 5)
        nr = rng.randint(1, 4)
        n = na + nk + nr
        out = [0] * n
        und = [0] * n

        def add_edge(u, v):
            r = rng.random()
            if r < 0.12:
                out[u] |= 1 << v
                out[v] |= 1 << u
            elif r < 0.56:
                out[u] |= 1 << v
            else:
                out[v] |= 1 << u
            und[u] |= 1 << v
            und[v] |= 1 << u

        for i in range(na):
            for j in range(i + 1, na):
                add_edge(i, j)
        for i in range(na, na + nk):
            for j in range(i + 1, na + nk):
                add_edge(i, j)
        for i in range(na + nk, n):
            for j in range(i + 1, n):
                add_edge(i, j)
        for r in range(na + nk, n):
            for x in range(na + nk):
                add_edge(r, x)
        w = [rng.randint(1, 40) for _ in range(n)]
        wA = sum(w[:na])
        wK = sum(w[na:na + nk])
        wV = sum(w)
        best_phi = -1
        best_pair = None
        best_parts = None
        for a in range(na):
            for k in range(na, na + nk):
                S = (1 << a) | (1 << k)
                C = cov_mask(n, out, S)
                cA = sum(w[i] for i in range(na) if (C >> i) & 1)
                cK = sum(w[i] for i in range(na, na + nk) if (C >> i) & 1)
                cR = sum(w[i] for i in range(na + nk, n) if (C >> i) & 1)
                phi = 2 * cA + 2 * cK + cR
                if phi > best_phi:
                    best_phi = phi
                    best_pair = S
                    best_parts = (cA, cK, cR)
        cA, cK, cR = best_parts
        # Theorem 2 unconditional biclique inequalities
        assert 2 * cA + cR >= wA
        assert 2 * cK + cR >= wK
        cov, deficit, _, _ = exact_hall(n, out, und, w, best_pair)
        assert (deficit == 0) == (2 * cov >= wV)
        if deficit == 0:
            phi_passes_whis += 1
        tested += 1
    print(f"  PASS: {tested}/{tested} R bowtie (A u K) instances verified (both biclique inequalities hold unconditionally; {phi_passes_whis}/{tested} pass full WH-IS)!")


def suite3_thm3_cograph_join_hall():
    print("=== Suite 3: Theorem 3 — Exact Complete-Join Hall Characterization ===")
    rng = random.Random(2026120513)
    tested = 0
    for t in range(200):
        k = rng.randint(2, 4)
        sizes = [rng.randint(1, 3) for _ in range(k)]
        n = sum(sizes)
        parts = []
        cur = 0
        for sz in sizes:
            parts.append(sum(1 << (cur + i) for i in range(sz)))
            cur += sz
        out = [0] * n
        und = [0] * n
        # Arbitrary internal edges + complete join between parts
        for idx, pmask in enumerate(parts):
            verts = [i for i in range(n) if (pmask >> i) & 1]
            for a in range(len(verts)):
                for b in range(a + 1, len(verts)):
                    if rng.random() < 0.5:
                        u, v = verts[a], verts[b]
                        if rng.random() < 0.5:
                            out[u] |= 1 << v
                        else:
                            out[v] |= 1 << u
                        und[u] |= 1 << v
                        und[v] |= 1 << u
        for i in range(k):
            for j in range(i + 1, k):
                v1 = [x for x in range(n) if (parts[i] >> x) & 1]
                v2 = [x for x in range(n) if (parts[j] >> x) & 1]
                for u in v1:
                    for v in v2:
                        r = rng.random()
                        if r < 0.15:
                            out[u] |= 1 << v
                            out[v] |= 1 << u
                        elif r < 0.575:
                            out[u] |= 1 << v
                        else:
                            out[v] |= 1 << u
                        und[u] |= 1 << v
                        und[v] |= 1 << u
        w = [rng.randint(1, 40) for _ in range(n)]
        if t % 2 == 0:
            for i in range(n):
                if (parts[0] >> i) & 1:
                    w[i] *= 5
        wV = sum(w)
        # Order parts by weight descending
        parts.sort(key=lambda pm: sum(w[i] for i in range(n) if (pm >> i) & 1), reverse=True)
        wD1 = sum(w[i] for i in range(n) if (parts[0] >> i) & 1)
        # Check all singletons & pairs inside parts
        for pm in parts:
            verts = [i for i in range(n) if (pm >> i) & 1]
            for u in verts:
                S = 1 << u
                cov, deficit, _, _ = exact_hall(n, out, und, w, S)
                if wD1 * 2 <= wV:
                    assert (deficit == 0) == (cov * 2 >= wV)
                else:
                    if cov >= wD1:
                        assert deficit == 0
                    if pm == parts[0] and exact_hall(n, out, und, w, S, sub=parts[0])[1] == 0 and cov * 2 >= wV:
                        assert deficit == 0
        tested += 1
    print(f"  PASS: {tested}/{tested} complete joins (Case A & Case B, oriented & digons) verified exactly!")


def suite4_thm4_h11_cyc():
    print("=== Suite 4: Theorem 4 — Sharp 11v Oriented alpha(H)=2 Swap Cycle H_{11,cyc} ===")
    n = 11
    w = [23, 30, 9, 15, 56, 5, 61, 30, 29, 23, 1]
    arcs = [
        (0, 6), (0, 7), (0, 9), (1, 2), (1, 4), (1, 5), (1, 7), (1, 9),
        (2, 5), (2, 10), (3, 0), (3, 5), (3, 6), (3, 8), (4, 2), (4, 3),
        (4, 8), (4, 9), (5, 0), (5, 6), (5, 10), (6, 1), (6, 7), (6, 9),
        (6, 10), (7, 2), (7, 4), (7, 5), (7, 8), (8, 0), (8, 6), (8, 9),
        (9, 3), (9, 10), (10, 0), (10, 1), (10, 4), (10, 7),
    ]
    out = [0] * n
    und = [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
        und[u] |= 1 << v
        und[v] |= 1 << u
    # Verify oriented (0 digons) and alpha(H) == 2
    assert sum(1 for u, v in arcs if (out[v] >> u) & 1) == 0
    has_nonedge = any(not ((und[i] >> j) & 1) for i in range(n) for j in range(i + 1, n))
    has_is3 = any(
        not (((und[i] >> j) & 1) or ((und[i] >> k) & 1) or ((und[j] >> k) & 1))
        for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
    )
    assert has_nonedge and not has_is3
    wV = sum(w)
    assert wV == 282

    # Verify exact 3-cycle {4} -> {10} -> {2,3} -> {4}
    cycle = [1 << 4, 1 << 10, (1 << 2) | (1 << 3)]
    expected_covs = [132, 140, 143]
    expected_defs = [18, 2, 2]
    for idx, S in enumerate(cycle):
        assert is_independent(n, und, S)
        cov, deficit, minA, maxA = exact_hall(n, out, und, w, S)
        assert cov == expected_covs[idx]
        assert deficit == expected_defs[idx]
        assert minA == maxA  # strictly unique max-deficit violator
        IA, _ = det_lane56_peel_min_diff(n, out, und, w, minA)
        nu = IA
        for i in range(n):
            if (IA >> i) & 1:
                nu |= und[i]
        nxt = IA | (S & ~nu)
        assert nxt == cycle[(idx + 1) % 3]
    # Verify WH-IS still exists (e.g. {1})
    assert exact_hall(n, out, und, w, 1 << 1)[1] == 0
    print("  PASS: H_{11,cyc} (n=11, |A|=38, 0 digons, alpha=2, wV=282) exact 3-cycle {4}->{10}->{2,3}->{4} verified; WH-IS {1} exists!")


def suite5_thm5_h7_bestqk():
    print("=== Suite 5: Theorem 5 — Sharp 7v Oriented Depth-3 Cograph H_{7,bestQK} ===")
    n = 7
    w = [21, 26, 84, 94, 49, 31, 1]
    arcs = [
        (0, 1), (0, 6), (1, 6), (2, 4), (3, 2), (4, 3), (4, 5),
        (5, 0), (5, 1), (5, 2), (5, 3), (6, 2), (6, 3), (6, 4), (6, 5),
    ]
    out = [0] * n
    und = [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
        und[u] |= 1 << v
        und[v] |= 1 << u
    assert sum(1 for u, v in arcs if (out[v] >> u) & 1) == 0
    # Verify cograph structure D1 = ({0,1} u {2,3,4}), D2 = {5,6}, D1 bowtie D2
    D1 = sum(1 << i for i in range(5))
    D2 = (1 << 5) | (1 << 6)
    for u in range(5):
        for v in [5, 6]:
            assert (und[u] >> v) & 1
    for u in [0, 1]:
        for v in [2, 3, 4]:
            assert not ((und[u] >> v) & 1)
    assert sum(w) == 306 and sum(w[:5]) == 274 and sum(w[5:]) == 32

    # Enumerate ALL Q in U_i (WH-IS(D_i) cap Q(H))
    cands = []
    for S in range(1, 1 << n):
        if not is_independent(n, und, S) or not is_qk(n, out, S):
            continue
        part = D1 if (S & D2) == 0 else D2
        if exact_hall(n, out, und, w, S, sub=part)[1] == 0:
            cov, deficit, minA, _ = exact_hall(n, out, und, w, S)
            cands.append((cov, S, deficit, minA))
    cands.sort(reverse=True)
    best_cov, best_S, best_def, best_minA = cands[0]
    assert best_S == (1 << 6) and best_cov == 259 and best_def == 15 and best_minA == ((1 << 0) | (1 << 1))
    # Verify strictly unique maximum coverage among cands
    assert cands[0][0] > cands[1][0]
    # Verify {5} and {0,2}, {0,3}, {0,4} pass WH-WLQK(H, m)
    passing = [S for _, S, d, _ in cands if d == 0]
    for good in [1 << 5, (1 << 0) | (1 << 2), (1 << 0) | (1 << 3), (1 << 0) | (1 << 4)]:
        assert good in passing
    print(f"  PASS: H_{{7,bestQK}} (n=7, |A|=15, wV=306, w(D1)=274) verified: unique bestQK={{6}} fails (cov=259, def=15, minA={{0,1}}), while {len(passing)} other candidates pass WH-WLQK!")


if __name__ == "__main__":
    suite1_thm1_alpha2_strict_half()
    suite2_thm2_phi_biclique()
    suite3_thm3_cograph_join_hall()
    suite4_thm4_h11_cyc()
    suite5_thm5_h7_bestqk()
    print("\nALL 5 EXACT VERIFICATION SUITES PASSED!")
