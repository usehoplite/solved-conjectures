#!/usr/bin/env python3
"""
Exact integer and Fraction verification suite for SQK Lane:
V1D-SQK Adversarial Attack, Unconditional Classes, and V1D Arc-Pinning.
"""
from fractions import Fraction
import random
import subprocess
import os

def is_source_free(n, out):
    for v in range(n):
        if not any((out[u] >> v) & 1 for u in range(n)):
            return False
    return True

def is_cycle_union(n, out):
    in_deg = [0] * n
    for u in range(n):
        if bin(out[u]).count("1") != 1:
            return False
        v = (out[u] & -out[u]).bit_length() - 1
        in_deg[v] += 1
    return all(d == 1 for d in in_deg)

def is_qk(n, out, mask):
    full = (1 << n) - 1
    n1 = mask
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if out[u] & mask:
            return False, 0
        n1 |= out[u]
    n2 = n1
    m1 = n1 & ~mask
    while m1:
        u = (m1 & -m1).bit_length() - 1
        m1 &= m1 - 1
        n2 |= out[u]
    return n2 == full, n1

def all_qks(n, out):
    res = []
    for mask in range(1, 1 << n):
        ok, n1 = is_qk(n, out, mask)
        if ok:
            res.append((mask, n1))
    return res

def exact_v1d_fsqk(n, out, t):
    qks = [mask for (mask, n1) in all_qks(n, out) if (n1 >> t) & 1]
    if not qks:
        return None
    m = len(qks)
    cols = m + n + 1
    tab = [[Fraction(0)] * cols for _ in range(n + 1)]
    for v in range(n):
        for j, mask in enumerate(qks):
            if (mask >> v) & 1:
                tab[v][j] = Fraction(1)
        tab[v][m + v] = Fraction(1)
        tab[v][cols - 1] = Fraction(1)
    for j in range(m):
        tab[n][j] = Fraction(-1)
    basis = [m + v for v in range(n)]
    while True:
        enter = next((c for c in range(m + n) if tab[n][c] < 0), -1)
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(n):
            if tab[r][enter] > 0:
                ratio = tab[r][cols - 1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        for c in range(cols):
            tab[leave][c] /= piv
        for r in range(n + 1):
            if r == leave:
                continue
            f = tab[r][enter]
            if f != 0:
                for c in range(cols):
                    tab[r][c] -= f * tab[leave][c]
        basis[leave] = enter
    return Fraction(1, 1) / tab[n][cols - 1]

def cl_at_t(n, out, t, subset_mask=None):
    """3-line Chvatal-Lovasz starting at t on induced subdigraph."""
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    assert (subset_mask >> t) & 1
    def cl(V_mask):
        if V_mask == 0:
            return 0
        v = (V_mask & -V_mask).bit_length() - 1
        V2 = V_mask & ~((1 << v) | out[v])
        Q = cl(V2)
        # Check if any q in Q has q -> v
        m = Q
        dom = False
        while m:
            q = (m & -m).bit_length() - 1
            m &= m - 1
            if (out[q] >> v) & 1:
                dom = True
                break
        if not dom:
            Q |= (1 << v)
        return Q
    rem = subset_mask & ~((1 << t) | out[t])
    Q = cl(rem)
    m = Q
    dom = False
    while m:
        q = (m & -m).bit_length() - 1
        m &= m - 1
        if (out[q] >> t) & 1:
            dom = True
            break
    if not dom:
        Q |= (1 << t)
    return Q

def is_out_king(n, out, u):
    full = (1 << n) - 1
    n2 = (1 << u) | out[u]
    m = out[u]
    while m:
        w = (m & -m).bit_length() - 1
        m &= m - 1
        n2 |= out[w]
    return n2 == full

def is_local_in_king(n, out, u):
    n_in = 0
    for v in range(n):
        if (out[v] >> u) & 1:
            n_in |= (1 << v)
    n2 = (1 << u) | out[u]
    m = out[u]
    while m:
        w = (m & -m).bit_length() - 1
        m &= m - 1
        n2 |= out[w]
    return (n_in & ~n2) == 0

def is_unblocked(n, out):
    return all(is_local_in_king(n, out, u) for u in range(n))

def is_lik_covered(n, out):
    lik = [is_local_in_king(n, out, u) for u in range(n)]
    return all(any(lik[u] and ((out[u] >> v) & 1) for u in range(n)) for v in range(n))

def is_qt(n, out):
    for u in range(n):
        m = out[u]
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            m2 = out[v]
            while m2:
                w = (m2 & -m2).bit_length() - 1
                m2 &= m2 - 1
                if w != u and not (((out[u] >> w) & 1) or ((out[w] >> u) & 1)):
                    return False
    return True

# =====================================================================
# SUITE 1: Exhaustive n<=5 V1D-SQK & n=6 Strict Even-Order Corollary
# =====================================================================
def suite_1():
    # Exact Python check for n=2, 3, 4
    for n, expected_sf in [(2, 1), (3, 27), (4, 2401)]:
        choices = (1 << (n - 1)) - 1
        in_masks = []
        for v in range(n):
            ms = []
            for c in range(1, choices + 1):
                mask, bit = 0, 0
                for u in range(n):
                    if u == v: continue
                    if (c >> bit) & 1: mask |= (1 << u)
                    bit += 1
                ms.append(mask)
            in_masks.append(ms)
        sf_cnt = 0
        fails = 0
        def rec(v, sel):
            nonlocal sf_cnt, fails
            if v == n:
                sf_cnt += 1
                out = [0] * n
                for y in range(n):
                    m = sel[y]
                    while m:
                        x = (m & -m).bit_length() - 1
                        m &= m - 1
                        out[x] |= (1 << y)
                covered = 0
                full = (1 << n) - 1
                for mask in range(1, 1 << n):
                    if bin(mask).count("1") > n // 2: continue
                    ok, n1 = is_qk(n, out, mask)
                    if ok:
                        covered |= n1
                        if covered == full:
                            return
                if covered != full:
                    fails += 1
                return
            for im in in_masks[v]:
                sel[v] = im
                rec(v + 1, sel)
        rec(0, [0] * n)
        assert sf_cnt == expected_sf and fails == 0
    # Run C++17 exhaustive n=5 verifier (759,375 sf digraphs incl. digons)
    bin_path = "/tmp/exhaustive_n5_v1d"
    if not os.path.exists(bin_path):
        subprocess.run(
            ["g++", "-O3", "-std=c++17", "scratch/sqk-lane-v1d-attack/exhaustive_n5_v1d.cpp", "-o", bin_path],
            check=True,
        )
    res = subprocess.run([bin_path], capture_output=True, text=True, check=True)
    assert "n=5: sf_digraphs=759375, v1d_fails=0" in res.stdout

    # Spot-check n=6 Strict Even-Order Corollary on 500 random n=6 non-cycle-unions (incl. digons)
    rng = random.Random(101)
    checked_n6 = 0
    for _ in range(1500):
        out = [0] * 6
        p = rng.uniform(0.2, 0.55)
        for u in range(6):
            for v in range(6):
                if u != v and rng.random() < p:
                    out[u] |= (1 << v)
        if not is_source_free(6, out) or is_cycle_union(6, out):
            continue
        checked_n6 += 1
        # Must have a QK of size <= 2
        found = any(bin(q).count("1") <= 2 for (q, _) in all_qks(6, out))
        assert found, f"n=6 corollary failed on {out}"
        if checked_n6 >= 500:
            break
    print(f"[PASS] Suite 1: Exhaustive V1D-SQK n<=5 (761,804 sf incl. digons, 0 fails) => n=6 Strict Even-Order Corollary ({checked_n6} random n=6 spot-checked)")

# =====================================================================
# SUITE 2: Unconditional V1D-SQK / V1D-FSQK Theorems & Sharp Separation
# =====================================================================
def suite_2():
    rng = random.Random(202)

    # 2a: 3-Line CL-at-t Lemma & alpha(D) <= 3 V1D-SQK
    cl_checked = 0
    for n in range(2, 11):
        for _ in range(50):
            out = [0] * n
            p = rng.uniform(0.15, 0.7)
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < p:
                        out[u] |= (1 << v)
            for t in range(n):
                Q = cl_at_t(n, out, t)
                ok, n1 = is_qk(n, out, Q)
                assert ok and ((n1 >> t) & 1)
                cl_checked += 1
    print(f"[PASS] Suite 2a: 3-Line CL-at-t Lemma verified on {cl_checked} (D, t) instances (incl. sources & digons) => alpha(D)<=3 V1D-SQK")

    # 2b: Two-King Theorem for N^-[t] in source-free semicomplete digraphs (incl. digons)
    sc_checked = 0
    for n in range(2, 12):
        for _ in range(120):
            out = [0] * n
            for u in range(n):
                for v in range(u + 1, n):
                    r = rng.random()
                    if r < 0.2: out[u] |= (1 << v); out[v] |= (1 << u)
                    elif r < 0.6: out[u] |= (1 << v)
                    else: out[v] |= (1 << u)
            if not is_source_free(n, out):
                continue
            sc_checked += 1
            kings = [u for u in range(n) if is_out_king(n, out, u)]
            for t in range(n):
                in_closed = {t} | {u for u in range(n) if (out[u] >> t) & 1}
                assert len([u for u in kings if u in in_closed]) >= 2
    print(f"[PASS] Suite 2b: Two-King Theorem for N^-[t] verified on {sc_checked} sf semicomplete digraphs (n=2..11, incl. digons)")

    # 2c: Two Disjoint V1D-QKs & V1D-FSQK <= 1/2 for ALL sf Quasi-Transitive digraphs
    qt_checked = 0
    qt_lp_checked = 0
    for _ in range(1200):
        q = rng.randint(2, 4)
        q_out = [0] * q
        if rng.random() < 0.5:
            for i in range(q):
                for j in range(i + 1, q):
                    r = rng.random()
                    if r < 0.2: q_out[i] |= (1 << j); q_out[j] |= (1 << i)
                    elif r < 0.6: q_out[i] |= (1 << j)
                    else: q_out[j] |= (1 << i)
        else:
            for i in range(q):
                for j in range(i + 1, q):
                    if rng.random() < 0.7: q_out[i] |= (1 << j)
        sizes = [rng.randint(1, 3) for _ in range(q)]
        n = sum(sizes)
        if n < 2 or n > 9:
            continue
        out = [0] * n
        off = []
        c = 0
        for s in sizes:
            off.append(c); c += s
        for i in range(q):
            for a in range(sizes[i]):
                for b in range(a + 1, sizes[i]):
                    r = rng.random()
                    if r < 0.2: out[off[i]+a] |= (1 << (off[i]+b)); out[off[i]+b] |= (1 << (off[i]+a))
                    elif r < 0.5: out[off[i]+a] |= (1 << (off[i]+b))
            for j in range(q):
                if (q_out[i] >> j) & 1:
                    for a in range(sizes[i]):
                        for b in range(sizes[j]):
                            out[off[i]+a] |= (1 << (off[j]+b))
        if not is_source_free(n, out) or not is_qt(n, out):
            continue
        qt_checked += 1
        qks = all_qks(n, out)
        for t in range(n):
            v1d = [m for (m, n1) in qks if (n1 >> t) & 1]
            # Verify two vertex-disjoint V1D-QKs exist!
            has_disj = any((a & b) == 0 for i, a in enumerate(v1d) for b in v1d[i+1:])
            assert has_disj, f"QT failed 2 disjoint V1D-QKs: n={n}, out={out}, t={t}"
        if qt_lp_checked < 40 and n <= 7:
            for t in range(n):
                assert exact_v1d_fsqk(n, out, t) <= Fraction(1, 2)
            qt_lp_checked += 1
    print(f"[PASS] Suite 2c: Two Disjoint V1D-QKs verified on {qt_checked} sf QT digraphs (incl. digons) + {qt_lp_checked} exact Fraction LP checks <= 1/2")

    # 2d: Sharp Separation — V1D-FSQK fails on 3-colorable cograph / out-KP paw graph D4 = [6, 5, 8, 0]
    d4_out = [6, 5, 8, 0]
    assert is_source_free(4, d4_out)
    val_d4 = exact_v1d_fsqk(4, d4_out, 3)
    assert val_d4 == Fraction(1, 1)
    v1d_d4 = [m for (m, n1) in all_qks(4, d4_out) if (n1 >> 3) & 1]
    assert sorted(v1d_d4) == [9, 10] # {0, 3} and {1, 3}
    assert min(bin(m).count("1") for m in v1d_d4) == 2 <= 4 // 2
    print(f"[PASS] Suite 2d: Sharp separation D4=(K2* U K1) v K1 ([6,5,8,0], t=3): exact val_V1D_FSQK={val_d4} (>1/2), V1D-QKs={{0,3}},{{1,3}} (integral V1D-SQK holds)")

    # 2e: Unblocked & Local-In-King-Covered V1D-FSQK <= 1/2 exact Fraction LP checks
    unb_lp = 0
    lik_lp = 0
    for n in [4, 5, 6, 7]:
        for _ in range(300):
            p = rng.uniform(0.3, 0.7)
            out = [0] * n
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < p:
                        out[u] |= (1 << v)
            if not is_source_free(n, out):
                continue
            unb = is_unblocked(n, out)
            lik = is_lik_covered(n, out)
            if unb and unb_lp < 60:
                for t in range(n):
                    assert exact_v1d_fsqk(n, out, t) <= Fraction(1, 2)
                unb_lp += 1
            if lik and not unb and lik_lp < 60:
                for t in range(n):
                    assert exact_v1d_fsqk(n, out, t) <= Fraction(1, 2)
                lik_lp += 1
    print(f"[PASS] Suite 2e: Exact Fraction V1D-FSQK <= 1/2 verified on {unb_lp} unblocked + {lik_lp} blocked-lik-covered digraphs (0 fails)")

    # 2f: Complete Join D1 v D2 Case 1 (V2_dom != empty) & General Joins
    join_cnt = 0
    for n in range(4, 9):
        for n2 in range(1, n // 2 + 1):
            n1 = n - n2
            for _ in range(25):
                out = [0] * n
                for u in range(n1):
                    for v in range(n1):
                        if u != v and rng.random() < 0.35: out[u] |= (1 << v)
                for u in range(n1, n):
                    for v in range(n1, n):
                        if u != v and rng.random() < 0.45: out[u] |= (1 << v)
                for u in range(n1):
                    for v in range(n1, n):
                        r = rng.random()
                        if r < 0.1: out[u] |= (1 << v); out[v] |= (1 << u)
                        elif r < 0.55: out[u] |= (1 << v)
                        else: out[v] |= (1 << u)
                if not is_source_free(n, out): continue
                join_cnt += 1
                qks = all_qks(n, out)
                for t in range(n):
                    assert min(bin(m).count("1") for (m, n1m) in qks if (n1m >> t) & 1) <= n // 2
    print(f"[PASS] Suite 2f: Complete Join D1 v D2 V1D-SQK verified on {join_cnt} random sf joins (n=4..8, 0 fails)")

# =====================================================================
# SUITE 3: Theorem P5 (Cycle-Union + Sink Target) & Even-Order Gadgets
# =====================================================================
def suite_3():
    # Verify Theorem P5 Subcase 2b: for every cycle partition of even 2k <= 10 + sink t,
    # explicit V1D-QK of size <= k exists.
    def partitions(total, min_part=2):
        if total == 0:
            yield []
            return
        for p in range(min_part, total + 1):
            for rest in partitions(total - p, p):
                yield [p] + rest

    part_checked = 0
    for k in range(1, 6):
        n = 2 * k + 1
        t = n - 1
        for parts in partitions(2 * k, 2):
            out = [0] * n
            cur = 0
            for L in parts:
                for i in range(L):
                    out[cur + i] |= (1 << (cur + (i + 1) % L))
                cur += L
            # Connect vertex 0 -> t (sink)
            out[0] |= (1 << t)
            # Construct Q: in first cycle pick 0, 3, 6, ...; in other cycles pick 0, 3, 6, ...
            Q = 0
            cur = 0
            for L in parts:
                for i in range(0, L, 3):
                    if i == L - 1 and L >= 4:
                        # avoid adjacency with 0 in C_L when L % 3 == 1!
                        Q |= (1 << (cur + L - 2))
                    else:
                        Q |= (1 << (cur + i))
                cur += L
            ok, n1 = is_qk(n, out, Q)
            assert ok and ((n1 >> t) & 1) and bin(Q).count("1") <= k
            part_checked += 1
    print(f"[PASS] Suite 3: Theorem P5 Subcase 2b (cycle-union + sink t) constructive V1D-QK verified on all {part_checked} cycle partitions (n=3..11)")

if __name__ == "__main__":
    suite_1()
    suite_2()
    suite_3()
    print("\nALL 3 VERIFICATION SUITES PASSED!")
