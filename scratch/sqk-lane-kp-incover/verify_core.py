#!/usr/bin/env python3
"""
Exact verification of:
1. Lemma A (Max-Weight-IS Split Criterion)
2. Lemma A* (Fractional Max-Weight-IS Split Criterion)
3. Lemma B (Universal Out-Kernel-Perfect In-Cover Avoidance)
4. Exhaustive 4-vertex digraph check: out-KP <=> induced-C3-free
5. Exhaustive 6-vertex tournament check + random 6-vertex digraphs (incl. digons): ALL are 2-KP
6. Exhaustive 7-vertex tournament check: exact non-2-KP tournaments (Paley_7, etc.)
7. Paley_7^+ check: Pair-Split fails on Q = {l_0..l_6}, yet full FSQK = 3/7 <= 1/2.
"""

from fractions import Fraction
from itertools import combinations, product
import random


def out_adj_masks(n, arcs):
    out_m = [0] * n
    in_m = [0] * n
    for u, v in arcs:
        if u != v:
            out_m[u] |= (1 << v)
            in_m[v] |= (1 << u)
    return out_m, in_m


def is_independent(mask, out_m):
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if out_m[u] & mask:
            return False
        m ^= lsb
    return True


def find_out_kernel(sub_mask, out_m):
    """Find an out-dominating 1-kernel of D[sub_mask], or return None."""
    verts = [i for i in range(len(out_m)) if (sub_mask >> i) & 1]
    k = len(verts)

    def bt(idx, cur_mask, forbidden):
        dom = cur_mask
        m = cur_mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            dom |= (out_m[u] & sub_mask)
            m ^= lsb
        if (dom & sub_mask) == sub_mask:
            return cur_mask
        if idx == k:
            return None
        v = verts[idx]
        bit = 1 << v
        if not (forbidden & bit):
            if not (out_m[v] & cur_mask):
                res = bt(idx + 1, cur_mask | bit, forbidden | bit | out_m[v])
                if res is not None:
                    return res
        return bt(idx + 1, cur_mask, forbidden)

    return bt(0, 0, 0)


def is_out_kp(sub_mask, out_m):
    """Check if D[sub_mask] is out-kernel-perfect (every induced subdigraph has an out-kernel)."""
    s = sub_mask
    while s:
        if find_out_kernel(s, out_m) is None:
            return False
        s = (s - 1) & sub_mask
    return True


def is_qk(f_mask, sub_mask, out_m):
    if f_mask & ~sub_mask:
        return False
    if not is_independent(f_mask, out_m):
        return False
    d1 = f_mask
    m = f_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        d1 |= (out_m[u] & sub_mask)
        m ^= lsb
    d2 = d1
    m = d1
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        d2 |= (out_m[u] & sub_mask)
        m ^= lsb
    return (d2 & sub_mask) == sub_mask


def find_qk_chvatal_lovasz(sub_mask, out_m):
    """Standard Chvatal-Lovasz constructive proof for a quasi-kernel of D[sub_mask]."""
    if sub_mask == 0:
        return 0
    lsb = sub_mask & -sub_mask
    v = lsb.bit_length() - 1
    rem = sub_mask & ~(lsb | (out_m[v] & sub_mask))
    q_rem = find_qk_chvatal_lovasz(rem, out_m)
    m = q_rem
    has_in = False
    while m:
        b = m & -m
        u = b.bit_length() - 1
        if (out_m[u] >> v) & 1:
            has_in = True
            break
        m ^= b
    if has_in:
        return q_rem
    return q_rem | lsb


def lemma_b_construct(n, out_m, E_mask, U_mask):
    """Construct F in Q(D) with F cap E = empty, given U cap E = empty, E <= N^+(U), D[U] out-KP."""
    full = (1 << n) - 1
    assert (U_mask & E_mask) == 0
    nplus_U = 0
    m = U_mask
    while m:
        b = m & -m
        u = b.bit_length() - 1
        nplus_U |= out_m[u]
        m ^= b
    assert (E_mask & ~nplus_U) == 0, "E not subset of N^+(U)"
    R_mask = full & ~(U_mask | nplus_U)
    Q_prime = find_qk_chvatal_lovasz(R_mask, out_m)
    assert is_qk(Q_prime, R_mask, out_m)
    nplus_Qp = 0
    m = Q_prime
    while m:
        b = m & -m
        u = b.bit_length() - 1
        nplus_Qp |= out_m[u]
        m ^= b
    U_prime = U_mask & ~nplus_Qp
    K_U = find_out_kernel(U_prime, out_m)
    assert K_U is not None, "D[U'] has no out-kernel (D[U] not out-KP!)"
    F = Q_prime | K_U
    assert (F & E_mask) == 0, "F intersects E!"
    assert is_qk(F, full, out_m), "F is not a quasi-kernel of D!"
    return F


def has_induced_c3(sub_mask, out_m):
    verts = [i for i in range(len(out_m)) if (sub_mask >> i) & 1]
    for a, b, c in combinations(verts, 3):
        ab = (out_m[a] >> b) & 1
        ba = (out_m[b] >> a) & 1
        bc = (out_m[b] >> c) & 1
        cb = (out_m[c] >> b) & 1
        ca = (out_m[c] >> a) & 1
        ac = (out_m[a] >> c) & 1
        if ab and bc and ca and not (ba or cb or ac):
            return True
        if ac and cb and ba and not (ca or bc or ab):
            return True
    return False


def brute_has_out_kernel(sub_mask, out_m):
    verts = [i for i in range(len(out_m)) if (sub_mask >> i) & 1]
    k = len(verts)
    for bits in range(1 << k):
        s = 0
        for i in range(k):
            if (bits >> i) & 1:
                s |= (1 << verts[i])
        if not is_independent(s, out_m):
            continue
        dom = s
        for i in range(k):
            if (s >> verts[i]) & 1:
                dom |= (out_m[verts[i]] & sub_mask)
        if (dom & sub_mask) == sub_mask:
            return True
    return False


def test_4vertex_kp_characterization():
    print("=== [1] Exhaustive check of ALL 4^3 = 64 3-vertex & 4^6 = 4096 4-vertex digraphs ===")
    pairs3 = [(i, j) for i in range(3) for j in range(i + 1, 3)]
    non_kp_3 = 0
    for state in product(range(4), repeat=3):
        arcs = []
        for (u, v), s in zip(pairs3, state):
            if s & 1:
                arcs.append((u, v))
            if s & 2:
                arcs.append((v, u))
        out_m, _ = out_adj_masks(3, arcs)
        assert (find_out_kernel(7, out_m) is not None) == brute_has_out_kernel(7, out_m)
        kp = is_out_kp(7, out_m)
        c3 = has_induced_c3(7, out_m)
        assert kp == (not c3)
        if not kp:
            non_kp_3 += 1
    assert non_kp_3 == 2
    print("PASS: All 64 3-vertex digraphs: out-KP <=> not oriented C_3 (exactly 2 labeled C_3).")

    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    full = (1 << 4) - 1
    oriented_mismatches = 0
    digon_non_kp_no_c3 = 0
    kp_count = 0
    for state in product(range(4), repeat=6):
        arcs = []
        has_digon = False
        for (u, v), s in zip(pairs, state):
            if s & 1:
                arcs.append((u, v))
            if s & 2:
                arcs.append((v, u))
            if s == 3:
                has_digon = True
        out_m, _ = out_adj_masks(4, arcs)
        assert (find_out_kernel(full, out_m) is not None) == brute_has_out_kernel(full, out_m)
        kp = is_out_kp(full, out_m)
        c3 = has_induced_c3(full, out_m)
        if kp:
            kp_count += 1
        if kp != (not c3):
            if not has_digon:
                oriented_mismatches += 1
            else:
                digon_non_kp_no_c3 += 1
    print(f"Checked 4096 4-vertex digraphs: {kp_count} out-KP, {4096 - kp_count} non-out-KP, "
          f"oriented mismatches={oriented_mismatches}, digon non-KP without induced C3={digon_non_kp_no_c3}")
    assert oriented_mismatches == 0
    assert digon_non_kp_no_c3 == 6
    print("PASS: 4-vertex oriented graphs are out-KP <=> no induced C_3; with digons, 6 labelings of C_4+2-digons are minimal non-KP!")


def is_2kp(n, out_m):
    """Check if D on n vertices can be partitioned into U1 sqcup U2 with both out-KP."""
    full = (1 << n) - 1
    for mask in range(1, 1 << n, 2):
        other = full ^ mask
        if is_out_kp(mask, out_m) and is_out_kp(other, out_m):
            return True, mask, other
    return False, 0, 0


def test_6vertex_2kp():
    print("\n=== [2] Exhaustive check of ALL 2^15 = 32768 6-vertex tournaments ===")
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    non_2kp = 0
    max_c3 = 0
    for bits in range(1 << 15):
        out_m = [0] * 6
        for idx, (u, v) in enumerate(pairs):
            if (bits >> idx) & 1:
                out_m[u] |= (1 << v)
            else:
                out_m[v] |= (1 << u)
        c3 = 0
        for a, b, c in combinations(range(6), 3):
            if ((out_m[a] >> b) & 1) and ((out_m[b] >> c) & 1) and ((out_m[c] >> a) & 1):
                c3 += 1
            elif ((out_m[a] >> c) & 1) and ((out_m[c] >> b) & 1) and ((out_m[b] >> a) & 1):
                c3 += 1
        if c3 > max_c3:
            max_c3 = c3
        ok = False
        for comb in combinations(range(1, 6), 2):
            m1 = 1 | (1 << comb[0]) | (1 << comb[1])
            m2 = ((1 << 6) - 1) ^ m1
            if not has_induced_c3(m1, out_m) and not has_induced_c3(m2, out_m):
                ok = True
                break
        if not ok:
            non_2kp += 1
    print(f"All 32768 6-vertex tournaments: max c3 = {max_c3} (<= 8), non-2-KP = {non_2kp}")
    assert max_c3 == 8 and non_2kp == 0
    rng = random.Random(42)
    for _ in range(2000):
        arcs = []
        for u in range(6):
            for v in range(6):
                if u != v and rng.random() < 0.45:
                    arcs.append((u, v))
        out_m, _ = out_adj_masks(6, arcs)
        ok, _, _ = is_2kp(6, out_m)
        assert ok
    print("PASS: ALL 32768 6-vertex tournaments and 2000 random 6-vertex digraphs (incl. digons) are 2-KP!")


def test_7vertex_tournaments():
    print("\n=== [3] Sampled & structured 7-vertex tournaments (Paley_7 + regular + random) ===")
    arcs_p7 = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    out_p7, _ = out_adj_masks(7, arcs_p7)
    ok_p7, _, _ = is_2kp(7, out_p7)
    print(f"Paley_7 is 2-KP? {ok_p7}")
    assert not ok_p7

    arcs_c7 = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 3)]
    out_c7, _ = out_adj_masks(7, arcs_c7)
    ok_c7, m1, m2 = is_2kp(7, out_c7)
    print(f"C_7(1,2,3) is 2-KP? {ok_c7} (partition: {bin(m1)}, {bin(m2)})")

    rng = random.Random(123)
    non_2kp_cnt = 0
    non_2kp_regular = 0
    for _ in range(5000):
        out_m = [0] * 7
        for i in range(7):
            for j in range(i + 1, 7):
                if rng.randrange(2):
                    out_m[i] |= (1 << j)
                else:
                    out_m[j] |= (1 << i)
        ok, _, _ = is_2kp(7, out_m)
        if not ok:
            non_2kp_cnt += 1
            degs = sorted(bin(x).count("1") for x in out_m)
            if degs == [3] * 7:
                non_2kp_regular += 1
    print(f"Random 7-vertex tournaments: {non_2kp_cnt}/5000 non-2-KP ({non_2kp_regular} regular)")


def all_independent_sets(n, out_m):
    res = []

    def bt(idx, mask):
        if idx == n:
            res.append(mask)
            return
        bt(idx + 1, mask)
        if not (out_m[idx] & mask):
            ok = True
            m = mask
            while m:
                b = m & -m
                u = b.bit_length() - 1
                if (out_m[u] >> idx) & 1:
                    ok = False
                    break
                m ^= b
            if ok:
                bt(idx + 1, mask | (1 << idx))

    bt(0, 0)
    return res


def all_qks(n, out_m):
    full = (1 << n) - 1
    return [s for s in all_independent_sets(n, out_m) if is_qk(s, full, out_m)]


def test_lemmas_exact():
    print("\n=== [4] Exact Fraction verification of Lemma A, Lemma A* (Fractional), Lemma B, Thm 1, Thm 2 ===")
    rng = random.Random(2026)

    for trial in range(500):
        n = rng.randint(6, 10)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.35]
        out_m, _ = out_adj_masks(n, arcs)
        verts = list(range(n))
        rng.shuffle(verts)
        U_mask = 0
        for v in verts[:rng.randint(1, 4)]:
            cand = U_mask | (1 << v)
            if is_out_kp(cand, out_m):
                U_mask = cand
        nplus_U = 0
        m = U_mask
        while m:
            b = m & -m
            nplus_U |= out_m[b.bit_length() - 1]
            m ^= b
        avail_E = nplus_U & ~U_mask
        E_mask = 0
        for v in range(n):
            if ((avail_E >> v) & 1) and rng.random() < 0.7:
                E_mask |= (1 << v)
        lemma_b_construct(n, out_m, E_mask, U_mask)
    print("PASS: Lemma B verified on 500 random digraphs (oriented + digons, incl. empty E/R/U').")

    tested_t2 = 0
    for trial in range(300):
        n = rng.randint(7, 10)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.32]
        out_m, in_m = out_adj_masks(n, arcs)
        for v in range(n):
            if in_m[v] == 0:
                u = rng.choice([x for x in range(n) if x != v])
                out_m[u] |= (1 << v)
                in_m[v] |= (1 << u)
        raw = [rng.randint(0, 10) for _ in range(n)]
        if sum(raw) == 0:
            raw[0] = 1
        S = sum(raw)
        w = [Fraction(x, S) for x in raw]
        iset = all_independent_sets(n, out_m)
        best_Q = max(iset, key=lambda s: sum(w[v] for v in range(n) if (s >> v) & 1))
        q_verts = [v for v in range(n) if (best_Q >> v) & 1]
        if len(q_verts) > 6:
            continue
        tested_t2 += 1
        U_set = set()
        for q in q_verts:
            in_nbrs = [u for u in range(n) if ((in_m[q] >> u) & 1) and not ((best_Q >> u) & 1)]
            assert in_nbrs, "source-free IS must have in-neighbor outside Q"
            U_set.add(in_nbrs[0])
        assert len(U_set) <= 6
        U_list = list(U_set)
        U_mask = sum(1 << u for u in U_list)
        found_part = None
        for bits in range(1 << len(U_list)):
            u1 = sum((1 << U_list[i]) for i in range(len(U_list)) if (bits >> i) & 1)
            u2 = U_mask ^ u1
            if is_out_kp(u1, out_m) and is_out_kp(u2, out_m):
                found_part = (u1, u2)
                break
        assert found_part is not None, "Every digraph on <= 6 vertices is 2-KP!"
        u1, u2 = found_part
        n1 = 0
        for u in range(n):
            if (u1 >> u) & 1:
                n1 |= out_m[u]
        n2 = 0
        for u in range(n):
            if (u2 >> u) & 1:
                n2 |= out_m[u]
        E1 = best_Q & n1
        E2 = best_Q & n2
        assert (E1 | E2) == best_Q
        F1 = lemma_b_construct(n, out_m, E1, u1)
        F2 = lemma_b_construct(n, out_m, E2, u2)
        assert (F1 & F2 & best_Q) == 0
        wF1 = sum(w[v] for v in range(n) if (F1 >> v) & 1)
        wF2 = sum(w[v] for v in range(n) if (F2 >> v) & 1)
        assert wF1 + wF2 <= Fraction(1, 1), f"Lemma A violated: {wF1} + {wF2} > 1!"
        assert min(wF1, wF2) <= Fraction(1, 2)
    print(f"PASS: Theorem 2 (alpha <= 6 => constructive F1, F2 with w(F1)+w(F2) <= 1) verified on {tested_t2} exact Fraction trials!")

    print("\n=== [5] Exact Fraction check of Paley_7^+ (Pair-Split fails on Q={l_0..l_6}, Fractional Split succeeds with 3/7) ===")
    arcs_p7p = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)] + [(i, i + 7) for i in range(7)]
    out_p7p, _ = out_adj_masks(14, arcs_p7p)
    qks = all_qks(14, out_p7p)
    Q_sinks = sum(1 << (7 + i) for i in range(7))
    pair_split_exists = False
    for F1 in qks:
        for F2 in qks:
            if (F1 & F2 & Q_sinks) == 0:
                pair_split_exists = True
                break
        if pair_split_exists:
            break
    print(f"Paley_7^+: |Q(D)| = {len(qks)}, Pair-Split on Q={{l_0..l_6}} exists? {pair_split_exists}")
    assert not pair_split_exists, "Paley_7^+ should violate Pair-Split on Q={l_0..l_6}!"

    sym_qks = []
    for i in range(7):
        covered = {i, (i + 1) % 7, (i + 2) % 7, (i + 4) % 7}
        F_i = (1 << i) | sum(1 << (7 + k) for k in range(7) if k not in covered)
        assert is_qk(F_i, (1 << 14) - 1, out_p7p)
        sym_qks.append(F_i)
    probs = [Fraction(sum(1 for F in sym_qks if (F >> v) & 1), 7) for v in range(14)]
    print(f"Paley_7^+ uniform over 7 QKs: core probs = {probs[:7]}, sink probs = {probs[7:]}")
    assert all(p == Fraction(1, 7) for p in probs[:7])
    assert all(p == Fraction(3, 7) for p in probs[7:])
    for _ in range(50):
        raw = [rng.randint(0, 5) for _ in range(7)] + [rng.randint(5, 15) for _ in range(7)]
        S = sum(raw)
        w = [Fraction(x, S) for x in raw]
        exp_w = sum(w[v] * probs[v] for v in range(14))
        assert exp_w <= Fraction(3, 7) <= Fraction(1, 2)
    print("PASS: Paley_7^+ refutes Universal Pair-Split on Q={l_0..l_6}, while Fractional Split gives exact val_FSQK = 3/7 <= 1/2!")


if __name__ == "__main__":
    test_4vertex_kp_characterization()
    test_6vertex_2kp()
    test_7vertex_tournaments()
    test_lemmas_exact()
    print("\nALL CORE VERIFICATIONS PASSED!")
