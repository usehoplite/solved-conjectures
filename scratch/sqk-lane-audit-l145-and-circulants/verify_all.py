#!/usr/bin/env python3
"""
Self-contained exact-arithmetic verifier (pure int / fractions.Fraction, zero floats)
for:
  Suite 1: Independent Audit of Lane 145 Theorems 1.1 & 1.2 (Multi-Layer Core-Sink Lifting & Barriers)
  Suite 2: Independent Audit of Lane 145 Theorem 1.3 & Corollary 1.4 (Universal n<=7 StrongSim)
  Suite 3: Independent Audit of Lane 145 Theorem 2.1 (Prime-Order 3-Reg Circulants, 512 primes + p>=3701)
  Suite 4: Composite-Order 3-Regular Oriented Circulants (Quotient Half-Circle + 5 Exceptions at n<=15)
  Suite 5: NEW Universal n<=8 StrongSim Closure (Exhaustive 11,420 non-2-acyc classes + exact Fraction LP)
"""

import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# Shared exact digraph helpers (bitmask adjacency: out[u] bit v <=> u -> v)
# ---------------------------------------------------------------------------

def is_source_free(n, out):
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_m[v] |= (1 << u)
    return all(in_m[v] != 0 for v in range(n))


def is_qk(n, out, q_mask):
    all_m = (1 << n) - 1
    cov1 = q_mask
    for u in range(n):
        if (q_mask >> u) & 1:
            if out[u] & q_mask:
                return False, 0
            cov1 |= out[u]
    cov2 = cov1
    for u in range(n):
        if (cov1 >> u) & 1:
            cov2 |= out[u]
    return (cov2 == all_m), cov1


def get_all_qks(n, out):
    qks, covs = [], []
    for mask in range(1, 1 << n):
        ok, cov1 = is_qk(n, out, mask)
        if ok:
            qks.append(mask)
            covs.append(cov1)
    return qks, covs


def verify_strongsim_dist(n, out, supp):
    """Verify supp = [(q_mask, Fraction weight), ...] is a valid StrongSim(D) distribution."""
    assert sum(w for _, w in supp) == 1
    assert all(isinstance(w, Fraction) and w >= 0 for _, w in supp)
    covs = []
    for q, _ in supp:
        ok, cov1 = is_qk(n, out, q)
        assert ok, f"Mask {q} is not a valid QK!"
        covs.append(cov1)
    max_q = max(sum(w for (q, w) in supp if (q >> v) & 1) for v in range(n))
    min_c = min(sum(w for (_, w), c in zip(supp, covs) if (c >> v) & 1) for v in range(n))
    assert max_q <= Fraction(1, 2), f"max P(v in Q) = {max_q} > 1/2"
    assert min_c >= Fraction(1, 2), f"min P(v in N^+[Q]) = {min_c} < 1/2"
    return max_q, min_c


def verify_sim_dist(n, out, supp):
    """Verify supp = [(q_mask, Fraction weight), ...] is a valid Sim(D) distribution."""
    assert sum(w for _, w in supp) == 1
    assert all(isinstance(w, Fraction) and w >= 0 for _, w in supp)
    covs = []
    for q, _ in supp:
        ok, cov1 = is_qk(n, out, q)
        assert ok, f"Mask {q} is not a valid QK!"
        covs.append(cov1)
    exp_q = sum(w * bin(q).count("1") for q, w in supp)
    min_c = min(sum(w for (_, w), c in zip(supp, covs) if (c >> v) & 1) for v in range(n))
    assert exp_q <= Fraction(n, 2), f"E[|Q|] = {exp_q} > {n}/2"
    assert min_c >= Fraction(1, 2), f"min P(v in N^+[Q]) = {min_c} < 1/2"
    return exp_q, min_c


def lift_one_sink_exact(n_old, out_new, supp_old):
    """Exact constructive one-sink lift from D' = D - {z} (vertices 0..n_old-1) to D (with sink z = n_old)."""
    z = n_old
    assert out_new[z] == 0, "z must be a sink"
    in_z = 0
    for u in range(n_old):
        if (out_new[u] >> z) & 1:
            in_z |= (1 << u)
    assert in_z != 0, "D must be source-free"

    e1, e2, e3 = [], [], []
    p1 = Fraction(0)
    p2 = Fraction(0)
    p3 = Fraction(0)
    for q, w in supp_old:
        if q & in_z:
            e1.append((q, w))
            p1 += w
        else:
            cov1 = q
            for u in range(n_old):
                if (q >> u) & 1:
                    cov1 |= (out_new[u] & ((1 << n_old) - 1))
            if cov1 & in_z:
                e2.append((q, w))
                p2 += w
            else:
                e3.append((q, w))
                p3 += w
    assert p1 + p2 + p3 == 1
    assert p3 <= Fraction(1, 2)
    if p1 + p3 >= Fraction(1, 2):
        alpha = Fraction(0)
    else:
        alpha = (Fraction(1, 2) - p1 - p3) / p2
        assert Fraction(0) < alpha < Fraction(1)

    new_map = {}
    for q, w in e1:
        new_map[q] = new_map.get(q, Fraction(0)) + w
    for q, w in e3:
        qz = q | (1 << z)
        new_map[qz] = new_map.get(qz, Fraction(0)) + w
    for q, w in e2:
        if alpha > 0:
            qz = q | (1 << z)
            new_map[qz] = new_map.get(qz, Fraction(0)) + w * alpha
        if alpha < 1:
            new_map[q] = new_map.get(q, Fraction(0)) + w * (1 - alpha)
    return [(q, w) for q, w in new_map.items() if w > 0]


def is_dag_mask(n, out, mask):
    rem = mask
    while rem:
        nxt = rem
        for v in range(n):
            if ((rem >> v) & 1) and (out[v] & rem) == 0:
                nxt &= ~(1 << v)
        if nxt == rem:
            return False
        rem = nxt
    return True


def exact_simplex_strongsim(n, qks, covs):
    """Pure Fraction two-phase simplex (Bland's rule) maximizing beta = min_v P(v in N^+[Q])
    subject to sum w_i = 1, w_i >= 0, max_v P(v in Q) <= 1/2."""
    m = len(qks)
    A = []
    b = []
    A.append([Fraction(1)] * m + [Fraction(0)])
    b.append(Fraction(1))
    A.append([Fraction(-1)] * m + [Fraction(0)])
    b.append(Fraction(-1))
    for v in range(n):
        A.append([Fraction(1 if ((q >> v) & 1) else 0) for q in qks] + [Fraction(0)])
        b.append(Fraction(1, 2))
    for v in range(n):
        A.append([Fraction(-1 if ((c >> v) & 1) else 0) for c in covs] + [Fraction(1)])
        b.append(Fraction(0))

    num_rows = len(A)
    num_vars = m + 1
    cols = num_vars + num_rows + 2
    x0_col = num_vars + num_rows
    rhs_col = num_vars + num_rows + 1
    T = [[Fraction(0)] * cols for _ in range(num_rows + 1)]
    basis = [num_vars + i for i in range(num_rows)]
    for i in range(num_rows):
        for j in range(num_vars):
            T[i][j] = A[i][j]
        T[i][num_vars + i] = Fraction(1)
        T[i][x0_col] = Fraction(-1)
        T[i][rhs_col] = b[i]

    def pivot(r, col):
        basis[r] = col
        piv = T[r][col]
        row_r = T[r]
        for j in range(cols):
            row_r[j] /= piv
        for i in range(num_rows + 1):
            if i == r:
                continue
            factor = T[i][col]
            if factor != 0:
                row_i = T[i]
                for j in range(cols):
                    row_i[j] -= factor * row_r[j]

    min_b_row = min(range(num_rows), key=lambda i: T[i][rhs_col])
    if T[min_b_row][rhs_col] < 0:
        T[num_rows][x0_col] = Fraction(1)
        pivot(min_b_row, x0_col)
        while True:
            col = -1
            for j in range(x0_col + 1):
                if T[num_rows][j] < 0:
                    col = j
                    break
            if col == -1:
                break
            r = -1
            best_ratio = None
            for i in range(num_rows):
                if T[i][col] > 0:
                    ratio = T[i][rhs_col] / T[i][col]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[r]):
                        best_ratio = ratio
                        r = i
            assert r != -1
            pivot(r, col)
        if T[num_rows][rhs_col] < 0:
            return None, None
        if x0_col in basis:
            r = basis.index(x0_col)
            for j in range(x0_col):
                if T[r][j] != 0:
                    pivot(r, j)
                    break

    for j in range(cols):
        T[num_rows][j] = Fraction(0)
    T[num_rows][m] = Fraction(-1)
    for i in range(num_rows):
        col = basis[i]
        if col < num_vars and T[num_rows][col] != 0:
            factor = T[num_rows][col]
            for j in range(cols):
                T[num_rows][j] -= factor * T[i][j]

    while True:
        col = -1
        for j in range(x0_col):
            if T[num_rows][j] < 0:
                col = j
                break
        if col == -1:
            break
        r = -1
        best_ratio = None
        for i in range(num_rows):
            if T[i][col] > 0:
                ratio = T[i][rhs_col] / T[i][col]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[r]):
                    best_ratio = ratio
                    r = i
        assert r != -1
        pivot(r, col)

    x = [Fraction(0)] * num_vars
    for i in range(num_rows):
        if basis[i] < num_vars:
            x[basis[i]] = T[i][rhs_col]
    return x[m], x[:m]


# ---------------------------------------------------------------------------
# SUITE 1: Independent Audit of Lane 145 Theorems 1.1 & 1.2
# ---------------------------------------------------------------------------

def suite1_audit_thm11_12():
    print("=== SUITE 1: Independent Audit of Lane 145 Theorems 1.1 & 1.2 ===")
    # 1a. Multi-layer sink lifting on P7_3sinks (n=28) and a depth-3 digon-bearing core
    # P7 = Circ(7, {1, 2, 4})
    p7_out = [0] * 7
    for x in range(7):
        for d in (1, 2, 4):
            p7_out[x] |= 1 << ((x + d) % 7)
    p7_supp = [(1 << x, Fraction(1, 7)) for x in range(7)]
    mq, mc = verify_strongsim_dist(7, p7_out, p7_supp)
    assert mq == Fraction(1, 7) and mc == Fraction(4, 7)

    # Attach 3 private sinks to each of the 7 vertices of P7 -> P7_3sinks (28 vertices)
    # Lift 1 sink at a time (21 steps) and verify StrongSim & Sim & |Q| <= 14
    cur_out = list(p7_out)
    cur_supp = list(p7_supp)
    for v in range(7):
        for _ in range(3):
            z = len(cur_out)
            cur_out.append(0)
            cur_out[v] |= (1 << z)
            cur_supp = lift_one_sink_exact(z, cur_out, cur_supp)
    mq28, mc28 = verify_strongsim_dist(28, cur_out, cur_supp)
    exp28, _ = verify_sim_dist(28, cur_out, cur_supp)
    min_q_size = min(bin(q).count("1") for q, _ in cur_supp)
    assert min_q_size <= 14
    print(f"  PASS: P7_3sinks (n=28) exact StrongSim lift: max_Q={mq28}, min_N+={mc28}, E[|Q|]={exp28}, min|Q|={min_q_size}<=14")

    # 1b. Depth-3 downstream DAG attached to a digon-bearing core (C3 + digon 0<->1)
    # Core vertices 0,1,2: 0<->1, 1->2, 2->0. StrongSim via uniform over {0}, {1}, {2}?
    # Check {0}: N+={0,1}, N++={0,1,2}. {1}: N+={1,0,2}. {2}: N+={2,0}, N++={0,1,2}.
    core_out = [1 << 1, (1 << 0) | (1 << 2), 1 << 0]
    core_supp = [(1 << 0, Fraction(1, 3)), (1 << 1, Fraction(1, 3)), (1 << 2, Fraction(1, 3))]
    verify_strongsim_dist(3, core_out, core_supp)
    # Layer 1 sinks: 3 (from 0), 4 (from 1,2)
    # Layer 2 sinks: 5 (from 3), 6 (from 3,4)
    # Layer 3 sink:  7 (from 5,6)
    layers = [
        [0],       # 3
        [1, 2],    # 4
        [3],       # 5
        [3, 4],    # 6
        [5, 6],    # 7
    ]
    cur_out = list(core_out)
    cur_supp = list(core_supp)
    for preds in layers:
        z = len(cur_out)
        cur_out.append(0)
        for p in preds:
            cur_out[p] |= (1 << z)
        cur_supp = lift_one_sink_exact(z, cur_out, cur_supp)
    mq8, mc8 = verify_strongsim_dist(8, cur_out, cur_supp)
    exp8, _ = verify_sim_dist(8, cur_out, cur_supp)
    print(f"  PASS: Depth-3 digon-core lift (n=8): max_Q={mq8}, min_N+={mc8}, E[|Q|]={exp8}")

    # 1c. Verify Theorem 1.2(c) audit catch:
    # Vertex u=0 in C3 (0->1->2->0) has k=2 private sinks Z_u={3,4} AND a shared sink z'=5 (in-neighbors 0, 2).
    # In D' = D - Z_u (vertices {0,1,2,5}), Q' = {5} is NOT a QK (doesn't reach 0,1,2),
    # but Q' = {1, 5}? No, 1->2->0->5 so {1} reaches 2, 0; what about Q' = {2}? 2->0,5 -> 1.
    # Better: make z'=5 have in-neighbors {0, 1}, and take C3 (0->1->2->0) with Q' = {5} + something:
    # Let D_0 = C4 (0->1->2->3->0), Z_u = {4,5} private to u=0, z'=6 shared by {0, 2}.
    # In D' = D - Z_u (n'=5, vertices 0,1,2,3,6):
    # Take Q' = {2, 6}? No, 2->6. Take Q' = {1, 6}? 1->2->3,6; 1 does not hit 0, wait 2->3->0 (dist 3).
    # Take D_0 = C3 (0->1->2->0) with arc 2->1? No, just 0->1->2->0, plus vertex 3 with 3->2, 1->3;
    # Even simpler: D_0 = 0->1, 1->2, 2->0, plus 3<->2 (digon), u=0 has Z_u={4,5} and shared sink z'=6 with N^-(6)={0, 1}.
    # Wait: we want Q' in D' = D - Z_u such that u not in N^+[Q'], Q' cap N^+_{D_0}(u) = empty, and Q' cap (Z \ Z_u) = {z'}!
    # Take D_0 on {0,1,2,3}: 0->1, 1->2, 2->3, 3->0, 2->0? No, if 2->0 and 2 in Q' then u in N^+(Q').
    # Just take 0->1, 1->2, 2->3, 3->1, 3->0 (no, 3->0 puts 0 in N+(3) if 3 in Q'):
    # Take 0->1, 1->2, 2->3, 3->1, 2->0? We need u=0 at dist 2 from Q' in D'!
    # So Q' has vertex 2 (dist 0), 2->3 (dist 1), 3->0 (dist 2)! And z'=6 has N^-(6)={0, 3} (shared sink!), so 2 does NOT hit 6!
    # Then Q' = {2, 6} is independent, hits N^+_{D'}(0) = {1, 6} ONLY at the shared sink 6 (NOT at N^+_{D_0}(0)={1}!),
    # and u=0 is at dist 2 from Q' (2->3->0), while 1 is at dist 2? 2->3->1 (dist 2)!
    # CHECK D' on {0,1,2,3,6}: arcs 0->1, 1->2, 2->3, 3->0, 3->1, 0->6, 3->6. (Source-free: 3->0, 0->1, 1->2, 2->3, 0->6!)
    # Q' = {2, 6}: independent! N^+[Q'] = {2, 3, 6}. N^{++}[Q'] = {2, 3, 6, 0, 1} = ALL of D'!
    # |Q'| = 2 <= floor(7/2) - 1 = 2!
    # And Q' avoids u=0, avoids N^-(0)={3}, AND avoids N^+_{D_0}(0)={1}, hitting ONLY the shared sink z'=6!
    d_prime = [
        (1 << 1) | (1 << 4),  # 0 -> 1, 4(z')
        (1 << 2),             # 1 -> 2
        (1 << 3),             # 2 -> 3
        (1 << 0) | (1 << 1) | (1 << 4),  # 3 -> 0, 1, 4(z')
        0,                    # 4(z') is shared sink
    ]
    assert is_source_free(5, d_prime)
    q_mask = (1 << 2) | (1 << 4)
    ok, cov1 = is_qk(5, d_prime, q_mask)
    assert ok
    assert (cov1 & (1 << 0)) == 0, "u=0 must not be in N^+[Q']"
    assert (q_mask & (1 << 1)) == 0, "Q' avoids N^+_{D_0}(0)={1}"
    assert (q_mask & (1 << 4)) != 0, "Q' hits shared sink z'=4 in N^+_{D'}(0)"
    print("  PASS: Theorem 1.2(c) audit catch verified (small QK of D-Z_u can hit shared sink z' in N^+_{D'}(u) \\ N^+_{D_0}(u))")


# ---------------------------------------------------------------------------
# SUITE 2: Independent Audit of Lane 145 Theorem 1.3 & Corollary 1.4 (n <= 7)
# ---------------------------------------------------------------------------

def canonical_code_py(n, out):
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_m[v] |= (1 << u)
    deg = [(bin(out[u]).count("1") << 4) | bin(in_m[u]).count("1") for u in range(n)]
    sig = []
    for u in range(n):
        s1 = sum(deg[v] for v in range(n) if (out[u] >> v) & 1)
        s2 = sum(deg[v] for v in range(n) if (in_m[u] >> v) & 1)
        sig.append((deg[u], s1, s2))
    order = sorted(range(n), key=lambda u: sig[u])
    classes = []
    i = 0
    while i < n:
        j = i
        while j < n and sig[order[j]] == sig[order[i]]:
            j += 1
        classes.append(order[i:j])
        i = j
    import itertools
    best = None
    for prod in itertools.product(*(itertools.permutations(c) for c in classes)):
        perm = [v for grp in prod for v in grp]
        inv = [0] * n
        for idx, v in enumerate(perm):
            inv[v] = idx
        code = 0
        for i in range(n):
            m = out[perm[i]]
            nm = 0
            for j in range(n):
                if (m >> perm[j]) & 1:
                    nm |= (1 << j)
            code = (code << n) | nm
        if best is None or code < best:
            best = code
    return best


def is_2_acyclic(n, out):
    all_m = (1 << n) - 1
    for sub in range(1 << (n - 1)):
        mA = (sub << 1) | 1
        if is_dag_mask(n, out, mA) and is_dag_mask(n, out, all_m ^ mA):
            return True
    return False


def has_2_disjoint_qk_cover(n, out):
    all_m = (1 << n) - 1
    qks, covs = get_all_qks(n, out)
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (covs[i] | covs[j]) == all_m:
                return True, (qks[i], qks[j])
    return False, None


def suite2_audit_n7():
    print("=== SUITE 2: Independent Audit of Lane 145 Theorem 1.3 (Universal n <= 7 StrongSim) ===")
    # Enumerate non-iso tournaments up to n=7 in pure Python
    tourns = {1: [[0]]}
    expected_oeis = {1: 1, 2: 1, 3: 2, 4: 4, 5: 12, 6: 56, 7: 456}
    for n in range(2, 8):
        seen = set()
        cur_list = []
        for base in tourns[n - 1]:
            for mask in range(1 << (n - 1)):
                g = base + [0]
                for u in range(n - 1):
                    if (mask >> u) & 1:
                        g[n - 1] |= (1 << u)
                    else:
                        g[u] |= (1 << (n - 1))
                code = canonical_code_py(n, g)
                if code not in seen:
                    seen.add(code)
                    cur_list.append(g)
        assert len(cur_list) == expected_oeis[n], f"n={n}: got {len(cur_list)}, expected {expected_oeis[n]}"
        tourns[n] = cur_list
    # Check n=6: 0 non-2-acyclic tournaments
    non2_n6 = [t for t in tourns[6] if not is_2_acyclic(6, t)]
    assert len(non2_n6) == 0
    # Check n=7: BFS arc-deletion from non-2-acyclic tournaments
    visited = set()
    queue = []
    for t in tourns[7]:
        if not is_2_acyclic(7, t):
            c = canonical_code_py(7, t)
            if c not in visited:
                visited.add(c)
                queue.append(t)
    assert len(queue) == 4, f"Expected 4 non-2-acyclic 7v tournaments, got {len(queue)}"
    head = 0
    while head < len(queue):
        cur = queue[head]
        head += 1
        for u in range(7):
            for v in range(7):
                if (cur[u] >> v) & 1:
                    nxt = list(cur)
                    nxt[u] &= ~(1 << v)
                    if not is_2_acyclic(7, nxt):
                        c = canonical_code_py(7, nxt)
                        if c not in visited:
                            visited.add(c)
                            queue.append(nxt)
    assert len(queue) == 5, f"Expected 5 non-2-acyclic 7v oriented classes, got {len(queue)}"
    cover_cnt = 0
    for g in queue:
        has2, pair = has_2_disjoint_qk_cover(7, g)
        if has2:
            cover_cnt += 1
            verify_strongsim_dist(7, g, [(pair[0], Fraction(1, 2)), (pair[1], Fraction(1, 2))])
        else:
            # Must be P_7 (uniform over all 7 singletons)
            supp = [(1 << v, Fraction(1, 7)) for v in range(7)]
            mq, mc = verify_strongsim_dist(7, g, supp)
            assert mq == Fraction(1, 7) and mc == Fraction(4, 7)
    assert cover_cnt == 4
    print("  PASS: OEIS A000568 (1,1,2,4,12,56,456), 0 non-2-acyc at n<=6, exact 5 at n=7 (4 2-Cover + P7 beta=4/7)")


# ---------------------------------------------------------------------------
# SUITE 3: Independent Audit of Lane 145 Theorem 2.1 (512 Primes + p >= 3701)
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def D_prime(p, r):
    half = (p - 1) // 2
    s = 0
    cur = 0
    for _ in range(half):
        cur += r
        if cur >= p:
            cur -= p
        if cur <= half:
            s += 1
        else:
            s -= 1
    return 2 * s


def suite3_audit_thm21():
    print("=== SUITE 3: Independent Audit of Lane 145 Theorem 2.1 (Prime-Order Circulants) ===")
    # Exact rational threshold check at p = 3701:
    # Need 8/sqrt(p) + 1/(3p) < 2/15  <=>  8/sqrt(p) < 2/15 - 1/(3p)  <=>  64 < p * (2/15 - 1/(3p))^2
    p0 = 3701
    rhs = Fraction(2, 15) - Fraction(1, 3 * p0)
    assert rhs > 0 and p0 * rhs * rhs > 64
    # Verify all 512 primes 11 <= p <= 3700
    primes = [p for p in range(11, 3701) if is_prime(p)]
    assert len(primes) == 512 and primes[0] == 11 and primes[-1] == 3697
    worst_ratio = Fraction(1, 1)
    worst_pr = None
    for p in primes:
        inv_neg3 = pow(p - 3, p - 2, p)
        for r in range(1, p - 1):
            d = D_prime(p, r)
            if r == p - 3 or r == inv_neg3:
                assert 3 * d >= -(p - 1), f"D(-3) failed at p={p}"
            else:
                assert 3 * d > -(p - 1), f"D(r) <= -(p-1)/3 at p={p}, r={r}"
                ratio = Fraction(d, p - 1)
                if ratio < worst_ratio:
                    worst_ratio = ratio
                    worst_pr = (p, r)
    assert worst_ratio == Fraction(-1, 4) and worst_pr == (17, 10)
    print(f"  PASS: 512/512 primes (11..3697) exact integer cert (0 violations, worst={worst_ratio} at {worst_pr}) + p>=3701 exact rational threshold")


# ---------------------------------------------------------------------------
# SUITE 4: Composite-Order 3-Regular Oriented Circulants (n <= 30 + 5 Exceptions)
# ---------------------------------------------------------------------------

def build_circulant(n, S):
    out = [0] * n
    for x in range(n):
        for d in S:
            out[x] |= 1 << ((x + d) % n)
    return out


def has_unrestricted_half_circle(n, a, b, c):
    half = n // 2
    for u in range(1, n):
        ua = (u * a) % n
        ub = (u * b) % n
        uc = (u * c) % n
        if 1 <= ua <= half and 1 <= ub <= half and 1 <= uc <= half:
            return u
    return 0


def suite4_composite_circulants():
    print("=== SUITE 4: Composite-Order 3-Regular Oriented Circulants (Exact Certs) ===")
    # 4a. Verify all 3-regular oriented SC circulants for 7 <= n <= 30 in pure Python
    total_orbits = 0
    exceptions = []
    for n in range(7, 31):
        seen = set()
        units = [u for u in range(1, n) if math.gcd(u, n) == 1]
        for a in range(1, n):
            if 2 * a == n:
                continue
            for b in range(a + 1, n):
                if 2 * b == n or a + b == n:
                    continue
                for c in range(b + 1, n):
                    if 2 * c == n or a + c == n or b + c == n:
                        continue
                    if math.gcd(math.gcd(a, b), math.gcd(c, n)) != 1:
                        continue
                    canon = min(tuple(sorted(((u * a) % n, (u * b) % n, (u * c) % n))) for u in units)
                    if canon in seen:
                        continue
                    seen.add(canon)
                    total_orbits += 1
                    u_wit = has_unrestricted_half_circle(n, *canon)
                    if u_wit == 0:
                        exceptions.append((n, canon))
                    else:
                        # Double-check that u_wit gives a valid 2-acyclic coloring!
                        d = math.gcd(u_wit, n)
                        q = n // d
                        u_prime = u_wit // d
                        half_q = q // 2
                        # A = {x : 0 <= (u_prime * x mod q) < ceil(q/2)}?
                        # Wait: for q even, A = {0..q/2 - 1}, B = {q/2..q-1};
                        # for q odd, A = {0..(q-1)/2}, B = {(q+1)/2..q-1}.
                        # Unified: A = {x : (u_prime * x) % q < (q + 1) // 2}!
                        if n <= 16:
                            out = build_circulant(n, canon)
                            mA = 0
                            for x in range(n):
                                if (u_prime * x) % q < (q + 1) // 2:
                                    mA |= (1 << x)
                            mB = ((1 << n) - 1) ^ mA
                            assert is_dag_mask(n, out, mA) and is_dag_mask(n, out, mB)
    expected_exc = [
        (7, (1, 2, 4)),
        (9, (1, 4, 6)),
        (12, (1, 4, 9)),
        (15, (1, 6, 10)),
        (15, (1, 10, 12)),
    ]
    assert exceptions == expected_exc, f"Unexpected exceptions: {exceptions}"

    # 4b. Verify exact StrongSim (via Prop 2.2 vertex-transitive QK) & 2-acyclicity for all 5 exceptions
    exc_witnesses = [
        (7, (1, 2, 4), False, [0], Fraction(4, 7)),
        (9, (1, 4, 6), False, [0, 2], Fraction(7, 9)),
        (12, (1, 4, 9), True, [0, 2], Fraction(8, 12)),
        (15, (1, 6, 10), True, [0, 2], Fraction(8, 15)),
        (15, (1, 10, 12), True, [0, 2, 4, 6], Fraction(11, 15)),
    ]
    for n, S, expect_2acyc, q0_verts, expect_beta in exc_witnesses:
        out = build_circulant(n, S)
        q0 = 0
        for v in q0_verts:
            q0 |= (1 << v)
        ok, cov1 = is_qk(n, out, q0)
        assert ok
        # Build full cyclic-shift StrongSim distribution
        supp = []
        for shift in range(n):
            qs = 0
            for v in q0_verts:
                qs |= 1 << ((v + shift) % n)
            supp.append((qs, Fraction(1, n)))
        mq, mc = verify_strongsim_dist(n, out, supp)
        assert mq == Fraction(len(q0_verts), n) and mc == expect_beta
        if expect_2acyc:
            # Find explicit 2-acyclic coloring for n=12, 15
            found_2a = False
            all_m = (1 << n) - 1
            for sub in range(1 << (n - 1)):
                mA = (sub << 1) | 1
                if is_dag_mask(n, out, mA) and is_dag_mask(n, out, all_m ^ mA):
                    found_2a = True
                    break
            assert found_2a
    # Also verify Circ(9, {1,4,6}) explicit 2-Disjoint-QK N^+-Cover: Q1={0,2}, Q2={5,7}
    out9 = build_circulant(9, (1, 4, 6))
    q1 = (1 << 0) | (1 << 2)
    q2 = (1 << 5) | (1 << 7)
    ok1, c1 = is_qk(9, out9, q1)
    ok2, c2 = is_qk(9, out9, q2)
    assert ok1 and ok2 and (q1 & q2) == 0 and (c1 | c2) == (1 << 9) - 1
    print(f"  PASS: {total_orbits} SC orbits (7<=n<=30), exact 5 Quotient-HC exceptions (n=7,9,12,15,15), all 5 exact Fraction StrongSim (Circ(9,{{1,4,6}}) has 2-Cover + beta=7/9; n=12,15 2-acyclic)")


# ---------------------------------------------------------------------------
# SUITE 5: NEW Universal n <= 8 StrongSim Closure (Zero Degree Bound)
# ---------------------------------------------------------------------------

def suite5_universal_n8():
    print("=== SUITE 5: NEW Universal n <= 8 StrongSim Closure (Exact Fraction Cert) ===")
    # Compile and run our C++17 exhaustive n=8 enumerator (pure integer bitmasks, zero floats)
    cpp_src = r'''
#include <bits/stdc++.h>
using namespace std;

uint64_t canonical_code(int n, const uint8_t out[8]) {
    uint8_t in_m[8] = {0};
    int deg[8];
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) in_m[v] |= (1u << u);
    for (int u = 0; u < n; ++u)
        deg[u] = (__builtin_popcount(out[u]) << 4) | __builtin_popcount(in_m[u]);
    int sig[8];
    for (int u = 0; u < n; ++u) {
        int s1 = 0, s2 = 0;
        for (int v = 0; v < n; ++v) {
            if ((out[u] >> v) & 1) s1 += deg[v];
            if ((in_m[u] >> v) & 1) s2 += deg[v];
        }
        sig[u] = (deg[u] << 16) | ((s1 & 0xFF) << 8) | (s2 & 0xFF);
    }
    int order[8];
    iota(order, order + n, 0);
    sort(order, order + n, [&](int a, int b) { return sig[a] < sig[b]; });
    vector<pair<int,int>> classes;
    for (int i = 0; i < n; ) {
        int j = i;
        while (j < n && sig[order[j]] == sig[order[i]]) ++j;
        classes.push_back({i, j});
        i = j;
    }
    uint64_t best = UINT64_MAX;
    int perm[8];
    function<void(int)> gen = [&](int cidx) {
        if (cidx == (int)classes.size()) {
            uint64_t code = 0;
            for (int i = 0; i < n; ++i) {
                uint8_t m = out[perm[i]], nm = 0;
                for (int j = 0; j < n; ++j)
                    if ((m >> perm[j]) & 1) nm |= (1u << j);
                code = (code << 8) | nm;
            }
            if (code < best) best = code;
            return;
        }
        int l = classes[cidx].first, r = classes[cidx].second;
        vector<int> sub(order + l, order + r);
        sort(sub.begin(), sub.end());
        do {
            for (int k = 0; k < r - l; ++k) perm[l + k] = sub[k];
            gen(cidx + 1);
        } while (next_permutation(sub.begin(), sub.end()));
    };
    gen(0);
    return best;
}

bool is_dag_mask8(int n, const uint8_t out[8], uint8_t mask) {
    uint8_t rem = mask;
    while (rem) {
        uint8_t next = rem;
        for (int v = 0; v < n; ++v)
            if (((rem >> v) & 1) && (out[v] & rem) == 0) next &= ~(1u << v);
        if (next == rem) return false;
        rem = next;
    }
    return true;
}

bool is_2_acyclic8(int n, const uint8_t out[8]) {
    uint8_t all = (1u << n) - 1u;
    int half = 1 << (n - 1);
    for (int sub = 0; sub < half; ++sub) {
        uint8_t mA = (sub << 1) | 1u;
        if (!is_dag_mask8(n, out, mA)) continue;
        if (is_dag_mask8(n, out, all ^ mA)) return true;
    }
    return false;
}

bool is_source_free8(int n, const uint8_t out[8]) {
    uint8_t in_m[8] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) in_m[v] |= (1u << u);
    for (int v = 0; v < n; ++v) if (in_m[v] == 0) return false;
    return true;
}

bool has_2_disjoint_qk_cover8(int n, const uint8_t out[8]) {
    uint8_t all = (1u << n) - 1u;
    vector<uint8_t> qks, covs;
    for (int mask = 1; mask < (1 << n); ++mask) {
        bool indep = true;
        uint8_t cov1 = mask;
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1) {
                if (out[u] & mask) { indep = false; break; }
                cov1 |= out[u];
            }
        }
        if (!indep) continue;
        uint8_t cov2 = cov1;
        for (int u = 0; u < n; ++u)
            if ((cov1 >> u) & 1) cov2 |= out[u];
        if (cov2 == all) { qks.push_back(mask); covs.push_back(cov1); }
    }
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0 && (covs[i] | covs[j]) == all)
                return true;
    return false;
}

int main() {
    vector<vector<array<uint8_t,8>>> tourns(9);
    tourns[1].push_back({0,0,0,0,0,0,0,0});
    for (int n = 2; n <= 8; ++n) {
        unordered_set<uint64_t> seen;
        for (auto& base : tourns[n - 1]) {
            for (int mask = 0; mask < (1 << (n - 1)); ++mask) {
                array<uint8_t,8> cur = base;
                cur[n - 1] = 0;
                for (int u = 0; u < n - 1; ++u) {
                    if ((mask >> u) & 1) cur[n - 1] |= (1u << u);
                    else cur[u] |= (1u << (n - 1));
                }
                if (seen.insert(canonical_code(n, cur.data())).second)
                    tourns[n].push_back(cur);
            }
        }
    }
    unordered_set<uint64_t> visited;
    vector<array<uint8_t,8>> queue_g;
    for (auto& t : tourns[8]) {
        if (!is_2_acyclic8(8, t.data())) {
            if (visited.insert(canonical_code(8, t.data())).second) queue_g.push_back(t);
        }
    }
    size_t head = 0;
    while (head < queue_g.size()) {
        auto cur = queue_g[head++];
        for (int u = 0; u < 8; ++u) {
            uint8_t m = cur[u];
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                auto nxt = cur; nxt[u] &= ~(1u << v);
                if (!is_2_acyclic8(8, nxt.data())) {
                    if (visited.insert(canonical_code(8, nxt.data())).second)
                        queue_g.push_back(nxt);
                }
            }
        }
    }
    int cnt_has2 = 0, cnt_src = 0, cnt_sf_fail = 0;
    cout << "SUMMARY " << tourns[8].size() << " " << queue_g.size() << "\n";
    for (auto& g : queue_g) {
        if (has_2_disjoint_qk_cover8(8, g.data())) {
            cnt_has2++;
        } else if (!is_source_free8(8, g.data())) {
            cnt_src++;
        } else {
            cnt_sf_fail++;
            cout << "SF_FAIL";
            for (int u = 0; u < 8; ++u) cout << " " << (int)g[u];
            cout << "\n";
        }
    }
    cout << "COUNTS " << cnt_has2 << " " << cnt_src << " " << cnt_sf_fail << "\n";
    return 0;
}
'''
    with tempfile.TemporaryDirectory() as td:
        src_path = os.path.join(td, "enum_n8.cpp")
        bin_path = os.path.join(td, "enum_n8")
        with open(src_path, "w") as f:
            f.write(cpp_src)
        subprocess.run(["g++", "-O3", "-std=c++17", src_path, "-o", bin_path], check=True)
        res = subprocess.run([bin_path], capture_output=True, text=True, check=True)

    sf_fails = []
    n8_tourns = 0
    n8_non2 = 0
    cnt_has2 = cnt_src = cnt_sf_fail = 0
    for line in res.stdout.strip().splitlines():
        parts = line.split()
        if parts[0] == "SUMMARY":
            n8_tourns, n8_non2 = int(parts[1]), int(parts[2])
        elif parts[0] == "COUNTS":
            cnt_has2, cnt_src, cnt_sf_fail = int(parts[1]), int(parts[2]), int(parts[3])
        elif parts[0] == "SF_FAIL":
            sf_fails.append([int(x) for x in parts[1:]])

    assert n8_tourns == 6880
    assert n8_non2 == 11420
    assert cnt_has2 == 11052 and cnt_src == 348 and cnt_sf_fail == 20 and len(sf_fails) == 20

    min_beta = Fraction(1, 1)
    for out in sf_fails:
        assert is_source_free(8, out)
        qks, covs = get_all_qks(8, out)
        # Try uniform over size-1 QKs or all QKs first, else exact Fraction simplex
        supp = None
        s1 = [i for i, q in enumerate(qks) if bin(q).count("1") == 1]
        for idxs in (s1, list(range(len(qks)))):
            if not idxs:
                continue
            cand = [(qks[i], Fraction(1, len(idxs))) for i in idxs]
            try:
                _, mc = verify_strongsim_dist(8, out, cand)
                supp = cand
                beta = mc
                break
            except AssertionError:
                pass
        if supp is None:
            beta, w = exact_simplex_strongsim(8, qks, covs)
            assert beta is not None and beta >= Fraction(1, 2)
            supp = [(qks[i], w[i]) for i in range(len(qks)) if w[i] > 0]
            _, mc = verify_strongsim_dist(8, out, supp)
            assert mc == beta
        if beta < min_beta:
            min_beta = beta

    assert min_beta == Fraction(1, 2)
    print(f"  PASS: Exhaustive n=8 (6,880 tourns -> 11,420 non-2-acyc: 11,052 2-Cover, 348 with source, 20/20 source-free exact Fraction StrongSim, min_beta={min_beta})")


if __name__ == "__main__":
    suite1_audit_thm11_12()
    suite2_audit_n7()
    suite3_audit_thm21()
    suite4_composite_circulants()
    suite5_universal_n8()
    print("\nALL 5 EXACT INTEGER/FRACTION SUITES PASSED (EXIT CODE 0)!")
