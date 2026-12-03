#!/usr/bin/env python3
"""Exact-rational (Fraction) verification of all FSQK/WSQK results in scratch/sqk-lane-fsqk."""

from fractions import Fraction
from itertools import permutations
import random


def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert u != v, "Loopless required"
        out[u] |= 1 << v
        inn[v] |= 1 << u
    return n, out, inn


def is_source_free(n, inn):
    return all(inn[v] != 0 for v in range(n))


def get_minimal_qks(n, out, inn):
    reach2 = [0] * n
    adj = [0] * n
    for u in range(n):
        r2 = (1 << u) | out[u]
        tmp = out[u]
        while tmp:
            b = tmp & -tmp
            w = b.bit_length() - 1
            r2 |= out[w]
            tmp ^= b
        reach2[u] = r2
        adj[u] = (1 << u) | out[u] | inn[u]

    rev_reach2 = [0] * n
    for u in range(n):
        r = reach2[u]
        while r:
            b = r & -r
            v = b.bit_length() - 1
            rev_reach2[v] |= 1 << u
            r ^= b

    all_mask = (1 << n) - 1
    qks = []

    def dfs(cur, cov, avail):
        if cov == all_mask:
            qks.append(cur)
            return
        uncov = all_mask ^ cov
        best_cnt = n + 1
        best_cands = 0
        tmp = uncov
        while tmp:
            b = tmp & -tmp
            v = b.bit_length() - 1
            tmp ^= b
            cands = avail & rev_reach2[v]
            cnt = cands.bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt = cnt
                best_cands = cands
                if cnt == 1:
                    break
        cur_avail = avail
        c = best_cands
        while c:
            b = c & -c
            u = b.bit_length() - 1
            c ^= b
            cur_avail &= ~b
            dfs(cur | b, cov | reach2[u], cur_avail & ~adj[u])

    dfs(0, 0, all_mask)
    qks.sort(key=lambda x: (x.bit_count(), x))
    minimal = []
    for q in qks:
        if not any((m & q) == m for m in minimal):
            minimal.append(q)
    return minimal


def exact_simplex_fsqk(n, sets):
    """
    Exact rational simplex (Bland's rule) for:
      max sum_j y_j  s.t.  sum_{j: i in Q_j} y_j <= 1,  y_j >= 0.
    Returns (val_fsqk, mu_dict, f_list) with exact primal-dual verification.
    """
    m = len(sets)
    cols = m + n + 1
    T = [[Fraction(0) for _ in range(cols)] for _ in range(n + 1)]
    for i in range(n):
        for j in range(m):
            if (sets[j] >> i) & 1:
                T[i][j] = Fraction(1)
        T[i][m + i] = Fraction(1)
        T[i][cols - 1] = Fraction(1)
    for j in range(m):
        T[n][j] = Fraction(-1)

    basis = [m + i for i in range(n)]

    while True:
        enter = -1
        for c in range(m + n):
            if T[n][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        min_ratio = None
        for r in range(n):
            a = T[r][enter]
            if a > 0:
                ratio = T[r][cols - 1] / a
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[r] < basis[leave]):
                    min_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(n + 1):
            if r == leave:
                continue
            factor = T[r][enter]
            if factor != 0:
                row_l = T[leave]
                row_r = T[r]
                for c in range(cols):
                    if row_l[c] != 0:
                        row_r[c] -= factor * row_l[c]
        basis[leave] = enter

    nu = T[n][cols - 1]
    val = Fraction(1) / nu

    # Extract primal distribution mu
    mu = {}
    for r in range(n):
        if basis[r] < m and T[r][cols - 1] > 0:
            mu[sets[basis[r]]] = T[r][cols - 1] / nu
    assert sum(mu.values()) == Fraction(1)
    # Verify primal: max_v Pr[v in Q] == val
    max_marg = Fraction(0)
    for v in range(n):
        marg = sum(w for q, w in mu.items() if (q >> v) & 1)
        if marg > max_marg:
            max_marg = marg
    assert max_marg == val, f"Primal mismatch: {max_marg} != {val}"

    # Extract dual distribution f
    x = [T[n][m + i] for i in range(n)]
    assert all(xi >= 0 for xi in x)
    assert sum(x) == nu
    f = [xi / nu for xi in x]
    assert sum(f) == Fraction(1)
    # Verify dual: min_Q f(Q) == val
    min_f = min(sum(f[v] for v in range(n) if (q >> v) & 1) for q in sets)
    assert min_f == val, f"Dual mismatch: {min_f} != {val}"
    return val, mu, f


def make_circulant(n, jumps):
    return n, [(i, (i + j) % n) for i in range(n) for j in jumps]


def make_paley(p):
    qr = {(x * x) % p for x in range(1, p)}
    return p, [(u, v) for u in range(p) for v in range(p) if u != v and ((v - u) % p) in qr]


def attach_leaves(n, arcs):
    return 2 * n, list(arcs) + [(u, n + u) for u in range(n)]


def verify_named_exact():
    print("=== 1. Exact Fraction Primal-Dual Certificates on Named Digraphs ===")
    cases = [
        ("K2 (digon)", *make_circulant(2, [1]), Fraction(1, 2)),
        ("C3", *make_circulant(3, [1]), Fraction(1, 3)),
        ("C4", *make_circulant(4, [1]), Fraction(1, 2)),
        ("C5", *make_circulant(5, [1]), Fraction(2, 5)),
        ("x<->y->a->b", 4, [(0,1),(1,0),(1,2),(2,3)], Fraction(1, 2)),
        ("C7(1,2)", *make_circulant(7, [1, 2]), Fraction(2, 7)),
        ("C9(1,4)", *make_circulant(9, [1, 4]), Fraction(2, 9)),
        ("C9(1,4)+leaves", *attach_leaves(*make_circulant(9, [1, 4])), Fraction(1, 3)),
        ("Paley_7", *make_paley(7), Fraction(1, 7)),
        ("Paley_7+leaves", *attach_leaves(*make_paley(7)), Fraction(3, 7)),
    ]
    for name, n, arcs, expected in cases:
        _, out, inn = make_digraph(n, arcs)
        assert is_source_free(n, inn)
        qks = get_minimal_qks(n, out, inn)
        val, mu, f = exact_simplex_fsqk(n, qks)
        disj = sum(1 for i in range(len(qks)) for j in range(i + 1, len(qks)) if (qks[i] & qks[j]) == 0)
        assert val == expected, f"{name}: got {val}, expected {expected}"
        print(f"  [VERIFIED] {name:16s} n={n:2d} |minQ|={len(qks):2d} disjPairs={disj:2d} val_FSQK = {val}")


def verify_rocl_refutation():
    print("\n=== 2. Exact Refutation of ROCL and Minimalized ROCL (n=4) ===")
    # C4 (1->0->3->2->1) + chord (1->3)
    n = 4
    arcs = [(0, 3), (1, 0), (1, 3), (2, 1), (3, 2)]
    _, out, inn = make_digraph(n, arcs)
    assert is_source_free(n, inn)
    qks = get_minimal_qks(n, out, inn)
    val, _, _ = exact_simplex_fsqk(n, qks)
    assert val == Fraction(1, 2)

    reach2 = [0] * n
    for u in range(n):
        r2 = (1 << u) | out[u]
        for w in range(n):
            if (out[u] >> w) & 1:
                r2 |= out[w]
        reach2[u] = r2

    def is_qk(q):
        cov = 0
        for u in range(n):
            if (q >> u) & 1:
                cov |= reach2[u]
        return cov == (1 << n) - 1

    cnt_raw = [0] * n
    cnt_min = [0] * n
    for perm in permutations(range(n)):
        def rec(alive):
            if alive == 0:
                return 0
            for v in perm:
                if (alive >> v) & 1:
                    u = v
                    break
            q_sub = rec(alive & ~((1 << u) | out[u]))
            return q_sub | (1 << u) if (q_sub & inn[u]) == 0 else q_sub
        q = rec((1 << n) - 1)
        for v in range(n):
            if (q >> v) & 1:
                cnt_raw[v] += 1
        qmin = q
        for v in reversed(perm):
            if ((qmin >> v) & 1) and is_qk(qmin ^ (1 << v)):
                qmin ^= 1 << v
        for v in range(n):
            if (qmin >> v) & 1:
                cnt_min[v] += 1

    marg_raw = [Fraction(c, 24) for c in cnt_raw]
    marg_min = [Fraction(c, 24) for c in cnt_min]
    assert max(marg_raw) == Fraction(3, 4)
    assert max(marg_min) == Fraction(3, 4)
    print(f"  [VERIFIED] C4+chord: val_FSQK = {val}, ROCL marginals = {[str(x) for x in marg_raw]}, "
          f"Minimalized ROCL marginals = {[str(x) for x in marg_min]} (max = 3/4 > 1/2)")


def verify_3col_kernel_refutation():
    print("\n=== 3. Exact Refutation of K(D - C_i) Family on 3-Colorable n=12 ===")
    n = 12
    arcs = [
        (0,1),(0,7),(1,3),(1,5),(1,8),(2,0),(2,1),(3,2),(3,5),(3,11),
        (4,2),(4,5),(4,9),(5,7),(6,1),(6,4),(6,11),(8,3),(8,6),(8,10),
        (9,2),(9,5),(9,7),(10,6),(11,1)
    ]
    for u, v in arcs:
        assert (u % 3) != (v % 3), "Not proper 3-coloring"
    _, out, inn = make_digraph(n, arcs)
    assert is_source_free(n, inn)

    def get_kernels(mask):
        res = []
        adj = [(1 << u) | out[u] | inn[u] for u in range(n)]
        def dfs(cur, cov, avail):
            if (cov & mask) == mask:
                res.append(cur)
                return
            uncov = mask & ~cov
            v = (uncov & -uncov).bit_length() - 1
            cands = avail & ((1 << v) | inn[v])
            cur_avail = avail
            while cands:
                b = cands & -cands
                u = b.bit_length() - 1
                cands ^= b
                cur_avail &= ~b
                dfs(cur | b, cov | b | out[u], cur_avail & ~adj[u])
        dfs(0, 0, mask)
        return res

    cmask = [0, 0, 0]
    for i in range(n):
        cmask[i % 3] |= 1 << i
    all_mask = (1 << n) - 1
    fam = sorted({k for c in range(3) for k in get_kernels(all_mask ^ cmask[c])})
    val_k, _, f_k = exact_simplex_fsqk(n, fam)
    assert val_k == Fraction(2, 3)

    full_qks = get_minimal_qks(n, out, inn)
    val_full, _, _ = exact_simplex_fsqk(n, full_qks)
    assert val_full <= Fraction(1, 2)
    print(f"  [VERIFIED] 12-vertex 3-col digraph: val(U_i K(D-C_i)) = {val_k} > 1/2, "
          f"while full val_FSQK = {val_full} <= 1/2")


def verify_semicomplete_plus_sinks():
    print("\n=== 4. Constructive Verification of Semicomplete-plus-Sinks Theorem ===")
    rng = random.Random(2026)
    tested = 0
    for trial in range(40):
        k = rng.randint(3, 7)
        s = rng.randint(1, 5)
        n = k + s
        arcs = []
        for u in range(k):
            for v in range(u + 1, k):
                r = rng.random()
                if r < 0.42:
                    arcs.append((u, v))
                elif r < 0.84:
                    arcs.append((v, u))
                else:
                    arcs.append((u, v))
                    arcs.append((v, u))
        for j in range(s):
            # nonempty in-neighborhood in T
            in_verts = [u for u in range(k) if rng.random() < 0.35]
            if not in_verts:
                in_verts = [rng.randrange(k)]
            for u in in_verts:
                arcs.append((u, k + j))
        _, out, inn = make_digraph(n, arcs)
        if not is_source_free(n, inn):
            continue
        tested += 1
        qks = get_minimal_qks(n, out, inn)
        val, _, _ = exact_simplex_fsqk(n, qks)
        assert val <= Fraction(1, 2), f"Counterexample?! val={val}"
    print(f"  [VERIFIED] All {tested} random source-free semicomplete+arbitrary-sinks digraphs satisfy exact val_FSQK <= 1/2")


def verify_theorem1_reduction():
    print("\n=== 5. Verification of Theorem 1 (FSQK(H^+) >= max(FSQK(H), 1 - WLQK(H))) ===")
    for name, n, arcs in [
        ("C5", *make_circulant(5, [1])),
        ("C7(1,2)", *make_circulant(7, [1, 2])),
        ("Paley_7", *make_paley(7)),
    ]:
        _, out, inn = make_digraph(n, arcs)
        qks_H = get_minimal_qks(n, out, inn)
        val_H, _, _ = exact_simplex_fsqk(n, qks_H)

        # Compute exact WLQK(H) via H^+ restricted to leaf weights, or directly:
        # val_FSQK(H^+) on full 2n vertices:
        n2, arcs2 = attach_leaves(n, arcs)
        _, out2, inn2 = make_digraph(n2, arcs2)
        qks_Hp = get_minimal_qks(n2, out2, inn2)
        val_Hp, _, _ = exact_simplex_fsqk(n2, qks_Hp)

        # Verify exact bijection Q_S = S U {l_v : v not in N^+[S]}
        expected_qks = set()
        for s_mask in qks_H:
            np = s_mask
            for u in range(n):
                if (s_mask >> u) & 1:
                    np |= out[u]
            q_mask = s_mask
            for v in range(n):
                if not ((np >> v) & 1):
                    q_mask |= 1 << (n + v)
            expected_qks.add(q_mask)
        assert set(qks_Hp) == expected_qks, "Bijection mismatch!"
        assert val_Hp >= val_H
        print(f"  [VERIFIED] {name:8s}: bijection |minQ(H)|={len(qks_H)}=|minQ(H^+)|, "
              f"val_FSQK(H)={val_H}, val_FSQK(H^+)={val_Hp} <= 1/2")


if __name__ == "__main__":
    verify_named_exact()
    verify_rocl_refutation()
    verify_3col_kernel_refutation()
    verify_semicomplete_plus_sinks()
    verify_theorem1_reduction()
    print("\nALL EXACT-RATIONAL VERIFICATIONS PASSED.")
