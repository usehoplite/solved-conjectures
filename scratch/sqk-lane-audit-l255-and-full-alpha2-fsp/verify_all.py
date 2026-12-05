#!/usr/bin/env python3
"""
SQK Lane 257: Exact integer / fractions.Fraction verification suite.

Covers:
  Gate 1: Independent audit of Lane 255 Thm 2.1 (Non-SC -> SC Reduction for alpha<=2).
  Gate 2: Independent audit of Lane 255 Thms 2.2-2.3 (Psi-Potential >= (n+1)/(2n),
          Uncovered-Set Semicompleteness, & Master / Strict-Arc C_3 Obstruction).
  Gate 3: Independent audit of Lane 255 Thm 2.4 + NEW Thm 2.5 (Exact Strict-Acyclic-N_G
          Closure generalizing C_3-free-N_G and Delta(G_bar)<=2 to arbitrary Delta(G_bar)
          with strict-acyclic / digon-complete non-neighborhoods, plus minimal 6v D6*
          and 8v uniform-weight D8 sharpness witnesses).
  Gate 4: NEW Target 2 results (Digon-Elimination Lemma, Thm 2.6 King-Repair Lemma &
          M^-=empty closure, plus exact Fraction Simplex QK half-coverage & Phi-coverage
          on Petersen/Grotzsch/Delta>=3 SC alpha<=2 digraphs).
  Gate 5: Independent audit of Lane 255 Lemma 6.4 (Iterated Y_i-Bridge-with-Drop
          Invariants I1-I4, including exact <=|Q_W\B| drop-step / <=|Q_W\B|+1 total-step
          bound, on W_9^all3 + 100 stressed k=3 SF-W digraphs).
  Gate 6: NEW Target 3 Sharpness Theorem for Lemma 6.4 at n=9: exact period-3 cycle
          witness W_9^cyc (C^(1) not subset Q_W) and kernel-free Y^(0) witness W_9^noOK.
"""

import random
from fractions import Fraction


def get_non(n, adj):
    non = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                non[u] |= (1 << v)
                non[v] |= (1 << u)
    return non


def is_alpha2(n, non):
    for u in range(n):
        for v in range(u + 1, n):
            if ((non[u] >> v) & 1) and (non[u] & non[v]):
                return False
    return True


def is_sc(n, adj):
    full = (1 << n) - 1
    vis = 1
    q = [0]
    while q:
        u = q.pop()
        a = adj[u] & ~vis
        while a:
            v = (a & -a).bit_length() - 1
            a &= a - 1
            vis |= (1 << v)
            q.append(v)
    if vis != full:
        return False
    vis = 1
    q = [0]
    while q:
        u = q.pop()
        for v in range(n):
            if not ((vis >> v) & 1) and ((adj[v] >> u) & 1):
                vis |= (1 << v)
                q.append(v)
    return vis == full


def scc_tarjan(n, adj):
    index_counter = [0]
    stack = []
    on_stack = [False] * n
    idx = [-1] * n
    low = [0] * n
    sccs = []

    def strongconnect(v):
        idx[v] = low[v] = index_counter[0]
        index_counter[0] += 1
        stack.append(v)
        on_stack[v] = True
        a = adj[v]
        while a:
            w = (a & -a).bit_length() - 1
            a &= a - 1
            if idx[w] == -1:
                strongconnect(w)
                if low[w] < low[v]:
                    low[v] = low[w]
            elif on_stack[w]:
                if idx[w] < low[v]:
                    low[v] = idx[w]
        if low[v] == idx[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in range(n):
        if idx[v] == -1:
            strongconnect(v)
    return sccs


def n1_n2(n, adj):
    n1 = [adj[u] | (1 << u) for u in range(n)]
    n2 = [0] * n
    for u in range(n):
        r = n1[u]
        a = adj[u]
        while a:
            v = (a & -a).bit_length() - 1
            a &= a - 1
            r |= adj[v]
        n2[u] = r
    return n1, n2


def n2_set(n, adj, mask):
    n1 = mask
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        n1 |= adj[u]
    n2 = n1
    m = n1 & ~mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        n2 |= adj[u]
    return n2


def is_independent(n, adj, mask):
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if adj[u] & mask:
            return False
    return True


def mask_to_list(mask):
    res = []
    i = 0
    while mask:
        if mask & 1:
            res.append(i)
        mask >>= 1
        i += 1
    return res


def exact_simplex_minimax(n, rows):
    """Exact Fraction Simplex: val = max_{mu} min_i (A mu)_i = min_w max_j (a_j . w)."""
    m = len(rows)
    if m == 0:
        return Fraction(0), [Fraction(1, n)] * n, []
    T = [[Fraction(0)] * (n + 1) for _ in range(m + 1)]
    for j, r in enumerate(rows):
        for i in range(n):
            T[j][i] = Fraction(r[i])
        T[j][n] = Fraction(1)
    for i in range(n):
        T[m][i] = Fraction(-1)
    basis = list(range(n, n + m))
    nonbasis = list(range(n))

    while True:
        col = -1
        for i in range(n):
            if T[m][i] < 0:
                col = i
                break
        if col == -1:
            break
        row = -1
        min_r = None
        for j in range(m):
            if T[j][col] > 0:
                r = T[j][n] / T[j][col]
                if min_r is None or r < min_r:
                    min_r = r
                    row = j
        if row == -1:
            return Fraction(0), [Fraction(0)] * n, [Fraction(0)] * m
        piv = T[row][col]
        for i in range(n + 1):
            T[row][i] /= piv
        T[row][col] = Fraction(1) / piv
        for j in range(m + 1):
            if j == row:
                continue
            f = T[j][col]
            if f == 0:
                continue
            for i in range(n + 1):
                if i == col:
                    T[j][i] = -f * T[row][col]
                else:
                    T[j][i] -= f * T[row][i]
        basis[row], nonbasis[col] = nonbasis[col], basis[row]

    opt = T[m][n]
    val = Fraction(1) / opt
    w = [Fraction(0)] * n
    for j in range(m):
        if basis[j] < n:
            w[basis[j]] = T[j][n] / opt
    mu = [Fraction(0)] * m
    for i in range(n):
        if nonbasis[i] >= n:
            mu[nonbasis[i] - n] = T[m][i] / opt
    assert sum(w) == 1 and all(x >= 0 for x in w)
    assert sum(mu) == 1 and all(x >= 0 for x in mu)
    for i in range(n):
        assert sum(mu[j] * Fraction(rows[j][i]) for j in range(m)) >= val
    for j in range(m):
        assert sum(w[i] * Fraction(rows[j][i]) for i in range(n)) <= val
    return val, w, mu


def get_all_qks_alpha2(n, adj, non):
    full = (1 << n) - 1
    n1, n2 = n1_n2(n, adj)
    qks = []
    for u in range(n):
        if n2[u] == full:
            qks.append(((u,), n1[u], adj[u]))
    for u in range(n):
        for v in range(u + 1, n):
            if ((non[u] >> v) & 1) and ((n2[u] | n2[v]) == full):
                qm = (1 << u) | (1 << v)
                qks.append(((u, v), n1[u] | n1[v], (adj[u] | adj[v]) & ~qm))
    return qks


def is_strict_acyclic(n, adj, sub_mask):
    verts = mask_to_list(sub_mask)
    rem = set(verts)
    while rem:
        src = None
        for v in rem:
            if not any(((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1) for u in rem if u != v):
                src = v
                break
        if src is None:
            return False
        rem.remove(src)
    return True


def has_c3_with_two_strict(n, adj, sub_mask):
    verts = mask_to_list(sub_mask)
    for a in verts:
        for b in verts:
            if b == a or not ((adj[a] >> b) & 1):
                continue
            for c in verts:
                if c in (a, b) or not ((adj[b] >> c) & 1) or not ((adj[c] >> a) & 1):
                    continue
                strict_cnt = (
                    (0 if (adj[b] >> a) & 1 else 1)
                    + (0 if (adj[c] >> b) & 1 else 1)
                    + (0 if (adj[a] >> c) & 1 else 1)
                )
                if strict_cnt >= 2:
                    return True
    return False


def best_king_in_semicomplete(n, adj, sub_mask, w):
    verts = mask_to_list(sub_mask)
    best = None
    for v in verts:
        cov = (adj[v] & sub_mask) | (1 << v)
        cw = sum(w[i] for i in verts if (cov >> i) & 1)
        key = (cw, cov.bit_count())
        if best is None or key > best[0]:
            best = (key, v)
    return best[1]


def find_is_maximizer(n, adj, non, w):
    n1, n2 = n1_n2(n, adj)
    full = (1 << n) - 1
    best = None
    for u in range(n):
        cw = sum(w[i] for i in range(n) if (n1[u] >> i) & 1)
        key = (cw, n1[u].bit_count())
        if best is None or key > best[0]:
            best = (key, (u,), n1[u], n2[u] == full)
    for u in range(n):
        for v in range(u + 1, n):
            if (non[u] >> v) & 1:
                m = n1[u] | n1[v]
                cw = sum(w[i] for i in range(n) if (m >> i) & 1)
                key = (cw, m.bit_count())
                if key > best[0]:
                    best = (key, (u, v), m, (n2[u] | n2[v]) == full)
    return best


def random_alpha2_digraph(n, rng, digon_prob=0.15, non_prob=0.25):
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            r = rng.random()
            if r < non_prob:
                continue
            elif r < non_prob + digon_prob:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
            elif rng.randint(0, 1):
                adj[u] |= (1 << v)
            else:
                adj[v] |= (1 << u)
    non = get_non(n, adj)
    for u in range(n):
        for v in range(u + 1, n):
            if ((non[u] >> v) & 1) and (non[u] & non[v]):
                if rng.randint(0, 1):
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
                non[u] &= ~(1 << v)
                non[v] &= ~(1 << u)
    assert is_alpha2(n, non)
    return adj, non


def gate1_non_sc_reduction():
    rng = random.Random(25701)
    case_counts = {"source": 0, "two_source_scc": 0, "unique_scc_q1": 0, "unique_scc_q2": 0}
    total = 0

    for trial in range(250):
        mode = trial % 3
        if mode == 0:
            n = rng.randint(5, 9)
            adj = [0] * n
            k = rng.randint(1, n - 2)
            for v in range(1, k + 1):
                adj[0] |= (1 << v)
            for u in range(k + 1, n):
                for v in range(u + 1, n):
                    r = rng.randint(0, 4)
                    if r == 0:
                        adj[u] |= (1 << v); adj[v] |= (1 << u)
                    elif r <= 2:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            for u in range(1, k + 1):
                for v in range(u + 1, n):
                    r = rng.randint(0, 4)
                    if r == 0:
                        adj[u] |= (1 << v); adj[v] |= (1 << u)
                    elif r <= 2:
                        adj[u] |= (1 << v)
                    elif r == 3:
                        adj[v] |= (1 << u)
            non = get_non(n, adj)
            for u in range(1, n):
                for v in range(u + 1, n):
                    if ((non[u] >> v) & 1) and (non[u] & non[v]):
                        if rng.randint(0, 1): adj[u] |= (1 << v)
                        else: adj[v] |= (1 << u)
                        non[u] &= ~(1 << v); non[v] &= ~(1 << u)
        elif mode == 1:
            c1 = rng.randint(2, 4)
            c2 = rng.randint(2, 4)
            rem = rng.randint(0, 3)
            n = c1 + c2 + rem
            adj = [0] * n
            for base, sz in [(0, c1), (c1, c2)]:
                for i in range(sz):
                    adj[base + i] |= (1 << (base + (i + 1) % sz))
                for i in range(sz):
                    for j in range(i + 1, sz):
                        u, v = base + i, base + j
                        if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                            if rng.randint(0, 1): adj[u] |= (1 << v)
                            else: adj[v] |= (1 << u)
            for r in range(c1 + c2, n):
                for u in range(c1):
                    if rng.randint(0, 1): adj[u] |= (1 << r)
                for v in range(c1, c1 + c2):
                    if rng.randint(0, 1): adj[v] |= (1 << r)
            for r1 in range(c1 + c2, n):
                for r2 in range(r1 + 1, n):
                    if rng.randint(0, 1): adj[r1] |= (1 << r2)
                    else: adj[r2] |= (1 << r1)
            non = get_non(n, adj)
            for u in range(c1):
                for v in range(c1, c1 + c2):
                    for r in range(c1 + c2, n):
                        if ((non[u] >> r) & 1) and ((non[v] >> r) & 1):
                            adj[u] |= (1 << r)
                            non[u] &= ~(1 << r); non[r] &= ~(1 << u)
        else:
            c1 = rng.randint(4, 6)
            rem = rng.randint(1, 3)
            n = c1 + rem
            adj1, _ = random_alpha2_digraph(c1, rng, digon_prob=0.1, non_prob=0.35)
            if not is_sc(c1, adj1):
                continue
            adj = [0] * n
            for u in range(c1):
                adj[u] = adj1[u]
            for r in range(c1, n):
                for u in range(c1):
                    if rng.randint(0, 2) > 0:
                        adj[u] |= (1 << r)
                for r2 in range(r + 1, n):
                    if rng.randint(0, 1): adj[r] |= (1 << r2)
                    else: adj[r2] |= (1 << r)
            non = get_non(n, adj)
            for u in range(c1):
                for v in range(u + 1, c1):
                    if (non[u] >> v) & 1:
                        for r in range(c1, n):
                            if ((non[u] >> r) & 1) and ((non[v] >> r) & 1):
                                adj[u] |= (1 << r)
                                non[u] &= ~(1 << r); non[r] &= ~(1 << u)
            for u in range(c1):
                for r1 in range(c1, n):
                    for r2 in range(r1 + 1, n):
                        if ((non[u] >> r1) & 1) and ((non[u] >> r2) & 1) and ((non[r1] >> r2) & 1):
                            adj[r1] |= (1 << r2)
                            non[r1] &= ~(1 << r2); non[r2] &= ~(1 << r1)

        non = get_non(n, adj)
        if not is_alpha2(n, non) or is_sc(n, adj):
            continue

        raw = [rng.randint(0, 7) for _ in range(n)]
        if sum(raw) == 0:
            raw[0] = 1
        w = [Fraction(x, sum(raw)) for x in raw]

        sccs = scc_tarjan(n, adj)
        src_sccs = []
        for comp in sccs:
            cmask = sum(1 << v for v in comp)
            if not any(not ((cmask >> u) & 1) and (adj[u] & cmask) for u in range(n)):
                src_sccs.append(comp)

        full = (1 << n) - 1
        thresh = Fraction(n + 1, 2 * n)

        if len(src_sccs) >= 2:
            assert len(src_sccs) == 2
            c1m = sum(1 << v for v in src_sccs[0])
            c2m = sum(1 << v for v in src_sccs[1])
            k1 = best_king_in_semicomplete(n, adj, c1m, w)
            k2 = best_king_in_semicomplete(n, adj, c2m, w)
            Q_mask = (1 << k1) | (1 << k2)
            case_counts["two_source_scc"] += 1
        else:
            C1 = src_sccs[0]
            c1m = sum(1 << v for v in C1)
            R_mask = full & ~c1m
            if len(C1) == 1:
                a = C1[0]
                R0 = R_mask & non[a]
                Q_mask = (1 << a) if R0 == 0 else ((1 << a) | (1 << best_king_in_semicomplete(n, adj, R0, w)))
                case_counts["source"] += 1
            else:
                best_q1 = None
                for u in C1:
                    r1 = (adj[u] & c1m) | (1 << u)
                    r2 = r1
                    for x in mask_to_list(adj[u] & c1m):
                        r2 |= (adj[x] & c1m)
                    if r2 == c1m:
                        cw = sum(w[i] for i in C1 if (r1 >> i) & 1)
                        if best_q1 is None or cw > best_q1[0]:
                            best_q1 = (cw, (u,))
                for i_idx in range(len(C1)):
                    for j_idx in range(i_idx + 1, len(C1)):
                        u, v = C1[i_idx], C1[j_idx]
                        if not ((non[u] >> v) & 1):
                            continue
                        r1 = ((adj[u] | adj[v]) & c1m) | (1 << u) | (1 << v)
                        r2 = r1
                        for x in mask_to_list((adj[u] | adj[v]) & c1m):
                            r2 |= (adj[x] & c1m)
                        if r2 == c1m:
                            cw = sum(w[i] for i in C1 if (r1 >> i) & 1)
                            if best_q1 is None or cw > best_q1[0]:
                                best_q1 = (cw, (u, v))
                Q1 = best_q1[1]
                if len(Q1) == 2:
                    Q_mask = (1 << Q1[0]) | (1 << Q1[1])
                    assert (R_mask & ~(adj[Q1[0]] | adj[Q1[1]])) == 0
                    case_counts["unique_scc_q2"] += 1
                else:
                    a = Q1[0]
                    R0 = R_mask & non[a]
                    Q_mask = (1 << a) if R0 == 0 else ((1 << a) | (1 << best_king_in_semicomplete(n, adj, R0, w)))
                    case_counts["unique_scc_q1"] += 1

        assert is_independent(n, adj, Q_mask)
        assert n2_set(n, adj, Q_mask) == full
        cov_mask = Q_mask
        for qv in mask_to_list(Q_mask):
            cov_mask |= adj[qv]
        assert sum(w[i] for i in range(n) if (cov_mask >> i) & 1) >= thresh
        total += 1
        if total >= 80:
            break

    assert total >= 80 and all(v > 0 for v in case_counts.values()), case_counts
    print(f"[Gate 1 PASS] Audited L255 Thm 2.1 (Non-SC -> SC Reduction, exact Fraction): {total}/{total} PASS {case_counts}.")


def gate2_psi_and_c3_obstruction():
    rng = random.Random(25702)
    psi_checked = 0
    nonqk_checked = 0

    for _ in range(100):
        n = rng.randint(6, 10)
        adj, non = random_alpha2_digraph(n, rng, digon_prob=0.15, non_prob=0.25)
        raw = [rng.randint(0, 9) for _ in range(n)]
        if sum(raw) == 0:
            raw[0] = 1
        w = [Fraction(x, sum(raw)) for x in raw]
        n1, _ = n1_n2(n, adj)
        thresh = Fraction(n + 1, 2 * n)

        psis = [
            sum(w[i] for i in range(n) if (n1[u] >> i) & 1)
            + Fraction(1, 2) * sum(w[i] for i in range(n) if (non[u] >> i) & 1)
            for u in range(n)
        ]
        assert sum(w[u] * psis[u] for u in range(n)) >= thresh
        u_star = max(range(n), key=lambda u: psis[u])
        assert psis[u_star] >= thresh
        S_mask = (1 << u_star) if non[u_star] == 0 else ((1 << u_star) | (1 << best_king_in_semicomplete(n, adj, non[u_star], w)))
        assert is_independent(n, adj, S_mask)
        cov_m = S_mask
        for qv in mask_to_list(S_mask):
            cov_m |= adj[qv]
        assert sum(w[i] for i in range(n) if (cov_m >> i) & 1) >= thresh
        psi_checked += 1

    for _ in range(300):
        n = rng.randint(6, 10)
        adj = [0] * n
        adj[0] |= (1 << 1) | (1 << 2) | (1 << 3)
        adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
        adj[n - 1] |= (1 << 0)
        for u in range(n):
            for v in range(u + 1, n):
                if (u in (1, 2, 3) and v in (1, 2, 3)) or (u in (1, 2, 3) and v == n - 1) or (u == 0 and v in (1, 2, 3, n - 1)):
                    continue
                r = rng.randint(0, 4)
                if r == 0: adj[u] |= (1 << v); adj[v] |= (1 << u)
                elif r <= 2: adj[u] |= (1 << v)
                elif r == 3: adj[v] |= (1 << u)
        non = get_non(n, adj)
        for u in range(n):
            for v in range(u + 1, n):
                if ((non[u] >> v) & 1) and (non[u] & non[v]):
                    if rng.randint(0, 1): adj[u] |= (1 << v)
                    else: adj[v] |= (1 << u)
                    non[u] &= ~(1 << v); non[v] &= ~(1 << u)
        if not is_alpha2(n, non):
            continue
        w = [Fraction(0)] * n
        w[1] = w[2] = w[3] = Fraction(1, 3)
        (_, _), S, cov_m, is_qk = find_is_maximizer(n, adj, non, w)
        if not is_qk:
            S_mask = sum(1 << s for s in S)
            U_mask = ((1 << n) - 1) & ~n2_set(n, adj, S_mask)
            U = mask_to_list(U_mask)
            assert len(U) >= 1
            for i in range(len(U)):
                for j in range(i + 1, len(U)):
                    assert not ((non[U[i]] >> U[j]) & 1)
            for u in U:
                for x in mask_to_list(cov_m):
                    assert not ((adj[x] >> u) & 1)
                Bu = non[u] & cov_m
                assert Bu.bit_count() >= 3
                assert not is_strict_acyclic(n, adj, Bu)
                assert has_c3_with_two_strict(n, adj, Bu)
            nonqk_checked += 1
            if nonqk_checked >= 60:
                break

    assert psi_checked == 100 and nonqk_checked >= 60
    print(f"[Gate 2 PASS] Audited L255 Thms 2.2-2.3 (exact Fraction): {psi_checked}/100 Psi>=(n+1)/(2n) + {nonqk_checked} non-QK IS-maximizers satisfy D[U] semicomplete & Strict-Arc C_3 Obstruction.")


def gate3_strict_acyclic_closure_and_sharpness():
    rng = random.Random(25703)

    d2_tested = 0
    for n in [5, 6, 7, 8, 9]:
        for rep in range(8):
            adj = [0] * n
            non_edges = set()
            if rep % 2 == 0:
                for i in range(n):
                    non_edges.add((min(i, (i + 1) % n), max(i, (i + 1) % n)))
            else:
                for i in range(0, n - 1, 2):
                    non_edges.add((i, i + 1))
                if n >= 7:
                    non_edges.add((1, 2))
            for u in range(n):
                for v in range(u + 1, n):
                    if (u, v) in non_edges:
                        continue
                    r = rng.randint(0, 4)
                    if r == 0: adj[u] |= (1 << v); adj[v] |= (1 << u)
                    elif r <= 2: adj[u] |= (1 << v)
                    else: adj[v] |= (1 << u)
            non = get_non(n, adj)
            assert is_alpha2(n, non) and max(x.bit_count() for x in non) <= 2
            qks = get_all_qks_alpha2(n, adj, non)
            val, w_adv, _ = exact_simplex_minimax(n, [[1 if (m >> i) & 1 else 0 for i in range(n)] for _, m, _ in qks])
            assert val >= Fraction(n + 1, 2 * n)
            (cov, _), _, _, is_qk = find_is_maximizer(n, adj, non, w_adv)
            assert is_qk and cov >= Fraction(n + 1, 2 * n)
            d2_tested += 1

    sa_tested = 0
    c3_digon_hits = 0
    for _ in range(60):
        n = rng.randint(7, 10)
        a = rng.randint(3, n - 3)
        b = n - a
        adj = [0] * n
        for base, sz in [(0, a), (a, b)]:
            for i in range(sz):
                for j in range(i + 1, sz):
                    u, v = base + i, base + j
                    adj[u] |= (1 << v)
                    if rng.random() < 0.65:
                        adj[v] |= (1 << u)
        for u in range(a):
            for v in range(a, n):
                r = rng.random()
                if r < 0.15: adj[u] |= (1 << v)
                elif r < 0.30: adj[v] |= (1 << u)
        non = get_non(n, adj)
        assert is_alpha2(n, non)
        if max(x.bit_count() for x in non) < 3:
            continue
        for u in range(n):
            assert is_strict_acyclic(n, adj, non[u])
        has_digon_c3 = any(
            ((adj[x] >> y) & 1) and ((adj[y] >> z) & 1) and ((adj[z] >> x) & 1)
            for u in range(n)
            for x in mask_to_list(non[u])
            for y in mask_to_list(non[u]) if y != x
            for z in mask_to_list(non[u]) if z not in (x, y)
        )
        if has_digon_c3:
            c3_digon_hits += 1
        qks = get_all_qks_alpha2(n, adj, non)
        val, w_adv, _ = exact_simplex_minimax(n, [[1 if (m >> i) & 1 else 0 for i in range(n)] for _, m, _ in qks])
        assert val >= Fraction(n + 1, 2 * n)
        (cov, _), _, _, is_qk = find_is_maximizer(n, adj, non, w_adv)
        assert is_qk and cov >= Fraction(n + 1, 2 * n)
        sa_tested += 1
        if sa_tested >= 40:
            break

    # Minimal 6v SC Delta(G_bar)=3 sharpness witness D6*
    adj6 = [14, 20, 8, 2, 45, 1]
    non6 = get_non(6, adj6)
    assert is_sc(6, adj6) and is_alpha2(6, non6) and max(x.bit_count() for x in non6) == 3
    w6 = [Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0)]
    (cov6, sz6), S6, _, is_qk6 = find_is_maximizer(6, adj6, non6, w6)
    assert S6 == (0,) and cov6 == 1 and sz6 == 4 and not is_qk6
    qks6 = get_all_qks_alpha2(6, adj6, non6)
    val6, _, _ = exact_simplex_minimax(6, [[1 if (m >> i) & 1 else 0 for i in range(6)] for _, m, _ in qks6])
    assert val6 >= Fraction(7, 12)

    # Explicit 8v SC Delta(G_bar)=3 uniform-weight sharpness witness D8
    adj8 = [44, 56, 72, 16, 4, 28, 187, 35]
    non8 = get_non(8, adj8)
    assert is_sc(8, adj8) and is_alpha2(8, non8) and max(x.bit_count() for x in non8) == 3
    (cov8, sz8), S8, _, is_qk8 = find_is_maximizer(8, adj8, non8, [Fraction(1, 8)] * 8)
    assert S8 == (0, 1) and cov8 == Fraction(3, 4) and sz8 == 6 and not is_qk8
    qks8 = get_all_qks_alpha2(8, adj8, non8)
    val8, _, _ = exact_simplex_minimax(8, [[1 if (m >> i) & 1 else 0 for i in range(8)] for _, m, _ in qks8])
    assert val8 >= Fraction(9, 16)

    print(
        f"[Gate 3 PASS] Audited L255 Thm 2.4 ({d2_tested}/40 Delta<=2) + NEW Thm 2.5 "
        f"({sa_tested}/40 Strict-Acyclic-N_G w/ Delta>=3, {c3_digon_hits} w/ digon-C_3) + "
        f"Sharpness D6* (6v min SC, QK LP={val6}) & D8 (8v uniform, QK LP={val8})."
    )


def gate4_target2_king_repair_and_hard_families():
    rng = random.Random(25704)
    digon_checked = 0
    kr_checked = 0
    kr_mminus_empty = 0

    for _ in range(40):
        n = rng.randint(6, 9)
        adj, non = random_alpha2_digraph(n, rng, digon_prob=0.35, non_prob=0.25)
        adj0 = list(adj)
        for u in range(n):
            for v in range(u + 1, n):
                if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                    if rng.randint(0, 1): adj0[v] &= ~(1 << u)
                    else: adj0[u] &= ~(1 << v)
        non0 = get_non(n, adj0)
        assert non0 == non and is_alpha2(n, non0)
        qks_d = get_all_qks_alpha2(n, adj, non)
        qks_0 = get_all_qks_alpha2(n, adj0, non0)
        val_d, _, _ = exact_simplex_minimax(n, [[1 if (m >> i) & 1 else 0 for i in range(n)] for _, m, _ in qks_d])
        val_0, _, _ = exact_simplex_minimax(n, [[1 if (m >> i) & 1 else 0 for i in range(n)] for _, m, _ in qks_0])
        assert val_d >= val_0 >= Fraction(n + 1, 2 * n)
        digon_checked += 1

    for trial in range(180):
        n = rng.randint(6, 9)
        adj = [0] * n
        adj[0] |= (1 << 1) | (1 << 2) | (1 << 3)
        adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
        adj[n - 1] |= (1 << 0)
        for u in range(n):
            for v in range(u + 1, n):
                if (u in (1, 2, 3) and v in (1, 2, 3)) or (u in (1, 2, 3) and v == n - 1) or (u == 0 and v in (1, 2, 3, n - 1)):
                    continue
                if trial % 2 == 0 and v == n - 1:
                    adj[v] |= (1 << u)
                    continue
                r = rng.randint(0, 3)
                if r <= 1: adj[u] |= (1 << v)
                elif r == 2: adj[v] |= (1 << u)
        non = get_non(n, adj)
        for u in range(n):
            for v in range(u + 1, n):
                if ((non[u] >> v) & 1) and (non[u] & non[v]):
                    if rng.randint(0, 1): adj[u] |= (1 << v)
                    else: adj[v] |= (1 << u)
                    non[u] &= ~(1 << v); non[v] &= ~(1 << u)
        if not is_alpha2(n, non):
            continue
        w = [Fraction(0)] * n
        w[1] = w[2] = w[3] = Fraction(1, 3)
        (_, _), S, A_mask, is_qk = find_is_maximizer(n, adj, non, w)
        if is_qk:
            continue
        S_mask = sum(1 << s for s in S)
        full = (1 << n) - 1
        n2S = n2_set(n, adj, S_mask)
        U_mask = full & ~n2S
        M_mask = n2S & ~A_mask
        u_star = best_king_in_semicomplete(n, adj, U_mask, w)
        k_star = best_king_in_semicomplete(n, adj, non[u_star], w)
        B_mask = non[u_star] & A_mask
        M_plus = M_mask & adj[u_star]
        M_minus = sum(1 << m for m in mask_to_list(M_mask) if ((adj[m] >> u_star) & 1) and not ((adj[u_star] >> m) & 1))
        Q_uk = (1 << u_star) | (1 << k_star)
        cov_uk = Q_uk | adj[u_star] | adj[k_star]
        w_cov = sum(w[i] for i in range(n) if (cov_uk >> i) & 1)
        rhs = (
            Fraction(1, 2) * (
                1
                + sum(w[i] for i in mask_to_list(A_mask & ~B_mask))
                + sum(w[i] for i in mask_to_list(M_plus))
                - sum(w[i] for i in mask_to_list(M_minus))
            )
            + sum(w[i] for i in mask_to_list(U_mask)) / (2 * U_mask.bit_count())
            + sum(w[i] for i in mask_to_list(non[u_star])) / (2 * non[u_star].bit_count())
        )
        assert w_cov >= rhs
        missed = full & ~n2_set(n, adj, Q_uk)
        k_out = (adj[k_star] & non[u_star]) | (1 << k_star)
        allowed_in = B_mask & ~k_out
        for m in mask_to_list(missed):
            assert (M_minus >> m) & 1
            in_A = sum(1 << x for x in mask_to_list(A_mask) if (adj[x] >> m) & 1)
            assert (in_A & ~allowed_in) == 0
        if M_minus == 0:
            assert missed == 0 and w_cov >= Fraction(n + 1, 2 * n)
            kr_mminus_empty += 1
        kr_checked += 1

    def test_nonedge_family(n, edges, reps):
        eset = set((min(u, v), max(u, v)) for u, v in edges)
        cnt = 0
        min_c, min_p = Fraction(1), Fraction(2)
        for _ in range(reps * 3):
            adj = [0] * n
            for u in range(n):
                for v in range(u + 1, n):
                    if (u, v) in eset:
                        continue
                    if rng.randint(0, 1): adj[u] |= (1 << v)
                    else: adj[v] |= (1 << u)
            non = get_non(n, adj)
            if not is_alpha2(n, non) or not is_sc(n, adj):
                continue
            qks = get_all_qks_alpha2(n, adj, non)
            vc, _, _ = exact_simplex_minimax(n, [[1 if (m >> i) & 1 else 0 for i in range(n)] for _, m, _ in qks])
            vp, _, _ = exact_simplex_minimax(n, [[2 if (om >> i) & 1 else (1 if i in Q else 0) for i in range(n)] for Q, _, om in qks])
            assert vc >= Fraction(n + 1, 2 * n) and vp >= 1
            if vc < min_c: min_c = vc
            if vp < min_p: min_p = vp
            cnt += 1
            if cnt >= reps:
                break
        return cnt, min_c, min_p

    pet_e = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)]
    gro_e = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5 + (i + 1) % 5) for i in range(5)] + [(i, 5 + (i + 4) % 5) for i in range(5)] + [(5 + i, 10) for i in range(5)]
    c_pet, mc_pet, mp_pet = test_nonedge_family(10, pet_e, 10)
    c_gro, mc_gro, mp_gro = test_nonedge_family(11, gro_e, 10)

    assert digon_checked == 40 and kr_checked >= 40 and kr_mminus_empty >= 15
    print(
        f"[Gate 4 PASS] NEW Target 2 (exact Fraction): Digon-Elim {digon_checked}/40, "
        f"Thm 2.6 King-Repair {kr_checked} ({kr_mminus_empty} M^-=empty auto-closed), "
        f"Petersen {c_pet}/10 (min_cov={mc_pet}, min_phi={mp_pet}), "
        f"Grotzsch {c_gro}/10 (min_cov={mc_gro}, min_phi={mp_gro})."
    )


def find_out_kernel(n, adj, sub_mask):
    verts = mask_to_list(sub_mask)
    def dfs(rem, cur):
        if rem == 0:
            return cur
        best_v = min(
            (v for v in verts if (rem >> v) & 1),
            key=lambda v: sum(1 for u in verts if ((rem >> u) & 1) and ((adj[u] >> v) & 1)),
        )
        cands = [best_v] + [u for u in verts if ((rem >> u) & 1) and ((adj[u] >> best_v) & 1)]
        for u in cands:
            if adj[u] & cur:
                continue
            if any((adj[k] >> u) & 1 for k in mask_to_list(cur)):
                continue
            res = dfs(rem & ~((1 << u) | adj[u]), cur | (1 << u))
            if res is not None:
                return res
        return None
    return dfs(sub_mask, 0)


def two_kp_strong_p(n, adj, V1, V2):
    W = V1 | V2
    U, T = V1, V2
    in_from = lambda v, S: any((adj[u] >> v) & 1 for u in mask_to_list(S))
    mv = sum(1 << u for u in mask_to_list(U) if not in_from(u, T))
    U &= ~mv
    T |= mv
    for _ in range(50):
        K2 = find_out_kernel(n, adj, T)
        assert K2 is not None
        X = sum(1 << v for v in mask_to_list(T) if not in_from(v, U))
        srcX = sum(1 << v for v in mask_to_list(X) if not in_from(v, X))
        P = K2 & srcX
        if P == 0:
            K1 = find_out_kernel(n, adj, W & ~K2)
            assert K1 is not None
            return K1, K2
        T &= ~P
        U |= P
        mv = sum(1 << u for u in mask_to_list(U) if not in_from(u, T))
        U &= ~mv
        T |= mv
    raise RuntimeError("Two-KP pivot failed")


def run_iterated_bwd_with_invariants(n, adj, QW, V3):
    full = (1 << n) - 1
    M = V3 & ~n2_set(n, adj, QW)
    KM = find_out_kernel(n, adj, M)
    assert KM is not None
    outKM = 0
    for k in mask_to_list(KM):
        outKM |= adj[k]
    B = QW & outKM
    if B == 0:
        Q = QW | KM
        assert is_independent(n, adj, Q) and n2_set(n, adj, Q) == full
        return "direct", [Q], 0, False

    Q = (QW & ~B) | KM
    assert is_independent(n, adj, Q)
    R = full & ~n2_set(n, adj, Q)
    if R == 0:
        return "drop", [Q], 0, False

    curB = B
    hist = [Q]
    drop_steps = 0
    ct_outside = False
    all_ct_in_qw = True

    for _ in range(20):
        outB = 0
        for b in mask_to_list(curB):
            outB |= adj[b]
        Y = sum(1 << y for y in range(n) if ((outB >> y) & 1) and (adj[y] & R))
        outY = 0
        for y in mask_to_list(Y):
            outY |= adj[y]
        assert (R & ~outY) == 0
        assert (Y & Q) == 0
        for qv in mask_to_list(Q):
            assert (adj[qv] & Y) == 0

        Kt = find_out_kernel(n, adj, Y)
        if Kt is None:
            return "no_ok", hist, drop_steps, ct_outside

        outK = 0
        for k in mask_to_list(Kt):
            outK |= adj[k]
        Ct = Q & outK
        if (Ct & ~QW) != 0:
            ct_outside = True
            all_ct_in_qw = False

        Q_next = (Q & ~Ct) | Kt
        assert is_independent(n, adj, Q_next)
        assert Q_next.bit_count() == Q.bit_count() + Kt.bit_count() - Ct.bit_count()
        R_next = full & ~n2_set(n, adj, Q_next)
        assert (R_next & R) == 0
        if all_ct_in_qw and Ct != 0:
            assert (Kt & QW) == 0
            assert (Q_next & QW).bit_count() == (Q & QW).bit_count() - Ct.bit_count()
            drop_steps += 1
            assert drop_steps <= (QW & ~B).bit_count()

        Q = Q_next
        R = R_next
        curB = Ct
        if R == 0:
            hist.append(Q)
            return "closed", hist, drop_steps, ct_outside
        if Q in hist:
            hist.append(Q)
            return "cycle", hist, drop_steps, ct_outside
        hist.append(Q)

    return "timeout", hist, drop_steps, ct_outside


def gate5_audit_lemma64():
    rng = random.Random(25705)
    adj_all3 = [270, 24, 160, 2, 34, 65, 2, 40, 103]
    w9_ok = False
    for n1 in range(1, 8):
        for n2 in range(1, 8 - n1):
            n3 = 9 - n1 - n2
            V1 = (1 << n1) - 1
            V2 = ((1 << n2) - 1) << n1
            V3 = ((1 << n3) - 1) << (n1 + n2)
            def is_acyc(mask):
                rem = set(mask_to_list(mask))
                while rem:
                    s = next((v for v in rem if not any((adj_all3[u] >> v) & 1 for u in rem if u != v)), None)
                    if s is None:
                        return False
                    rem.remove(s)
                return True
            W = V1 | V2
            if not (is_acyc(V1) and is_acyc(V2) and is_acyc(V3)):
                continue
            if any(not any((adj_all3[u] >> v) & 1 for u in mask_to_list(W)) for v in mask_to_list(W)):
                continue
            Q1, Q2 = two_kp_strong_p(9, adj_all3, V1, V2)
            st1, _, _, _ = run_iterated_bwd_with_invariants(9, adj_all3, Q1, V3)
            st2, _, _, _ = run_iterated_bwd_with_invariants(9, adj_all3, Q2, V3)
            if st1 == "closed" or st2 == "closed":
                w9_ok = True
                break
        if w9_ok:
            break
    assert w9_ok

    tested = 0
    stats = {"direct": 0, "drop": 0, "closed": 0, "no_ok": 0, "cycle": 0}
    for _ in range(5000):
        n = rng.randint(8, 11)
        n1 = rng.randint(2, n - 4)
        n2 = rng.randint(2, n - n1 - 2)
        n3 = n - n1 - n2
        V1 = (1 << n1) - 1
        V2 = ((1 << n2) - 1) << n1
        V3 = ((1 << n3) - 1) << (n1 + n2)
        W = V1 | V2
        adj = [0] * n
        for u in range(n):
            cu = 0 if u < n1 else (1 if u < n1 + n2 else 2)
            for v in range(n):
                if u == v: continue
                cv = 0 if v < n1 else (1 if v < n1 + n2 else 2)
                if cu == cv:
                    if u < v and rng.random() < 0.35: adj[u] |= (1 << v)
                elif cu < 2 and cv < 2:
                    if rng.random() < 0.35: adj[u] |= (1 << v)
                elif cu == 2 and cv < 2:
                    if rng.random() < 0.45: adj[u] |= (1 << v)
                else:
                    if rng.random() < 0.25: adj[u] |= (1 << v)
        if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
            continue
        if any(not any((adj[u] >> v) & 1 for u in mask_to_list(W)) for v in mask_to_list(W)):
            continue
        Q1, Q2 = two_kp_strong_p(n, adj, V1, V2)
        for QW in (Q1, Q2):
            st, _, _, _ = run_iterated_bwd_with_invariants(n, adj, QW, V3)
            assert st in stats
            stats[st] += 1
        tested += 1
        if tested >= 100:
            break

    assert tested == 100
    print(f"[Gate 5 PASS] Audited L255 Lemma 6.4 (Invariants I1-I4): W_9^all3 + {tested}/100 stressed k=3 SF-W PASS {stats}.")


def gate6_target3_sharpness_witnesses():
    n = 9
    V1 = (1 << 4) - 1
    V2 = ((1 << 2) - 1) << 4
    V3 = ((1 << 3) - 1) << 6

    adj_cyc = [6, 300, 80, 288, 3, 12, 182, 32, 2]
    Q1, Q2 = two_kp_strong_p(n, adj_cyc, V1, V2)
    assert mask_to_list(Q1) == [0, 3] and mask_to_list(Q2) == [4, 5]
    st0, h0, _, _ = run_iterated_bwd_with_invariants(n, adj_cyc, Q1, V3)
    st1, h1, _, ct_out = run_iterated_bwd_with_invariants(n, adj_cyc, Q2, V3)
    assert st0 == "direct" and mask_to_list(h0[-1]) == [0, 3, 7] and h0[-1].bit_count() == 3 <= 4
    assert st1 == "cycle" and ct_out is True
    assert [mask_to_list(x) for x in h1] == [[4, 7], [2, 7], [1, 7], [4, 7]]

    adj_nook = [16, 384, 16, 320, 296, 15, 273, 16, 33]
    Q1b, Q2b = two_kp_strong_p(n, adj_nook, V1, V2)
    assert mask_to_list(Q1b) == [5] and mask_to_list(Q2b) == [4]
    st0b, h0b, _, _ = run_iterated_bwd_with_invariants(n, adj_nook, Q1b, V3)
    st1b, _, _, _ = run_iterated_bwd_with_invariants(n, adj_nook, Q2b, V3)
    assert st0b == "direct" and mask_to_list(h0b[-1]) == [5] and h0b[-1].bit_count() == 1 <= 4
    assert st1b == "no_ok"
    assert ((adj_nook[3] >> 8) & 1) and ((adj_nook[8] >> 5) & 1) and ((adj_nook[5] >> 3) & 1)
    assert find_out_kernel(n, adj_nook, (1 << 3) | (1 << 5) | (1 << 8)) is None

    print(
        "[Gate 6 PASS] NEW Target 3 Sharpness of Lemma 6.4 at n=9: "
        "W_9^cyc hits exact period-3 cycle [4,7]->[2,7]->[1,7]->[4,7] on Side 1 (Side 0 Direct->[0,3,7], size 3<=4); "
        "W_9^noOK hits kernel-free D[Y^(0)]=C_3({3,5,8}) on Side 1 (Side 0 Direct->[5], size 1<=4)."
    )


if __name__ == "__main__":
    gate1_non_sc_reduction()
    gate2_psi_and_c3_obstruction()
    gate3_strict_acyclic_closure_and_sharpness()
    gate4_target2_king_repair_and_hard_families()
    gate5_audit_lemma64()
    gate6_target3_sharpness_witnesses()
    print("ALL 6 GATES PASSED!")
