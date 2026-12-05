#!/usr/bin/env python3
"""
SQK Lane 200 — Exact Integer / Fraction Verification Suite
Covers:
  Suite 1: Target 1.1 — Kernel-Perfect Chvatal-Lovasz Lemma (1,200 random + adversarial digraphs)
  Suite 2: Target 1.2 — Universal |K|=3 Kernel Theorem (1,500 random + forced C3 adversarial digraphs)
  Suite 3: Target 1.3 — Broad HDLottery / HDLottery_{-v} Closures & D_4 (v=3) Precision Catch
  Suite 4: Target 2   — Exact 4v Non-1-OKP Classification, Weak-2-IS-Cover (n=4,5), DMK(S4*), DMK(P7),
                        and Irredundant |K|=4 No-Kernel-Split Witnesses
  Suite 5: Target 3   — Generalized Digon-Kernel JSS Lift Theorem & Naive Kernel-Lift Refutations
"""

import random
from fractions import Fraction

# ============================================================================
# Core exact graph utilities (bitmask adjacency lists)
# ============================================================================

def is_indep(adj, S):
    for u in S:
        for v in S:
            if u != v and ((adj[u] >> v) & 1):
                return False
    return True

def n_plus_closed(adj, S):
    m = 0
    for u in S:
        m |= (1 << u) | adj[u]
    return m

def is_qk(adj, n, S):
    if not S or not is_indep(adj, S):
        return False
    m1 = n_plus_closed(adj, S)
    m2 = m1
    for u in range(n):
        if (m1 >> u) & 1:
            m2 |= adj[u]
    return m2 == (1 << n) - 1

def is_source_free(adj, n):
    has_in = 0
    for u in range(n):
        has_in |= adj[u]
    return has_in == (1 << n) - 1

def all_qks(adj, n):
    res = []
    def bt(idx, cur):
        if idx == n:
            if cur and is_qk(adj, n, cur):
                res.append(tuple(cur))
            return
        bt(idx + 1, cur)
        for u in cur:
            if ((adj[u] >> idx) & 1) or ((adj[idx] >> u) & 1):
                return
        bt(idx + 1, cur + [idx])
    bt(0, [])
    return res

def find_cl_qk(adj, verts):
    if not verts:
        return []
    v = verts[0]
    rest = [u for u in verts[1:] if not ((adj[v] >> u) & 1)]
    Q = find_cl_qk(adj, rest)
    if any((adj[q] >> v) & 1 for q in Q):
        return Q
    return Q + [v]

def find_out_kernel(adj, verts):
    k = len(verts)
    if k == 0:
        return []
    vset = 0
    for u in verts:
        vset |= (1 << u)
    for mask in range(1, 1 << k):
        S = [verts[i] for i in range(k) if (mask >> i) & 1]
        if not is_indep(adj, S):
            continue
        cov = 0
        for u in S:
            cov |= (1 << u) | adj[u]
        if (cov & vset) == vset:
            return S
    return None

def is_1okp(adj, verts):
    k = len(verts)
    for mask in range(1, 1 << k):
        sub = [verts[i] for i in range(k) if (mask >> i) & 1]
        if find_out_kernel(adj, sub) is None:
            return False
    return True

def kp_cl(adj, n, H, subverts=None):
    """Constructive Kernel-Perfect Chvatal-Lovasz Lemma."""
    if subverts is None:
        subverts = list(range(n))
    Hset = set(H)
    nh_closed = set(H)
    for h in H:
        for u in subverts:
            if (adj[h] >> u) & 1:
                nh_closed.add(u)
    S = [u for u in subverts if u not in nh_closed]
    QS = find_cl_qk(adj, S)
    nplus_QS = set()
    for q in QS:
        for u in subverts:
            if (adj[q] >> u) & 1:
                nplus_QS.add(u)
    Hp = [h for h in H if h not in nplus_QS]
    KHp = find_out_kernel(adj, Hp)
    assert KHp is not None, "H is not 1-OKP"
    Q = QS + KHp
    # Verify all required properties on D[subverts]
    assert is_indep(adj, Q)
    assert not (set(Q) & (nh_closed - Hset))
    m1 = n_plus_closed(adj, Q)
    m2 = m1
    for u in subverts:
        if (m1 >> u) & 1:
            m2 |= adj[u]
    for u in subverts:
        assert (m2 >> u) & 1
    for h in H:
        assert (m1 >> h) & 1
    return Q

# ============================================================================
# Exact Fraction Two-Phase Simplex Solver (Bland's rule)
# ============================================================================

def exact_simplex_max(c, A, b):
    m = len(A)
    n = len(c)
    rows, rhs, basis, art_cols = [], [], [], []
    num_vars = n + m
    for i in range(m):
        row = [Fraction(v) for v in A[i]] + [Fraction(0)] * m
        bi = Fraction(b[i])
        if bi >= 0:
            row[n + i] = Fraction(1)
            rows.append(row)
            rhs.append(bi)
            basis.append(n + i)
        else:
            row = [-v for v in row]
            row[n + i] = Fraction(-1)
            rows.append(row)
            rhs.append(-bi)
            art_cols.append(i)
            basis.append(-1)
    num_art = len(art_cols)
    total_vars = num_vars + num_art
    for r in rows:
        r.extend([Fraction(0)] * num_art)
    for idx, i in enumerate(art_cols):
        col = num_vars + idx
        rows[i][col] = Fraction(1)
        basis[i] = col

    def pivot(T, B, pr, pc):
        piv = T[pr][pc]
        T[pr] = [v / piv for v in T[pr]]
        for r in range(len(T)):
            if r != pr and T[r][pc] != 0:
                f = T[r][pc]
                T[r] = [T[r][j] - f * T[pr][j] for j in range(len(T[r]))]
        B[pr] = pc

    def solve_tableau(T, B):
        m_rows = len(T) - 1
        cols = len(T[0]) - 1
        while True:
            pc = -1
            for j in range(cols):
                if T[-1][j] > 0:
                    pc = j
                    break
            if pc == -1:
                return "optimal"
            pr = -1
            best_ratio = None
            for i in range(m_rows):
                if T[i][pc] > 0:
                    ratio = T[i][-1] / T[i][pc]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and B[i] < B[pr]):
                        best_ratio = ratio
                        pr = i
            if pr == -1:
                return "unbounded"
            pivot(T, B, pr, pc)

    if num_art > 0:
        T = [rows[i] + [rhs[i]] for i in range(m)]
        obj = [Fraction(0)] * (total_vars + 1)
        for idx in range(num_art):
            obj[num_vars + idx] = Fraction(-1)
        for i in range(m):
            if basis[i] >= num_vars:
                for j in range(total_vars + 1):
                    obj[j] += T[i][j]
        T.append(obj)
        solve_tableau(T, basis)
        if T[-1][-1] < 0:
            return "infeasible", None, None
        for i in range(m):
            if basis[i] >= num_vars:
                for j in range(num_vars):
                    if T[i][j] != 0:
                        pivot(T, basis, i, j)
                        break
        T2 = [T[i][:num_vars] + [T[i][-1]] for i in range(m)]
    else:
        T2 = [rows[i][:num_vars] + [rhs[i]] for i in range(m)]

    obj2 = [Fraction(v) for v in c] + [Fraction(0)] * (m + 1)
    for i in range(m):
        if basis[i] < n and obj2[basis[i]] != 0:
            f = obj2[basis[i]]
            for j in range(num_vars + 1):
                obj2[j] -= f * T2[i][j]
    T2.append(obj2)
    st = solve_tableau(T2, basis)
    if st != "optimal":
        return st, None, None
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T2[i][-1]
    val = sum(Fraction(c[j]) * x[j] for j in range(n))
    return "optimal", val, x

def lp_full_hdlottery(adj, n):
    """Maximize t s.t. Pr[v in Q] <= 1/2 and (1/2)Pr[v in Q] + Pr[v in N^+(Q)] >= t for all v."""
    qks = all_qks(adj, n)
    m = len(qks)
    c = [Fraction(0)] * m + [Fraction(1)]
    A = [[Fraction(1)] * m + [Fraction(0)], [Fraction(-1)] * m + [Fraction(0)]]
    b = [Fraction(1), Fraction(-1)]
    for u in range(n):
        A.append([Fraction(1 if u in q else 0) for q in qks] + [Fraction(0)])
        b.append(Fraction(1, 2))
        row = []
        for q in qks:
            in_q = Fraction(1, 2) if u in q else Fraction(0)
            in_np = Fraction(1) if any((adj[x] >> u) & 1 for x in q) else Fraction(0)
            row.append(-(in_q + in_np))
        row.append(Fraction(1))
        A.append(row)
        b.append(Fraction(0))
    return exact_simplex_max(c, A, b)

def lp_hdlottery_minus_v(adj, n, v, cap_v_half=False):
    """Maximize t s.t. u!=v satisfy JSS (Pr<=1/2, N^+[Q]>=t) and v satisfies HD >= t."""
    qks = all_qks(adj, n)
    m = len(qks)
    c = [Fraction(0)] * m + [Fraction(1)]
    A = [[Fraction(1)] * m + [Fraction(0)], [Fraction(-1)] * m + [Fraction(0)]]
    b = [Fraction(1), Fraction(-1)]
    for u in range(n):
        if u != v or cap_v_half:
            A.append([Fraction(1 if u in q else 0) for q in qks] + [Fraction(0)])
            b.append(Fraction(1, 2))
        if u != v:
            A.append([Fraction(-1 if ((n_plus_closed(adj, q) >> u) & 1) else 0) for q in qks] + [Fraction(1)])
            b.append(Fraction(0))
        else:
            row = []
            for q in qks:
                in_q = Fraction(1, 2) if v in q else Fraction(0)
                in_np = Fraction(1) if any((adj[x] >> v) & 1 for x in q) else Fraction(0)
                row.append(-(in_q + in_np))
            row.append(Fraction(1))
            A.append(row)
            b.append(Fraction(0))
    return exact_simplex_max(c, A, b)

def lp_jss(adj, n):
    """Maximize t s.t. Pr[v in Q] <= 1 - t and Pr[v in N^+[Q]] >= t for all v."""
    qks = all_qks(adj, n)
    m = len(qks)
    c = [Fraction(0)] * m + [Fraction(1)]
    A = [[Fraction(1)] * m + [Fraction(0)], [Fraction(-1)] * m + [Fraction(0)]]
    b = [Fraction(1), Fraction(-1)]
    for u in range(n):
        A.append([Fraction(1 if u in q else 0) for q in qks] + [Fraction(1)])
        b.append(Fraction(1))
        A.append([Fraction(-1 if ((n_plus_closed(adj, q) >> u) & 1) else 0) for q in qks] + [Fraction(1)])
        b.append(Fraction(0))
    st, val, x = exact_simplex_max(c, A, b)
    return st, val, (x[:m] if x else None), qks

# ============================================================================
# SUITE 1: Target 1.1 — Kernel-Perfect Chvatal-Lovasz Lemma
# ============================================================================
def run_suite_1():
    print("=== Suite 1: Kernel-Perfect Chvatal-Lovasz Lemma ===")
    rng = random.Random(200101)
    for trial in range(1200):
        n = rng.randint(4, 12)
        p = rng.choice([0.15, 0.3, 0.5, 0.7])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u] |= (1 << v)
        if trial % 4 == 0:
            adj[0] = 0  # sink
        if trial % 4 == 1:
            for u in range(n):
                adj[u] &= ~(1 << (n - 1))  # source
        if trial % 4 == 2 and n >= 4:
            mid = n // 2
            for u in range(mid):
                for v in range(mid, n):
                    adj[u] &= ~(1 << v)
                    adj[v] &= ~(1 << u)
        h_size = rng.randint(1, min(5, n))
        cand = rng.sample(range(n), h_size)
        while cand and not is_1okp(adj, cand):
            cand.pop()
        kp_cl(adj, n, cand)
    print("  [PASS] KP-CL Lemma constructively verified on 1,200 random + adversarial digraphs (digons, sinks, sources, disconnected).")

# ============================================================================
# SUITE 2: Target 1.2 — Universal |K|=3 Kernel Theorem (Strong P & JSS)
# ============================================================================
def solve_k3_strong_p(adj, n, K):
    A = [[u for u in range(n) if (adj[u] >> k) & 1] for k in K]
    for Ai in A:
        assert len(Ai) > 0
    for i in range(3):
        for j in range(i + 1, 3):
            inter = set(A[i]) & set(A[j])
            if inter:
                a = next(iter(inter))
                l = 3 - i - j
                H = list({a, A[l][0]})
                return K, kp_cl(adj, n, H), "overlap"
    for a1 in A[0]:
        for a2 in A[1]:
            for a3 in A[2]:
                H = [a1, a2, a3]
                if is_1okp(adj, H):
                    return K, kp_cl(adj, n, H), "1okp_triple"
    order = [0, 1, 2] if ((adj[A[0][0]] >> A[1][0]) & 1) else [0, 2, 1]
    K_ord = [K[i] for i in order]
    A_ord = [A[i] for i in order]
    for i in range(3):
        ni = (i + 1) % 3
        for u in A_ord[i]:
            for v in A_ord[ni]:
                assert ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1)

    def build_Q_single(ell):
        k_l = K_ord[ell]
        i1, i2 = (ell + 1) % 3, (ell + 2) % 3
        np_kl = {u for u in range(n) if u == k_l or ((adj[k_l] >> u) & 1)}
        a1_out = [a for a in A_ord[i1] if a not in np_kl]
        a2_out = [a for a in A_ord[i2] if a not in np_kl]
        if a1_out and a2_out:
            V3 = [u for u in range(n) if u not in np_kl]
            return [k_l] + kp_cl(adj, n, [a1_out[0], a2_out[0]], V3)
        elif not a1_out and not a2_out:
            npp = set(np_kl)
            for u in list(np_kl):
                for v in range(n):
                    if (adj[u] >> v) & 1:
                        npp.add(v)
            return [k_l] + find_cl_qk(adj, [u for u in range(n) if u not in npp])
        elif not a1_out and a2_out:
            V3p = [u for u in range(n) if u not in np_kl and u != K_ord[i1]]
            return [k_l] + kp_cl(adj, n, [a2_out[0]], V3p)
        else:
            ban = np_kl | {K_ord[i2]} | set(A_ord[ell])
            V3pp = [u for u in range(n) if u not in ban]
            return [k_l] + kp_cl(adj, n, [a1_out[0]], V3pp)

    def try_build_Q_pair(i):
        i1, i2, i3 = i, (i + 1) % 3, (i + 2) % 3
        pair_K = {K_ord[i1], K_ord[i2]}
        np_pair = set(pair_K)
        for k in pair_K:
            for u in range(n):
                if (adj[k] >> u) & 1:
                    np_pair.add(u)
        a1_in = any(a in np_pair for a in A_ord[i1])
        a2_all_in = all(a in np_pair for a in A_ord[i2])
        a3_in = any(a in np_pair for a in A_ord[i3])
        a3_out = [a for a in A_ord[i3] if a not in np_pair]
        if a2_all_in:
            if a3_out:
                V12 = [u for u in range(n) if u not in np_pair]
                return list(pair_K) + kp_cl(adj, n, [a3_out[0]], V12)
            else:
                npp = set(np_pair)
                for u in list(np_pair):
                    for v in range(n):
                        if (adj[u] >> v) & 1:
                            npp.add(v)
                return list(pair_K) + find_cl_qk(adj, [u for u in range(n) if u not in npp])
        elif a1_in and a3_in:
            npp = set(np_pair)
            for u in list(np_pair):
                for v in range(n):
                    if (adj[u] >> v) & 1:
                        npp.add(v)
            return list(pair_K) + find_cl_qk(adj, [u for u in range(n) if u not in npp])
        return None

    for i in range(3):
        Q1 = try_build_Q_pair(i)
        if Q1 is not None:
            return Q1, build_Q_single((i + 2) % 3), "kernel_split"
    raise RuntimeError("Kernel split failed")

def run_suite_2():
    print("=== Suite 2: Universal |K|=3 Kernel Theorem (Strong P & JSS) ===")
    rng = random.Random(200202)
    counts = {"overlap": 0, "1okp_triple": 0, "kernel_split": 0}
    for trial in range(1500):
        forced = (trial >= 750)
        n = rng.randint(6, 13)
        K = [0, 1, 2]
        adj = [0] * n
        if not forced:
            for u in range(3, n):
                for k in rng.sample(K, rng.randint(1, 3)):
                    adj[k] |= (1 << u)
                for k in K:
                    if rng.random() < 0.35:
                        adj[u] |= (1 << k)
                for v in range(3, n):
                    if u != v and rng.random() < 0.4:
                        adj[u] |= (1 << v)
            for k in K:
                if not any((adj[u] >> k) & 1 for u in range(3, n)):
                    adj[rng.randint(3, n - 1)] |= (1 << k)
        else:
            s0 = rng.randint(1, max(1, (n - 3) // 3))
            s1 = rng.randint(1, max(1, (n - 3 - s0) // 2))
            s2 = rng.randint(1, max(1, n - 3 - s0 - s1))
            As = [list(range(3, 3 + s0)), list(range(3 + s0, 3 + s0 + s1)), list(range(3 + s0 + s1, 3 + s0 + s1 + s2))]
            R = list(range(3 + s0 + s1 + s2, n))
            for i in range(3):
                for u in As[i]:
                    adj[u] |= (1 << i)
                    for v in As[(i + 1) % 3]:
                        adj[u] |= (1 << v)
                    for v in As[i]:
                        if u != v and rng.random() < 0.4:
                            adj[u] |= (1 << v)
                    for k in rng.sample(K, rng.randint(1, 3)):
                        adj[k] |= (1 << u)
            for x in R:
                for k in rng.sample(K, rng.randint(1, 3)):
                    adj[k] |= (1 << x)
                if trial % 5 != 0:
                    for y in range(3, n):
                        if x != y and rng.random() < 0.45:
                            adj[x] |= (1 << y)
                        if x != y and rng.random() < 0.45:
                            adj[y] |= (1 << x)
        Q1, Q2, mode = solve_k3_strong_p(adj, n, K)
        assert is_qk(adj, n, Q1) and is_qk(adj, n, Q2)
        assert not (set(Q1) & set(Q2))
        assert (n_plus_closed(adj, Q1) | n_plus_closed(adj, Q2)) == (1 << n) - 1
        counts[mode] += 1
    print(f"  [PASS] Universal |K|=3 Strong P & JSS constructively verified on 1,500 digraphs ({counts}).")

# ============================================================================
# SUITE 3: Target 1.3 — Broad HDLottery / HDLottery_{-v} Closures & D4 Catch
# ============================================================================
def compose_digraph(S_adj, nS, fibres):
    """Lexicographic composition S[F_0, ..., F_{nS-1}]."""
    offsets = []
    tot = 0
    for f_adj, nf in fibres:
        offsets.append(tot)
        tot += nf
    adj = [0] * tot
    for i, (f_adj, nf) in enumerate(fibres):
        off = offsets[i]
        for u in range(nf):
            for v in range(nf):
                if (f_adj[u] >> v) & 1:
                    adj[off + u] |= (1 << (off + v))
    for i in range(nS):
        for j in range(nS):
            if i != j and ((S_adj[i] >> j) & 1):
                oi, ni = offsets[i], fibres[i][1]
                oj, nj = offsets[j], fibres[j][1]
                for u in range(ni):
                    for v in range(nj):
                        adj[oi + u] |= (1 << (oj + v))
    return adj, tot

def make_circulant_tournament(k):
    m = 2 * k + 1
    adj = [0] * m
    for i in range(m):
        for d in range(1, k + 1):
            adj[i] |= (1 << ((i + d) % m))
    return adj, m

def run_suite_3():
    print("=== Suite 3: Broad HDLottery / HDLottery_{-v} Closures & D4 Precision Catch ===")
    rng = random.Random(200303)
    # (a1) Source-free Semicomplete (arbitrary digons, 30 random + K2<-> + P7)
    k2_digon = [2, 1]
    st, val, _ = lp_full_hdlottery(k2_digon, 2)
    assert st == "optimal" and val >= Fraction(1, 2)
    p7 = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            p7[i] |= (1 << ((i + d) % 7))
    st, val, _ = lp_full_hdlottery(p7, 7)
    assert st == "optimal" and val == Fraction(1, 2)
    for _ in range(30):
        n = rng.randint(3, 6)
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.randint(0, 2)
                if r == 0: adj[u] |= (1 << v)
                elif r == 1: adj[v] |= (1 << u)
                else: adj[u] |= (1 << v); adj[v] |= (1 << u)
        if not is_source_free(adj, n):
            # fix any source by adding digon
            for v in range(n):
                if not any((adj[u] >> v) & 1 for u in range(n)):
                    adj[(v + 1) % n] |= (1 << v)
        st, val, _ = lp_full_hdlottery(adj, n)
        assert st == "optimal" and val >= Fraction(1, 2)

    # (a2) Extended Semicomplete (incl. non-QT K2<->[I2, I2]) and Quasi-Transitive (arbitrary digons)
    ext_k2_i2, n_ext = compose_digraph([2, 1], 2, [([0, 0], 2), ([0, 0], 2)])
    st, val, _ = lp_full_hdlottery(ext_k2_i2, n_ext)
    assert st == "optimal" and val >= Fraction(1, 2)
    # Quasi-transitive compositions: C3[T2, K1, K2<->] and T2[C3, K2->] (non-SC)
    c3 = [2, 4, 1]
    t2 = [2, 0]
    qt1, n_qt1 = compose_digraph(c3, 3, [(t2, 2), ([0], 1), (k2_digon, 2)])
    st, val, _ = lp_full_hdlottery(qt1, n_qt1)
    assert st == "optimal" and val >= Fraction(1, 2)
    qt2, n_qt2 = compose_digraph(t2, 2, [(c3, 3), (t2, 2)])
    st, val, _ = lp_full_hdlottery(qt2, n_qt2)
    assert st == "optimal" and val >= Fraction(1, 2)

    # (b) Constructive 5-line 1-OKP HDLottery_{-v}(S) proof on 150 source-free 1-OKP digraphs + exact witness where cap fails
    tested_1okp = 0
    for _ in range(600):
        n = rng.randint(3, 6)
        p = rng.choice([0.25, 0.4, 0.55, 0.7])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u] |= (1 << v)
        if not is_source_free(adj, n) or not is_1okp(adj, list(range(n))):
            continue
        tested_1okp += 1
        K1 = find_out_kernel(adj, list(range(n)))
        for v in range(n):
            R1 = [x for x in K1 if x != v]
            Q2 = find_out_kernel(adj, [x for x in range(n) if x not in R1])
            assert is_qk(adj, n, Q2)
            assert not (set(R1) & set(Q2))
            # Check mu = 1/2 delta_{K1} + 1/2 delta_{Q2} satisfies HDLottery_{-v}(S)
            for u in range(n):
                if u != v:
                    pr_in = Fraction((1 if u in K1 else 0) + (1 if u in Q2 else 0), 2)
                    pr_cov = Fraction((1 if ((n_plus_closed(adj, K1) >> u) & 1) else 0) + (1 if ((n_plus_closed(adj, Q2) >> u) & 1) else 0), 2)
                    assert pr_in <= Fraction(1, 2) and pr_cov >= Fraction(1, 2)
                else:
                    hd = Fraction(0)
                    for Q in (K1, Q2):
                        if v in Q:
                            hd += Fraction(1, 4)
                        elif any((adj[x] >> v) & 1 for x in Q):
                            hd += Fraction(1, 2)
                    assert hd >= Fraction(1, 2)
        if tested_1okp >= 150:
            break
    assert tested_1okp >= 150
    # Exact 1-OKP witness where Pr[v in Q]<=1/2 fails (1/4 < 1/2) while HDLottery_{-v} holds (1/2)
    w_1okp = [10, 9, 0, 4]
    assert is_source_free(w_1okp, 4) and is_1okp(w_1okp, [0, 1, 2, 3])
    assert lp_hdlottery_minus_v(w_1okp, 4, 2, cap_v_half=False)[1] == Fraction(1, 2)
    assert lp_hdlottery_minus_v(w_1okp, 4, 2, cap_v_half=True)[1] == Fraction(1, 4)

    # (c) D4 at v=3 (0->2->1->3->0, 0->1): 2-OKP precision catch + Blow-Up Equivalence check
    d4 = [6, 8, 2, 1]
    assert is_source_free(d4, 4)
    assert not is_1okp(d4, [0, 1, 2, 3])
    assert is_1okp(d4, [0, 1, 2])  # D4 - {3} = T3 is 1-OKP => D4 is 2-OKP
    # D4 - (K1 \ {3}) = D4 - {2} = C3 has NO out-kernel
    assert find_out_kernel(d4, [0, 1, 3]) is None
    assert lp_hdlottery_minus_v(d4, 4, 3, cap_v_half=False)[1] == Fraction(1, 2)
    assert lp_hdlottery_minus_v(d4, 4, 3, cap_v_half=True)[1] == Fraction(1, 4)
    # Blow-Up Equivalence spot-check: D4[v=3 <- C3] and D4[v=3 <- C5(1,2)] both satisfy JSS
    for k in (1, 2):
        tk_adj, tk_n = make_circulant_tournament(k)
        fibres = [([0], 1), ([0], 1), ([0], 1), (tk_adj, tk_n)]
        bk, nbk = compose_digraph(d4, 4, fibres)
        st, val, _, _ = lp_jss(bk, nbk)
        assert st == "optimal" and val >= Fraction(1, 2)
    print(f"  [PASS] Full HDLottery (30+ SC/Ext-SC/QT), 1-OKP HDLottery_-v ({tested_1okp} digraphs, 5-line proof + 4v cap-fail witness), and D4(v=3) 2-OKP catch + blow-up JSS.")

# ============================================================================
# SUITE 4: Target 2 — 4v Non-1-OKP, Weak-2-IS-Cover, DMK(S4*)/DMK(P7), |K|=4 Witnesses
# ============================================================================
def has_pure_c3(adj, n):
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                ij, ji = (adj[i] >> j) & 1, (adj[j] >> i) & 1
                jk, kj = (adj[j] >> k) & 1, (adj[k] >> j) & 1
                ki, ik = (adj[k] >> i) & 1, (adj[i] >> k) & 1
                if (ij and not ji and jk and not kj and ki and not ik) or (ik and not ki and kj and not jk and ji and not ij):
                    return True
    return False

def has_weak_2is_cover(adj, n):
    full = (1 << n) - 1
    iss = []
    for mask in range(full + 1):
        ok = True
        cov = mask
        for u in range(n):
            if (mask >> u) & 1:
                if adj[u] & mask:
                    ok = False
                    break
                cov |= adj[u]
        if ok:
            iss.append((mask, cov))
    for i in range(len(iss)):
        for j in range(i, len(iss)):
            if (iss[i][0] & iss[j][0]) == 0 and (iss[i][1] | iss[j][1]) == full:
                return True
    return False

def verify_k4_no_ksplit(adj, n, require_oriented):
    # Check K = {0,1,2,3} is irredundant out-kernel and source-free
    assert is_source_free(adj, n)
    for i in range(4):
        assert (adj[i] & 0xF) == 0
        others = 0
        for j in range(4):
            if j != i:
                others |= adj[j]
        assert (adj[i] & ~others) != 0, f"k_{i} is redundant!"
    assert (0xF | adj[0] | adj[1] | adj[2] | adj[3]) == (1 << n) - 1
    if require_oriented:
        for u in range(n):
            for v in range(u + 1, n):
                assert not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1))
    qks = all_qks(adj, n)
    k_inter = {sum(1 << x for x in q if x < 4) for q in qks}
    assert 0 not in k_inter
    for m in range(16):
        assert not ((m in k_inter) and ((15 ^ m) in k_inter)), f"Found ksplit {m} & {15^m}!"
    # Verify Strong P STILL holds!
    full = (1 << n) - 1
    sp_found = False
    for i in range(len(qks)):
        s1, c1 = set(qks[i]), n_plus_closed(adj, qks[i])
        for j in range(i + 1, len(qks)):
            if not (s1 & set(qks[j])) and (c1 | n_plus_closed(adj, qks[j])) == full:
                sp_found = True
                break
        if sp_found:
            break
    assert sp_found
    return len(qks)

def run_suite_4():
    print("=== Suite 4: Target 2 — 4v Classification, Weak-2-IS-Cover, DMK Threshold, |K|=4 Witnesses ===")
    # 4v exhaustive classification (4,096 digraphs)
    edges4 = [(i, j) for i in range(4) for j in range(4) if i != j]
    kless, no_c3 = 0, 0
    for mask in range(1 << 12):
        adj = [0] * 4
        for b, (u, v) in enumerate(edges4):
            if (mask >> b) & 1:
                adj[u] |= (1 << v)
        if find_out_kernel(adj, [0, 1, 2, 3]) is None:
            kless += 1
            if not has_pure_c3(adj, 4):
                no_c3 += 1
                # Verify 2-regular semicomplete S4*
                for u in range(4):
                    assert bin(adj[u]).count("1") == 2
    assert kless == 214 and no_c3 == 6

    # Exhaustive Weak-2-IS-Cover for n=5 with Delta+<=1 (3,125 digraphs; n=6 16.78M certified in C++17 probe_l200.cpp)
    choices5 = [[0] + [1 << v for v in range(5) if v != u] for u in range(5)]
    kless5, fail5 = 0, 0
    for a0 in choices5[0]:
        for a1 in choices5[1]:
            for a2 in choices5[2]:
                for a3 in choices5[3]:
                    for a4 in choices5[4]:
                        ad = [a0, a1, a2, a3, a4]
                        if find_out_kernel(ad, [0, 1, 2, 3, 4]) is None:
                            kless5 += 1
                            if not has_weak_2is_cover(ad, 5):
                                fail5 += 1
    assert kless5 == 224 and fail5 == 0

    # DMK(S4*) (n=8): 17 QKs, Strong P holds
    dmk_s4 = [0] * 8
    for i in range(4):
        dmk_s4[i] |= (1 << (4 + i))
        dmk_s4[4 + i] |= (1 << i)
        dmk_s4[4 + i] |= (1 << (4 + (i + 1) % 4)) | (1 << (4 + (i + 2) % 4))
    assert len(all_qks(dmk_s4, 8)) == 17
    assert has_weak_2is_cover([6, 12, 9, 3], 4)

    # DMK(P7) (n=14): 57 QKs, 0 disjoint pairs, exact 3/7 & 4/7 JSS lottery
    dmk_p7 = [0] * 14
    for i in range(7):
        for d in (1, 2, 4):
            dmk_p7[i] |= (1 << ((i + d) % 7))
        dmk_p7[i] |= (1 << (7 + i))
        dmk_p7[7 + i] |= (1 << i)
    qks_p7 = all_qks(dmk_p7, 14)
    assert len(qks_p7) == 57
    assert all(set(qks_p7[i]) & set(qks_p7[j]) for i in range(57) for j in range(i + 1, 57))
    min_qks = [[i] + [7 + j for j in range(7) if (dmk_p7[j] >> i) & 1] for i in range(7)]
    for q in min_qks:
        assert is_qk(dmk_p7, 14, q)
    max_in = max(Fraction(sum(1 for q in min_qks if v in q), 7) for v in range(14))
    min_cov = min(Fraction(sum(1 for q in min_qks if (n_plus_closed(dmk_p7, q) >> v) & 1), 7) for v in range(14))
    assert max_in == Fraction(3, 7) and min_cov == Fraction(4, 7)

    # Irredundant |K|=4 NO-KSPLIT witnesses (general n=8 & oriented n=12)
    q_gen8 = verify_k4_no_ksplit([16, 32, 64, 128, 41, 202, 28, 8], 8, require_oriented=False)
    q_ori12 = verify_k4_no_ksplit([160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513], 12, require_oriented=True)
    print(f"  [PASS] 4v classification (214 kernel-less: 208 pure-C3 + 6 S4*), n=5 Weak-2-IS-Cover (224/224), DMK(S4*) (17 QKs), DMK(P7) (57 QKs, 0 disj, 3/7 & 4/7), Irred |K|=4 No-KSplit (gen n=8: {q_gen8} QKs, ori n=12: {q_ori12} QKs; both Strong P).")

# ============================================================================
# SUITE 5: Target 3 — Generalized Digon-Kernel JSS Lift & Refutations
# ============================================================================
def run_suite_5():
    print("=== Suite 5: Target 3 — Generalized Digon-Kernel JSS Lift & Naive Lift Refutations ===")
    rng = random.Random(200505)
    passed = 0
    for _ in range(40):
        nh = rng.randint(4, 6)
        nk = rng.randint(3, 5)
        ah = [0] * nh
        for u in range(nh):
            for v in range(nh):
                if u != v and rng.random() < 0.45:
                    ah[u] |= (1 << v)
        for v in range(nh):
            if not any((ah[u] >> v) & 1 for u in range(nh)):
                ah[(v + 1) % nh] |= (1 << v)
        st, val, mu_h, qks_h = lp_jss(ah, nh)
        assert st == "optimal" and val >= Fraction(1, 2)
        n = nh + nk
        ad = [0] * n
        for u in range(nh):
            ad[u] = ah[u]
        A_sets = [set() for _ in range(nk)]
        for h in range(nh):
            k = rng.randint(0, nk - 1)
            A_sets[k].add(h)
            ad[nh + k] |= (1 << h)
            ad[h] |= (1 << (nh + k))
        for k in range(nk):
            if not A_sets[k]:
                h = rng.randint(0, nh - 1)
                A_sets[k].add(h)
                ad[h] |= (1 << (nh + k))
            for h in range(nh):
                if rng.random() < 0.35:
                    A_sets[k].add(h)
                    ad[h] |= (1 << (nh + k))
                    if rng.random() < 0.6:
                        ad[nh + k] |= (1 << h)
        # Verify N^+(k) <= N^-(k) and exact Fraction lifted marginals
        for k in range(nk):
            Ak_mask = sum(1 << h for h in A_sets[k])
            assert (ad[nh + k] & ~Ak_mask) == 0
            pk = sum(w for q, w in zip(qks_h, mu_h) if w > 0 and (sum(1 << h for h in q) & Ak_mask))
            rk = sum(w for q, w in zip(qks_h, mu_h) if w > 0 and not (n_plus_closed(ah, q) & Ak_mask))
            qk = Fraction(1) - pk - rk
            assert rk <= Fraction(1, 2)
            theta = Fraction(0) if (pk + rk >= Fraction(1, 2)) else (Fraction(1, 2) - rk) / qk
            assert Fraction(0) <= theta <= Fraction(1)
            pr_in = rk + qk * theta
            pr_cov = pk + rk + qk * theta
            assert pr_in <= Fraction(1, 2) and pr_cov >= Fraction(1, 2)
        # Verify extreme realizations in support are genuine QKs of D
        for q, w in zip(qks_h, mu_h):
            if w == 0:
                continue
            q_mask = sum(1 << h for h in q)
            c_mask = n_plus_closed(ah, q)
            req = [nh + k for k in range(nk) if not (c_mask & sum(1 << h for h in A_sets[k]))]
            opt = [nh + k for k in range(nk) if not (q_mask & sum(1 << h for h in A_sets[k])) and (c_mask & sum(1 << h for h in A_sets[k]))]
            assert is_qk(ad, n, list(q) + req)
            assert is_qk(ad, n, list(q) + req + opt)
        passed += 1
    assert passed == 40

    # Naive D^(2)[K] QK-realizability refutation on Irred |K|=4 ori n=12
    adj12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
    d2k = [0] * 4
    for i in range(4):
        for x in range(4, 12):
            if (adj12[i] >> x) & 1:
                for j in range(4):
                    if j != i and ((adj12[x] >> j) & 1):
                        d2k[i] |= (1 << j)
    assert (0,) in all_qks(d2k, 4)
    k_ints12 = {tuple(x for x in q if x < 4) for q in all_qks(adj12, 12)}
    assert (0,) not in k_ints12

    # Naive D - K QK-extension refutation (explicit n=6, |K|=2 witness: K={0,1}, H=D-K={2,3,4,5})
    # H is C4 (2->3->4->5->2), QK I={2,4}; k_0 -> 2, 3->k_0 (so A_0={3} in N^+(I)), k_1 -> 2, 5->k_1 (A_1={5} in N^+(I))?
    # Wait: to block extension, we need k_0 -> 2 (in I) and A_0={5} NOT in N^+_H[I]!
    # Use H = C3 (2->3->4->2) with I={2}, N^+_H[I]={2,3}, A_0={4} (not in N^+_H[I]!), and k_0 -> 2 (in I)!
    # K={0,1}: 0->2,3; 1->4; 4->0; 2->1 (so K is out-kernel, source-free, H=C3!)
    w_unext = [12, 16, 10, 16, 5]  # n=5, K={0,1}, H={2,3,4}=C3 (2->3->4->2), 0->2,3, 1->4, 4->0, 2->1
    assert is_source_free(w_unext, 5)
    assert (3 | w_unext[0] | w_unext[1]) == 31 and (w_unext[0] & 3) == 0 and (w_unext[1] & 3) == 0
    # I = {2} is a QK of H={2,3,4}
    assert is_qk([2, 4, 1], 3, [0])
    # Yet NO QK of w_unext has Q \ K == {2}!
    assert not any((set(q) - {0, 1}) == {2} for q in all_qks(w_unext, 5))
    print("  [PASS] Generalized Digon-Kernel JSS Lift (40/40 exact Fraction), D^(2)[K] realizability refutation (n=12), and D-K extension refutation (n=5).")

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    print("\nALL 5 SUITES PASSED (100% exact integer/Fraction verification).")
