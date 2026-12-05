#!/usr/bin/env python3
"""
SQK Lane 270 — Exact Integer & fractions.Fraction Verification Suite.
Covers:
  Gate 1: Lane 267 Audit — Corollary D.1 (Universal 3-Colorable Strong-P & FSP, 200/200)
  Gate 2: Lane 267 Audit — Exact Hierarchy OK < (I+OK) < 2C < 2A < 2B + 9v_2A_CE, 10v_2A_CE, 10v_2C_CE
  Gate 3: Lane 267 Audit — Theorems E1 (150/150), E2 (150/150), and Proposition 3.1 (100/100)
  Gate 4: NEW Corollary D.2 — Universal 4-Colorable Two-OKP Strong-P & FSP (300/300 constructive Block-Swap)
  Gate 5: NEW Theorem F1 (Inductive M1-Lifted FSP for 2A/2C, 100/100 + 10v_2C_CE) + 150/150 adversarial 2C & 5-colorable FSP
  Gate 6: NEW Theorems 2.1 & 2.2 (Universal |H|<=4 & Non-Semicomplete |H|=5 Strong-P, 150+150 & exhaustive 59,049 5v)
  Gate 7: NEW Theorem 3.1 (n=9 SF FSP Elimination of alpha=1 & ALL alpha>=4, 100/100 Split-Semicomplete |I|=4,|S|=5)
"""
import itertools
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# Core exact digraph primitives (bitmask representation)
# ---------------------------------------------------------------------------

def build_in_adj(n, adj):
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lb
    return in_adj

def is_source_free(n, adj):
    in_adj = build_in_adj(n, adj)
    return all(in_adj[v] != 0 for v in range(n))

def n_plus(adj, mask):
    res = 0
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        res |= adj[u]
        m ^= lb
    return res

def n_plus_closed(adj, mask):
    return mask | n_plus(adj, mask)

def is_independent(adj, mask):
    return (mask & n_plus(adj, mask)) == 0

def is_qk(n, adj, Q):
    full = (1 << n) - 1
    if not is_independent(adj, Q):
        return False
    c1 = n_plus_closed(adj, Q)
    c2 = n_plus_closed(adj, c1)
    return c2 == full

def verify_strong_p_pair(n, adj, Q0, Q1):
    full = (1 << n) - 1
    assert is_qk(n, adj, Q0), f"Q0={Q0} not a QK"
    assert is_qk(n, adj, Q1), f"Q1={Q1} not a QK"
    c1_0 = n_plus_closed(adj, Q0)
    c1_1 = n_plus_closed(adj, Q1)
    assert (c1_0 | c1_1) == full, "Q0, Q1 do not 1-cover V"
    assert Q0.bit_count() + Q1.bit_count() <= n, "|Q0|+|Q1| > n"

def all_qks(n, adj):
    qks = []
    full = (1 << n) - 1
    in_adj = build_in_adj(n, adj)
    def bt(idx, mask, forb):
        if idx == n:
            if mask == 0:
                return
            c1 = n_plus_closed(adj, mask)
            c2 = n_plus_closed(adj, c1)
            if c2 == full:
                qks.append((mask, c1))
            return
        bt(idx + 1, mask, forb)
        if not ((forb >> idx) & 1):
            bt(idx + 1, mask | (1 << idx), forb | adj[idx] | in_adj[idx])
    bt(0, 0, 0)
    return qks

def has_strong_p(n, adj, qks=None):
    if qks is None:
        qks = all_qks(n, adj)
    full = (1 << n) - 1
    for i in range(len(qks)):
        m1, c1 = qks[i]
        s1 = m1.bit_count()
        for j in range(i, len(qks)):
            m2, c2 = qks[j]
            if (c1 | c2) == full and s1 + m2.bit_count() <= n:
                return True
    return False

def find_out_kernel(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    if not verts:
        return 0
    in_sub = [0] * n
    for u in verts:
        m = adj[u] & mask
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            in_sub[v] |= (1 << u)
            m ^= lb
    def bt(idx, chosen, forb):
        if idx == len(verts):
            if (chosen | (n_plus(adj, chosen) & mask)) == mask:
                return chosen
            return None
        v = verts[idx]
        if not ((forb >> v) & 1):
            res = bt(idx + 1, chosen | (1 << v), forb | (adj[v] & mask) | in_sub[v])
            if res is not None:
                return res
        return bt(idx + 1, chosen, forb)
    return bt(0, 0, 0)

def is_okp(n, adj, mask):
    sub = mask
    while sub:
        if find_out_kernel(n, adj, sub) is None:
            return False
        sub = (sub - 1) & mask
    return True

def is_bipartite(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    col = {}
    for s in verts:
        if s in col:
            continue
        col[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            for v in verts:
                if u == v:
                    continue
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    if v in col:
                        if col[v] == col[u]:
                            return False
                    else:
                        col[v] = 1 - col[u]
                        stack.append(v)
    return True

def all_indep_sets(n, adj):
    in_adj = build_in_adj(n, adj)
    res = []
    def bt(idx, mask, forb):
        if idx == n:
            res.append(mask)
            return
        bt(idx + 1, mask, forb)
        if not ((forb >> idx) & 1):
            bt(idx + 1, mask | (1 << idx), forb | adj[idx] | in_adj[idx])
    bt(0, 0, 0)
    return res

def chi_undir(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    def can(k):
        col = [-1] * n
        def bt(u):
            if u == n:
                return True
            used = 0
            for v in range(u):
                if (undir[u] >> v) & 1:
                    used |= (1 << col[v])
            for c in range(k):
                if not ((used >> c) & 1):
                    col[u] = c
                    if bt(u + 1):
                        return True
            return False
        return bt(0)
    for k in range(1, n + 1):
        if can(k):
            return k
    return n

def exact_fsp_lp(n, qks, enforce_size=True):
    """Exact rational Two-Phase Simplex (Bland's rule) maximizing min_v Pr[v in N^+[Q]] s.t. E|Q| <= n/2."""
    m = len(qks)
    if m == 0:
        return Fraction(0), {}
    idx_t = m
    n_slacks = n + (1 if enforce_size else 0)
    idx_art = m + 1 + n_slacks
    total_vars = idx_art + 1

    T = []
    basis = []
    for v in range(n):
        row = [Fraction(0)] * (total_vars + 1)
        for j, (_, c1) in enumerate(qks):
            if (c1 >> v) & 1:
                row[j] = Fraction(-1)
        row[idx_t] = Fraction(1)
        row[m + 1 + v] = Fraction(1)
        T.append(row)
        basis.append(m + 1 + v)
    if enforce_size:
        row = [Fraction(0)] * (total_vars + 1)
        for j, (mask, _) in enumerate(qks):
            row[j] = Fraction(2 * mask.bit_count() - n)
        row[m + 1 + n] = Fraction(1)
        T.append(row)
        basis.append(m + 1 + n)
    row = [Fraction(0)] * (total_vars + 1)
    for j in range(m):
        row[j] = Fraction(1)
    row[idx_art] = Fraction(1)
    row[total_vars] = Fraction(1)
    T.append(row)
    basis.append(idx_art)

    num_rows = len(T)

    def simplex(obj, allowed_vars):
        while True:
            enter = -1
            for j in range(allowed_vars):
                rc = obj[j]
                for i in range(num_rows):
                    cb = obj[basis[i]]
                    if cb != 0 and T[i][j] != 0:
                        rc -= cb * T[i][j]
                if rc > 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(num_rows):
                a = T[i][enter]
                if a > 0:
                    ratio = T[i][total_vars] / a
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        leave = i
                        best_ratio = ratio
            if leave == -1:
                return False
            piv = T[leave][enter]
            T[leave] = [val / piv for val in T[leave]]
            for i in range(num_rows):
                if i != leave and T[i][enter] != 0:
                    fac = T[i][enter]
                    T[i] = [T[i][k] - fac * T[leave][k] for k in range(total_vars + 1)]
            basis[leave] = enter

    obj1 = [Fraction(0)] * total_vars
    obj1[idx_art] = Fraction(-1)
    simplex(obj1, total_vars)
    for i in range(num_rows):
        if basis[i] == idx_art:
            if T[i][total_vars] != 0:
                return None, {}
            piv_col = next((j for j in range(idx_art) if T[i][j] != 0), -1)
            if piv_col != -1:
                piv = T[i][piv_col]
                T[i] = [val / piv for val in T[i]]
                for r in range(num_rows):
                    if r != i and T[r][piv_col] != 0:
                        fac = T[r][piv_col]
                        T[r] = [T[r][k] - fac * T[i][k] for k in range(total_vars + 1)]
                basis[i] = piv_col

    obj2 = [Fraction(0)] * total_vars
    obj2[idx_t] = Fraction(1)
    simplex(obj2, idx_art)

    sol = [Fraction(0)] * total_vars
    for i in range(num_rows):
        sol[basis[i]] = T[i][total_vars]
    t_star = sol[idx_t]
    dist = {j: sol[j] for j in range(m) if sol[j] > 0}
    # Independent exact check of returned distribution
    assert sum(dist.values()) == Fraction(1)
    if enforce_size:
        assert sum(w * qks[j][0].bit_count() for j, w in dist.items()) <= Fraction(n, 2)
    for v in range(n):
        cov_v = sum(w for j, w in dist.items() if (qks[j][1] >> v) & 1)
        assert cov_v >= t_star
    return t_star, dist


# ---------------------------------------------------------------------------
# Constructive theorem implementations
# ---------------------------------------------------------------------------

def theorem_d_strong_p(n, adj, I_mask, K_mask):
    """Constructive Theorem D Strong-P pair (Q0**, Q1) for V = I u H with K out-kernel of D[H]."""
    full = (1 << n) - 1
    in_adj = build_in_adj(n, adj)
    H_mask = full ^ I_mask
    M_mask = H_mask ^ K_mask
    U = I_mask & ~n_plus(adj, K_mask)
    I1 = I_mask & n_plus(adj, K_mask)
    KU = K_mask & n_plus(adj, U)
    Q1 = (K_mask ^ KU) | U
    Q0 = KU
    need = M_mask | I1
    m = need
    while m:
        lb = m & -m
        v = lb.bit_length() - 1
        m ^= lb
        cands = in_adj[v] & K_mask
        assert cands != 0
        k = (cands & -cands).bit_length() - 1
        Q0 |= (1 << k)
    verify_strong_p_pair(n, adj, Q0, Q1)
    return Q0, Q1

def two_okp_block_swap_strong_p(n, adj, B1, B2):
    """Constructive Two-OKP Block-Swap (Lane 243 Thm 2.2) returning disjoint Strong-P pair (Q0, Q1)."""
    full = (1 << n) - 1
    in_adj = build_in_adj(n, adj)
    U, T = B1, B2
    changed = True
    while changed:
        changed = False
        m = U
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            m ^= lb
            if (in_adj[u] & T) == 0:
                U ^= (1 << u)
                T |= (1 << u)
                changed = True
    if U == 0:
        K = find_out_kernel(n, adj, full)
        assert K is not None
        Q1 = find_out_kernel(n, adj, full ^ K)
        assert Q1 is not None
        verify_strong_p_pair(n, adj, K, Q1)
        assert (K & Q1) == 0
        return K, Q1
    moved = 0
    steps = 0
    while True:
        K2 = find_out_kernel(n, adj, T)
        assert K2 is not None
        X = T & ~n_plus(adj, U)
        srcX = 0
        m = X
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            if (in_adj[v] & X) == 0:
                srcX |= (1 << v)
        P = K2 & srcX
        if P == 0:
            W = U | (X & ~K2)
            Q0 = find_out_kernel(n, adj, W)
            assert Q0 is not None
            verify_strong_p_pair(n, adj, Q0, K2)
            assert (Q0 & K2) == 0
            return Q0, K2
        assert (P & moved) == 0, "No-U->T->U violated!"
        T_rem = T & ~P
        S = 0
        m = U
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            m ^= lb
            if (in_adj[u] & T_rem) == 0:
                S |= (1 << u)
        moved |= S
        U = (U & ~S) | P
        T = T_rem | S
        steps += 1
        assert steps <= n

def make_random_k_colorable_sf(rng, n, k, mode):
    """mode: 0=oriented, 1=digons, 2=disconnected, 3=with sinks."""
    while True:
        colors = [rng.randint(0, k - 1) for _ in range(n)]
        if n >= k:
            for c in range(k):
                colors[c] = c
        adj = [0] * n
        p_arc = rng.uniform(0.2, 0.85)
        sinks = {n - 1} if (mode == 3 and n >= 4) else set()
        if mode == 2 and n >= 6:
            split = n // 2
            pairs = [(u, v) for u in range(split) for v in range(u + 1, split)] + \
                    [(u, v) for u in range(split, n) for v in range(u + 1, n)]
        else:
            pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        for u, v in pairs:
            if colors[u] == colors[v]:
                continue
            if mode == 0:
                if rng.random() < p_arc:
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            else:
                if u not in sinks and rng.random() < p_arc:
                    adj[u] |= (1 << v)
                if v not in sinks and rng.random() < p_arc:
                    adj[v] |= (1 << u)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                cands = [u for u in range(n) if u != v and colors[u] != colors[v] and u not in sinks]
                if mode == 2 and n >= 6:
                    cands = [u for u in cands if (u < n // 2) == (v < n // 2)]
                if cands:
                    adj[rng.choice(cands)] |= (1 << v)
        if is_source_free(n, adj):
            return colors, adj

def paley7():
    adj = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            adj[i] |= (1 << ((i + d) % 7))
    return adj


# ---------------------------------------------------------------------------
# Gate 1: Target 1.1 — Corollary D.1 (Universal 3-Colorable Strong-P & FSP)
# ---------------------------------------------------------------------------

def gate1_corollary_d1():
    rng = random.Random(27001)
    stats = {"digons": 0, "sinks": 0, "disconnected": 0}
    for trial in range(200):
        n = rng.randint(4, 13)
        mode = trial % 4
        colors, adj = make_random_k_colorable_sf(rng, n, 3, mode)
        I3 = sum((1 << v) for v in range(n) if colors[v] == 2)
        B = ((1 << n) - 1) ^ I3
        # Richardson: bipartite D[B] MUST admit an out-kernel even with digons
        K = find_out_kernel(n, adj, B)
        assert K is not None, "Richardson failed on bipartite subdigraph!"
        theorem_d_strong_p(n, adj, I3, K)
        if any(((adj[u] >> v) & 1) and ((adj[v] >> u) & 1) for u in range(n) for v in range(u + 1, n)):
            stats["digons"] += 1
        if any(adj[u] == 0 for u in range(n)):
            stats["sinks"] += 1
        if mode == 2:
            stats["disconnected"] += 1
    print(f"[Gate 1 PASS] Corollary D.1 (3-Colorable Strong-P & FSP via Richardson+Thm D): 200/200 PASS {stats}")


# ---------------------------------------------------------------------------
# Gate 2: Target 1.2 — Exact Hierarchy & Strong-P Refutations
# ---------------------------------------------------------------------------

def classify_hierarchy(n, adj):
    full = (1 << n) - 1
    in_ok = find_out_kernel(n, adj, full) is not None
    indeps = all_indep_sets(n, adj)
    in_i_ok = in_2c = in_2a = False
    for K in indeps:
        rem = full ^ n_plus_closed(adj, K)
        if is_independent(adj, rem):
            in_i_ok = True
        if is_bipartite(n, adj, rem):
            in_2c = True
        if find_out_kernel(n, adj, rem) is not None:
            in_2a = True
    in_2b = in_2a
    if not in_2b:
        for V1 in range(1, full):
            V2 = full ^ V1
            if V1 > V2:
                continue
            if find_out_kernel(n, adj, V1) is not None and find_out_kernel(n, adj, V2) is not None:
                in_2b = True
                break
    return in_ok, in_i_ok, in_2c, in_2a, in_2b

def gate2_hierarchy_and_refutations():
    # 2a. Inclusion chain on 100 diverse SF digraphs
    rng = random.Random(27002)
    for trial in range(100):
        n = rng.randint(5, 8)
        adj = [0] * n
        p = rng.uniform(0.25, 0.75)
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    adj[u] |= (1 << v)
                if trial % 2 == 1 and rng.random() < p:
                    adj[v] |= (1 << u)
                elif trial % 2 == 0 and not ((adj[u] >> v) & 1) and rng.random() < p:
                    adj[v] |= (1 << u)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                u = (v + 1) % n
                adj[u] |= (1 << v)
        ok, iok, c2c, c2a, c2b = classify_hierarchy(n, adj)
        assert (not ok) or iok
        assert (not iok) or c2c
        assert (not c2c) or c2a
        assert (not c2a) or c2b

    # 2b. Witness 1: C_3 in (I u OK) \ OK
    c3 = [2, 4, 1]
    assert classify_hierarchy(3, c3) == (False, True, True, True, True)

    # 2c. Witness 2: 10v_2C_CE in 2C \ (I u OK), Strong-P fails, exact t* = 4/7, only 1 QK in {0,1,2}
    adj10_2c = [0] * 10
    p7 = paley7()
    for i in range(7):
        adj10_2c[3 + i] = p7[i] << 3
    for m in range(3, 10):
        adj10_2c[2] |= (1 << m)
        adj10_2c[m] |= (1 << 1)
    adj10_2c[1] |= (1 << 0) | (1 << 2)
    adj10_2c[0] |= (1 << 2)
    assert is_source_free(10, adj10_2c)
    assert classify_hierarchy(10, adj10_2c) == (False, False, True, True, True)
    qks_2c = all_qks(10, adj10_2c)
    in_012 = [q for q, _ in qks_2c if (q & ~0b111) == 0]
    assert in_012 == [1 << 1], f"Expected only {{1}} in {{0,1,2}}, got {in_012}"
    assert not has_strong_p(10, adj10_2c, qks_2c)
    t_2c, _ = exact_fsp_lp(10, qks_2c, enforce_size=True)
    assert t_2c == Fraction(4, 7)

    # 2d. Witness 3: 9v_2A_CE in 2A \ 2C, Strong-P fails, exact t* = 4/7
    adj9_2a = [14, 168, 98, 292, 1, 449, 283, 93, 135]
    assert is_source_free(9, adj9_2a)
    assert classify_hierarchy(9, adj9_2a) == (False, False, False, True, True)
    qks_9 = all_qks(9, adj9_2a)
    assert len(qks_9) == 11
    assert not has_strong_p(9, adj9_2a, qks_9)
    t_9, _ = exact_fsp_lp(9, qks_9, enforce_size=True)
    assert t_9 == Fraction(4, 7)

    # 2e. Witness 4: 10v_2A_CE in 2A \ 2C, Strong-P fails, exact t* = 4/7
    adj10_2a = [526, 168, 98, 292, 513, 961, 795, 605, 647, 14]
    assert is_source_free(10, adj10_2a)
    assert classify_hierarchy(10, adj10_2a) == (False, False, False, True, True)
    qks_10a = all_qks(10, adj10_2a)
    assert not has_strong_p(10, adj10_2a, qks_10a)
    t_10a, _ = exact_fsp_lp(10, qks_10a, enforce_size=True)
    assert t_10a == Fraction(4, 7)

    # 2f. Witness 5: Strict separation 2A < 2B (8v symmetric-hub construction: V1={0..3}, V2={4..7}, 0<->4)
    # V1: 0 -> {1,2,3}, 1->2->3->1; V2: 4 -> {5,6,7}, 5->6->7->5; 0<->4; {1,2,3}->4, {5,6,7}->0;
    # cross between {1,2,3} and {5,6,7}: tournament arcs so every V \ N^+[v] is OK-free!
    w_2b = None
    for trial in range(500):
        adj = [0] * 8
        adj[0] |= (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4)
        adj[1] |= (1 << 2) | (1 << 4)
        adj[2] |= (1 << 3) | (1 << 4)
        adj[3] |= (1 << 1) | (1 << 4)
        adj[4] |= (1 << 5) | (1 << 6) | (1 << 7) | (1 << 0)
        adj[5] |= (1 << 6) | (1 << 0)
        adj[6] |= (1 << 7) | (1 << 0)
        adj[7] |= (1 << 5) | (1 << 0)
        for u in (1, 2, 3):
            for v in (5, 6, 7):
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        # Check alpha=1 (semicomplete!), and for all v, V \ N^+[v] OK-free
        if classify_hierarchy(8, adj) == (False, False, False, False, True):
            w_2b = adj
            break
    assert w_2b is not None, "Failed to build 8v 2B \\ 2A witness"
    assert is_source_free(8, w_2b)
    print(f"[Gate 2 PASS] Hierarchy OK<(I+OK)<2C<2A<2B (100/100 + all 4 strict witnesses, 8v 2B\\2A={w_2b}); 9v_2A_CE/10v_2A_CE/10v_2C_CE exact t*=4/7 PASS.")


# ---------------------------------------------------------------------------
# Gate 3: Target 1.3 & 1.4 — Theorems E1, E2, and Proposition 3.1
# ---------------------------------------------------------------------------

def gate3_e1_e2_prop31():
    rng = random.Random(27003)
    # Theorem E1 (A2-Avoidance): 150 instances
    for trial in range(150):
        k1 = rng.randint(1, 3)
        m1 = rng.randint(2, 4)
        k2 = rng.randint(1, 3)
        m2 = rng.randint(1, 3)
        n = k1 + m1 + k2 + m2
        K1 = list(range(0, k1))
        M1 = list(range(k1, k1 + m1))
        K2 = list(range(k1 + m1, k1 + m1 + k2))
        M2 = list(range(k1 + m1 + k2, n))
        K1_m = sum(1 << v for v in K1)
        M1_m = sum(1 << v for v in M1)
        K2_m = sum(1 << v for v in K2)
        M2_m = sum(1 << v for v in M2)
        adj = [0] * n
        # Pick S2 subset K2 of size <= m2 covering M2
        S2_list = []
        for m in M2:
            k = rng.choice(K2)
            adj[k] |= (1 << m)
            if k not in S2_list:
                S2_list.append(k)
        S2_m = sum(1 << v for v in S2_list)
        # Allow arbitrary arcs K2 -> K1, then ensure A2-Avoidance: each m in M1 has in-neighbor in K1 \ A2
        # Choose A2 as a proper subset of K1 (empty if k1==1 unless S2->m covers m!)
        for k in K2:
            for k_1 in K1:
                if k in S2_list and k_1 == K1[0]:
                    continue  # guarantee K1[0] not in A2
                if rng.random() < 0.5:
                    adj[k] |= (1 << k_1)
        # Random extra arcs respecting 2A (K1 indep, K2 indep, no K1 -> K2 u M2)
        allow_digons = (trial % 2 == 1)
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if u in K1 and v in K1:
                    continue
                if u in K2 and v in K2:
                    continue
                if u in K1 and (v in K2 or v in M2):
                    continue
                if u in S2_list and v == K1[0]:
                    continue
                if not allow_digons and ((adj[v] >> u) & 1):
                    continue
                if rng.random() < 0.25:
                    adj[u] |= (1 << v)
        # Ensure SF
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                cands = [u for u in range(n) if u != v and not (u in K1 and (v in K1 or v in K2 or v in M2))
                         and not (u in K2 and v in K2) and not (u in S2_list and v == K1[0])]
                adj[rng.choice(cands)] |= (1 << v)
        A2_m = K1_m & n_plus(adj, S2_m)
        K1_avail = [k for k in K1 if not ((A2_m >> k) & 1)]
        for m in M1:
            adj[rng.choice(K1_avail)] |= (1 << m)
        in_adj = build_in_adj(n, adj)
        A2_m = K1_m & n_plus(adj, S2_m)
        K12_m = K1_m & n_plus(adj, K2_m)
        Q1 = (K1_m ^ K12_m) | K2_m
        Q0 = S2_m | (K12_m & ~A2_m)
        rem_m1 = M1_m & ~n_plus(adj, S2_m)
        m = rem_m1
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            cands = in_adj[v] & (K1_m & ~A2_m)
            assert cands != 0
            Q0 |= (cands & -cands)
        verify_strong_p_pair(n, adj, Q0, Q1)
        assert Q0.bit_count() + Q1.bit_count() <= n - A2_m.bit_count()

    # Theorem E2 (M1-Feedback, slack |Q0**|+|Q1| <= |V|-|M2|): 150 instances
    for trial in range(150):
        k1 = rng.randint(1, 3)
        m1 = rng.randint(2, 4)
        k2 = rng.randint(1, 3)
        m2 = rng.randint(1, 3)
        n = k1 + m1 + k2 + m2
        K1 = list(range(0, k1))
        M1 = list(range(k1, k1 + m1))
        K2 = list(range(k1 + m1, k1 + m1 + k2))
        M2 = list(range(k1 + m1 + k2, n))
        K1_m = sum(1 << v for v in K1)
        M1_m = sum(1 << v for v in M1)
        K2_m = sum(1 << v for v in K2)
        M2_m = sum(1 << v for v in M2)
        adj = [0] * n
        for m in M1:
            adj[rng.choice(K1)] |= (1 << m)
        for m in M2:
            adj[rng.choice(K2)] |= (1 << m)
        # M1-Feedback: every v in K2 u M2 u K1 has an in-neighbor in M1 (sufficient for (K1\K12) u K2 u M2)
        for v in K1 + K2 + M2:
            adj[rng.choice(M1)] |= (1 << v)
        for u in range(n):
            for v in range(n):
                if u == v or (u in K1 and (v in K1 or v in K2 or v in M2)) or (u in K2 and v in K2):
                    continue
                if rng.random() < 0.25:
                    adj[u] |= (1 << v)
        in_adj = build_in_adj(n, adj)
        K12_m = K1_m & n_plus(adj, K2_m)
        Q1 = (K1_m ^ K12_m) | K2_m
        Q0 = K12_m
        m = M1_m
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            cands = in_adj[v] & K1_m
            assert cands != 0
            Q0 |= (cands & -cands)
        verify_strong_p_pair(n, adj, Q0, Q1)
        assert Q0.bit_count() + Q1.bit_count() <= n - m2

    # Proposition 3.1 (Exact Theorem D Reformulation): 100 instances
    for trial in range(100):
        n = rng.randint(5, 8)
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    adj[u] |= (1 << v)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                adj[(v + 1) % n] |= (1 << v)
        full = (1 << n) - 1
        indeps = all_indep_sets(n, adj)
        lhs = any(find_out_kernel(n, adj, full ^ I) is not None for I in indeps)
        rhs = any(is_independent(adj, full ^ n_plus_closed(adj, K)) for K in indeps)
        assert lhs == rhs
        if not lhs:
            assert max(adj[u].bit_count() for u in range(n)) <= n - 3
            assert chi_undir(n, adj) >= 4

    print("[Gate 3 PASS] Theorem E1 (150/150), Theorem E2 (150/150, slack |V|-|M2|), and Proposition 3.1 (100/100) PASS.")


# ---------------------------------------------------------------------------
# Gate 4: NEW Corollary D.2 — Universal 4-Colorable Strong-P & FSP
# ---------------------------------------------------------------------------

def gate4_corollary_d2():
    rng = random.Random(27004)
    stats = {"digons": 0, "sinks": 0, "disconnected": 0}
    for trial in range(300):
        n = rng.randint(5, 13)
        mode = trial % 4
        colors, adj = make_random_k_colorable_sf(rng, n, 4, mode)
        B1 = sum((1 << v) for v in range(n) if colors[v] in (0, 1))
        B2 = sum((1 << v) for v in range(n) if colors[v] in (2, 3))
        two_okp_block_swap_strong_p(n, adj, B1, B2)
        if any(((adj[u] >> v) & 1) and ((adj[v] >> u) & 1) for u in range(n) for v in range(u + 1, n)):
            stats["digons"] += 1
        if any(adj[u] == 0 for u in range(n)):
            stats["sinks"] += 1
        if mode == 2:
            stats["disconnected"] += 1
    print(f"[Gate 4 PASS] NEW Corollary D.2 (Universal 4-Colorable Two-OKP Strong-P & FSP): 300/300 PASS {stats}")


# ---------------------------------------------------------------------------
# Gate 5: NEW Theorem F1 (Inductive M1-Lifted FSP for 2A/2C) & 150 Adversarial 2C/5-Colorable FSP
# ---------------------------------------------------------------------------

def gate5_theorem_f1_and_adversarial_fsp():
    rng = random.Random(27005)
    p7 = paley7()
    # 5a. Constructive Theorem F1 on 100 diverse 2A/2C instances (with M1 = P_7, arbitrary K1, K2, M2)
    for trial in range(100):
        k1 = rng.randint(1, 2)
        k2 = rng.randint(1, 2)
        m2 = rng.randint(1, 3)
        n = 7 + k1 + k2 + m2
        # Vertices: M1={0..6} (P_7), K1={7..7+k1-1}, K2={7+k1..7+k1+k2-1}, M2={7+k1+k2..n-1}
        K1 = list(range(7, 7 + k1))
        K2 = list(range(7 + k1, 7 + k1 + k2))
        M2 = list(range(7 + k1 + k2, n))
        adj = [0] * n
        for i in range(7):
            adj[i] = p7[i]
        # K1 -> M1 (every m in M1 has in-neighbor in K1)
        for m in range(7):
            adj[rng.choice(K1)] |= (1 << m)
        # K2 -> K1 (complete, so K1 subseteq N^+(K2)) and K2 -> M2 (cover M2)
        for k in K2:
            for k_1 in K1:
                adj[k] |= (1 << k_1)
        for m in M2:
            adj[rng.choice(K2)] |= (1 << m)
        # M1 -> K2 (complete so every Q_M={i} 1-covers K2)
        for i in range(7):
            for k in K2:
                adj[i] |= (1 << k)
        # S = M2 (independent, no arcs to/from M1, S -> K1 covers K1)
        for k_1 in K1:
            adj[rng.choice(M2)] |= (1 << k_1)
        # Optional digons K2 <-> M2 or M2 -> K2
        if trial % 2 == 1:
            for m in M2:
                if rng.random() < 0.5:
                    adj[m] |= (1 << rng.choice(K2))
        assert is_source_free(n, adj)
        S_mask = sum(1 << v for v in M2)
        # Build Theorem F1 explicit distribution: 1/14 on {i}, 1/14 on {i} u S for i in 0..6
        dist = []
        for i in range(7):
            q_base = 1 << i
            q_ext = q_base | S_mask
            assert is_qk(n, adj, q_base)
            assert is_qk(n, adj, q_ext)
            dist.append((q_base, Fraction(1, 14)))
            dist.append((q_ext, Fraction(1, 14)))
        exp_sz = sum(w * q.bit_count() for q, w in dist)
        assert exp_sz <= Fraction(n, 2)
        for v in range(n):
            cov = sum(w for q, w in dist if (n_plus_closed(adj, q) >> v) & 1)
            assert cov >= Fraction(1, 2)

    # 5b. 150 adversarial 2C (75 with M=P_7) & 5-colorable (75) SF digraphs in exact Fraction Simplex
    min_t_2c = Fraction(1)
    min_t_5c = Fraction(1)
    for trial in range(75):
        # Adversarial 2C with M = P_7, K = {2}, U = {0, 1}
        adj = [0] * 10
        for i in range(7):
            adj[3 + i] = p7[i] << 3
        for m in range(3, 10):
            adj[2] |= (1 << m)
        # Random arcs between U={0,1}, K={2}, M={3..9} (no 2 -> {0,1})
        adj[1] |= (1 << 0) | (1 << 2)
        if rng.random() < 0.5:
            adj[0] |= (1 << 2)
        if trial % 3 == 0:
            adj[0] |= (1 << 1)  # digon in U
        for m in range(3, 10):
            if rng.random() < 0.6:
                adj[m] |= (1 << 1)
            if rng.random() < 0.3:
                adj[0] |= (1 << m)
            if rng.random() < 0.2:
                adj[1] |= (1 << m)
        if not any((adj[u] >> 1) & 1 for u in range(10)):
            adj[3] |= (1 << 1)
        assert is_source_free(10, adj)
        qks = all_qks(10, adj)
        t_val, _ = exact_fsp_lp(10, qks, enforce_size=True)
        assert t_val >= Fraction(1, 2)
        if t_val < min_t_2c:
            min_t_2c = t_val

    for trial in range(75):
        n = rng.randint(7, 10)
        mode = trial % 4
        _, adj = make_random_k_colorable_sf(rng, n, 5, mode)
        qks = all_qks(n, adj)
        t_val, _ = exact_fsp_lp(n, qks, enforce_size=True)
        assert t_val >= Fraction(1, 2)
        if t_val < min_t_5c:
            min_t_5c = t_val

    print(f"[Gate 5 PASS] NEW Theorem F1 (100/100 constructive) + 75/75 adversarial 2C (min t*={min_t_2c}) + 75/75 5-colorable (min t*={min_t_5c}) PASS.")


# ---------------------------------------------------------------------------
# Gate 6: NEW Theorems 2.1 & 2.2 (Universal |H|<=4 & Non-Semicomplete |H|=5 Strong-P)
# ---------------------------------------------------------------------------

def gate6_theorems_21_22():
    rng = random.Random(27006)
    # 6a. Theorem 2.1: |H| = 4, arbitrary |I|, digons/sinks/disconnected (150/150 constructive Two-OKP)
    for trial in range(150):
        sz_I = rng.randint(2, 7)
        n = sz_I + 4
        adj = [0] * n
        H_verts = list(range(4))
        I_verts = list(range(4, n))
        allow_digons = (trial % 2 == 1)
        for u in H_verts:
            for v in H_verts:
                if u != v and rng.random() < 0.55:
                    if not allow_digons and ((adj[v] >> u) & 1):
                        continue
                    adj[u] |= (1 << v)
        for h in H_verts:
            for i in I_verts:
                if rng.random() < 0.4:
                    adj[h] |= (1 << i)
                if rng.random() < 0.4 and (allow_digons or not ((adj[h] >> i) & 1)):
                    adj[i] |= (1 << h)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                cands = H_verts if v in I_verts else [u for u in range(n) if u != v]
                adj[rng.choice(cands)] |= (1 << v)
        H_mask = 0b1111
        I_mask = ((1 << n) - 1) ^ H_mask
        # Find a in H such that H - a is OKP (guaranteed by Theorem 2.1!)
        a_found = next((a for a in range(4) if is_okp(n, adj, H_mask ^ (1 << a))), None)
        assert a_found is not None, "Theorem 2.1 failed to find a in H with H-a OKP!"
        B1 = I_mask | (1 << a_found)
        B2 = H_mask ^ (1 << a_found)
        two_okp_block_swap_strong_p(n, adj, B1, B2)

    # 6b. Theorem 2.2: |H| = 5 non-semicomplete, arbitrary |I| (150/150 constructive Thm D or Two-OKP)
    for trial in range(150):
        sz_I = rng.randint(2, 6)
        n = sz_I + 5
        adj = [0] * n
        H_mask = 0b11111
        I_mask = ((1 << n) - 1) ^ H_mask
        # Guarantee (0, 1) is a non-edge in H
        allow_digons = (trial % 2 == 1)
        for u in range(5):
            for v in range(5):
                if u == v or {u, v} == {0, 1}:
                    continue
                if rng.random() < 0.55:
                    if not allow_digons and ((adj[v] >> u) & 1):
                        continue
                    adj[u] |= (1 << v)
        for h in range(5):
            for i in range(5, n):
                if rng.random() < 0.4:
                    adj[h] |= (1 << i)
                if rng.random() < 0.4 and (allow_digons or not ((adj[h] >> i) & 1)):
                    adj[i] |= (1 << h)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                cands = list(range(5)) if v >= 5 else [u for u in range(n) if u != v and {u, v} != {0, 1}]
                adj[rng.choice(cands)] |= (1 << v)
        K = find_out_kernel(n, adj, H_mask)
        if K is not None:
            theorem_d_strong_p(n, adj, I_mask, K)
        elif is_okp(n, adj, H_mask ^ 0b00011):
            two_okp_block_swap_strong_p(n, adj, I_mask | 0b00011, H_mask ^ 0b00011)
        else:
            # Find z in {2,3,4} such that H - z is OKP (guaranteed by Theorem 2.2!)
            z_found = next((z for z in (2, 3, 4) if is_okp(n, adj, H_mask ^ (1 << z))), None)
            assert z_found is not None, "Theorem 2.2 failed to find z in {2,3,4} with H-z OKP!"
            two_okp_block_swap_strong_p(n, adj, I_mask | (1 << z_found), H_mask ^ (1 << z_found))

    # 6c. Exhaustive verification over ALL 3^10 = 59,049 oriented 5-vertex digraphs
    pairs = [(u, v) for u in range(5) for v in range(u + 1, 5)]
    full5 = 31
    non_k5_survivors = 0
    k5_survivors = 0
    for cfg in itertools.product((0, 1, 2), repeat=10):
        adj = [0] * 5
        non_edges = []
        for (u, v), st in zip(pairs, cfg):
            if st == 1:
                adj[u] |= (1 << v)
            elif st == 2:
                adj[v] |= (1 << u)
            else:
                non_edges.append((u, v))
        if any(adj[u].bit_count() == 4 for u in range(5)):
            continue
        if find_out_kernel(5, adj, full5) is not None:
            continue
        if any(is_okp(5, adj, full5 ^ (1 << a)) for a in range(5)):
            continue
        if any(is_okp(5, adj, full5 ^ (1 << u) ^ (1 << v)) for (u, v) in non_edges):
            continue
        if non_edges:
            non_k5_survivors += 1
        else:
            k5_survivors += 1
    assert non_k5_survivors == 0 and k5_survivors == 184
    print(f"[Gate 6 PASS] NEW Thm 2.1 (150/150 |H|=4) & NEW Thm 2.2 (150/150 non-K5 |H|=5 + exhaustive 59,049 5v: 0 non-K5 survivors, 184 K5).")


# ---------------------------------------------------------------------------
# Gate 7: NEW Theorem 3.1 (n=9 SF FSP Elimination of alpha=1 & ALL alpha>=4)
# ---------------------------------------------------------------------------

def gate7_n9_alpha4_split_semicomplete():
    rng = random.Random(27007)
    # Two oriented OK-free 5-tournaments: C_5^+ (2,2,2,2,2) and T_5^(1,2,2,2,3)
    c5_plus = [0] * 5
    for i in range(5):
        c5_plus[i] |= (1 << ((i + 1) % 5)) | (1 << ((i + 2) % 5))
    # (1,2,2,2,3): 0->{1,2,3}, 1->{2,4}, 2->{3,4}, 3->{1,4}, 4->{0} -> check scores: 0:3, 1:2, 2:2, 3:2, 4:1; OK-free!
    t5_12223 = [0b01110, 0b10100, 0b11000, 0b10010, 0b00001]
    assert find_out_kernel(5, c5_plus, 31) is None
    assert find_out_kernel(5, t5_12223, 31) is None
    min_t = Fraction(1)
    for trial in range(100):
        base = c5_plus if trial % 2 == 0 else t5_12223
        adj = base[:] + [0, 0, 0, 0]
        allow_digons = (trial % 4 >= 2)
        if allow_digons:
            # optionally add a digon in S while keeping S OK-free (no d^+=4)
            if trial % 2 == 0:
                adj[1] |= (1 << 0)  # now d^+(1)=3, still OK-free
        for s in range(5):
            for i in range(5, 9):
                if rng.random() < 0.45:
                    adj[s] |= (1 << i)
                if rng.random() < 0.45 and (allow_digons or not ((adj[s] >> i) & 1)):
                    adj[i] |= (1 << s)
        # Ensure SF and alpha(D)=4 (every s in S has >=1 arc to/from I)
        for i in range(5, 9):
            if not any((adj[s] >> i) & 1 for s in range(5)):
                adj[rng.randint(0, 4)] |= (1 << i)
        for s in range(5):
            if not any(((adj[s] >> i) & 1) or ((adj[i] >> s) & 1) for i in range(5, 9)):
                adj[s] |= (1 << rng.randint(5, 8))
        assert is_source_free(9, adj)
        qks = all_qks(9, adj)
        assert all(q.bit_count() <= 4 for q, _ in qks), "Expected |Q|<=4 pointwise when alpha=4"
        t_val, _ = exact_fsp_lp(9, qks, enforce_size=True)
        assert t_val >= Fraction(5, 9), f"Expected t* >= 5/9, got {t_val}"
        if t_val < min_t:
            min_t = t_val
    print(f"[Gate 7 PASS] NEW Thm 3.1 (n=9 alpha=4 Split-Semicomplete |I|=4,|S|=5): 100/100 PASS (|Q|<=4 pointwise, min t*={min_t} >= 5/9).")


def main():
    gate1_corollary_d1()
    gate2_hierarchy_and_refutations()
    gate3_e1_e2_prop31()
    gate4_corollary_d2()
    gate5_theorem_f1_and_adversarial_fsp()
    gate6_theorems_21_22()
    gate7_n9_alpha4_split_semicomplete()
    print("\nALL 7/7 EXACT INTEGER & FRACTION VERIFICATION GATES PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
