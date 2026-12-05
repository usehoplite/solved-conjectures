#!/usr/bin/env python3
"""
SQK Lane 196 — Exact Integer / Fraction Verification Suite.
Covers:
  Suite 1: Independent Audit of Lane 193 (Lemma 1.1, Thm 1.2, Thm 2.1/Cor 2.2 + C5 catch,
           Thm 2.3 + |B cap P|=4 (12/25) obstruction, C-Swap-W & C-DigonW).
  Suite 2: Target 2.1 — 100% Zero-Induction P_3 Closure + 7-vertex K_2+K_1 abstract
           obstruction W7_K2K1_15_31 (15/31 < 1/2) + real |B|=3 (P_3 & K_2+K_1) JSS.
  Suite 3: Target 2.2 — Breaking the |B cap P|=4 (12/25) Barrier via Family 1 (Q_y)
           and Family 2 (Q_{z_b}) v*-avoiding QKs + real alpha<=2 embeddings.
  Suite 4: Target 3 — Unified Gen-5050 & Pair-5050 Two-Branch Pushforward on C_4,
           C_5(1,2), K_{2,2} digon, C_7(1,2), P_7, and exhaustive n=4 ALL SC (1,606).
"""
import random
from fractions import Fraction
from math import gcd

# ---------------------------------------------------------------------------
# Exact Fraction Two-Phase Simplex (Bland's rule)
# ---------------------------------------------------------------------------
def solve_lp_exact(c, A_ub, b_ub):
    """Maximize c^T x subject to A_ub x <= b_ub, x >= 0 in exact Fraction arithmetic."""
    m = len(A_ub)
    n = len(c)
    rows = []
    art_cols = []
    basis = []
    col_count = n + m
    for i in range(m):
        if b_ub[i] >= 0:
            row = [Fraction(v) for v in A_ub[i]] + [Fraction(1 if j == i else 0) for j in range(m)]
            rhs = Fraction(b_ub[i])
            basis.append(n + i)
            rows.append((row, rhs, None))
        else:
            row = [Fraction(-v) for v in A_ub[i]] + [Fraction(-1 if j == i else 0) for j in range(m)]
            rhs = Fraction(-b_ub[i])
            art_idx = col_count
            col_count += 1
            art_cols.append(art_idx)
            basis.append(art_idx)
            rows.append((row, rhs, art_idx))

    T = []
    for row, rhs, art_idx in rows:
        full_row = row + [Fraction(0)] * len(art_cols)
        if art_idx is not None:
            full_row[art_idx] = Fraction(1)
        full_row.append(rhs)
        T.append(full_row)

    def pivot(p_row, p_col):
        piv = T[p_row][p_col]
        T[p_row] = [v / piv for v in T[p_row]]
        for r in range(len(T)):
            if r != p_row:
                factor = T[r][p_col]
                if factor != 0:
                    T[r] = [T[r][j] - factor * T[p_row][j] for j in range(len(T[0]))]
        basis[p_row] = p_col

    def run_simplex(obj_row):
        num_vars = len(T[0]) - 1
        while True:
            enter = -1
            for j in range(num_vars):
                if obj_row[j] > 0:
                    enter = j
                    break
            if enter == -1:
                return 'optimal'
            leave = -1
            min_ratio = None
            for i in range(len(T)):
                a = T[i][enter]
                if a > 0:
                    ratio = T[i][-1] / a
                    if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[i] < basis[leave]):
                        min_ratio = ratio
                        leave = i
            if leave == -1:
                return 'unbounded'
            piv = T[leave][enter]
            T[leave] = [v / piv for v in T[leave]]
            for r in range(len(T)):
                if r != leave:
                    factor = T[r][enter]
                    if factor != 0:
                        T[r] = [T[r][j] - factor * T[leave][j] for j in range(len(T[0]))]
            factor = obj_row[enter]
            if factor != 0:
                obj_row[:] = [obj_row[j] - factor * T[leave][j] for j in range(len(T[0]))]
            basis[leave] = enter

    if art_cols:
        obj1 = [Fraction(0)] * (col_count + 1)
        for j in art_cols:
            obj1[j] = Fraction(-1)
        for i in range(m):
            if basis[i] in art_cols:
                obj1 = [obj1[j] + T[i][j] for j in range(col_count + 1)]
        run_simplex(obj1)
        if obj1[-1] != 0:
            return ('infeasible', None, None)
        for i in range(m):
            if basis[i] >= n + m:
                for j in range(n + m):
                    if T[i][j] != 0:
                        pivot(i, j)
                        break
        for i in range(m):
            T[i] = T[i][:n + m] + [T[i][-1]]

    num_vars = n + m
    obj2 = [Fraction(v) for v in c] + [Fraction(0)] * (m + 1)
    for i in range(m):
        b = basis[i]
        if b < n:
            cb = Fraction(c[b])
            if cb != 0:
                obj2 = [obj2[j] - cb * T[i][j] for j in range(num_vars + 1)]
    status = run_simplex(obj2)
    if status != 'optimal':
        return (status, None, None)
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][-1]
    return ('optimal', -obj2[-1], x)

# ---------------------------------------------------------------------------
# Digraph Utilities
# ---------------------------------------------------------------------------
def reach2_mask(adj, mask, sub_mask=None):
    if sub_mask is None:
        sub_mask = (1 << len(adj)) - 1
    r1 = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        r1 |= (adj[u] & sub_mask)
        m ^= lsb
    r2 = r1
    m = r1 & ~mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        r2 |= (adj[u] & sub_mask)
        m ^= lsb
    return r2

def is_indep_mask(adj, mask):
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lsb
    return True

def is_source_free(n, adj):
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True

def is_sc(n, adj):
    all_m = (1 << n) - 1
    vis, q = 1, 1
    while q:
        lsb = q & -q; q ^= lsb
        u = lsb.bit_length() - 1
        nxt = adj[u] & ~vis
        vis |= nxt; q |= nxt
    if vis != all_m:
        return False
    rev = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m; m ^= lsb
            rev[lsb.bit_length() - 1] |= (1 << u)
    vis, q = 1, 1
    while q:
        lsb = q & -q; q ^= lsb
        u = lsb.bit_length() - 1
        nxt = rev[u] & ~vis
        vis |= nxt; q |= nxt
    return vis == all_m

def get_kings_and_qks_alpha2(n, adj):
    all_m = (1 << n) - 1
    kings = [u for u in range(n) if reach2_mask(adj, 1 << u, all_m) == all_m]
    qks = [(u,) for u in kings]
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if reach2_mask(adj, (1 << u) | (1 << v), all_m) == all_m:
                qks.append((u, v))
    return kings, qks

def get_all_qks(n, adj):
    all_m = (1 << n) - 1
    qks = []
    for mask in range(1, all_m + 1):
        if is_indep_mask(adj, mask) and reach2_mask(adj, mask, all_m) == all_m:
            qks.append(mask)
    return qks

def check_jss_exact(n, adj, qks):
    """Returns exact Fraction t* = max t s.t. Pr[v in N^+[Q]] >= t and Pr[v in Q] <= 1 - t."""
    k = len(qks)
    c = [0] * k + [1]
    A_ub = [[1] * k + [0]]
    b_ub = [1]
    for v in range(n):
        row1 = [0] * k + [1]
        row2 = [0] * k + [1]
        for idx, Q in enumerate(qks):
            cov = 0
            if isinstance(Q, int):
                m = Q
                while m:
                    lsb = m & -m; m ^= lsb
                    u = lsb.bit_length() - 1
                    cov |= (1 << u) | adj[u]
                    if u == v: row2[idx] = 1
            else:
                for u in Q:
                    cov |= (1 << u) | adj[u]
                    if u == v: row2[idx] = 1
            if (cov >> v) & 1:
                row1[idx] = -1
        A_ub.append(row1); b_ub.append(0)
        A_ub.append(row2); b_ub.append(1)
    st, val, sol = solve_lp_exact(c, A_ub, b_ub)
    assert st == 'optimal'
    return val, sol[:k]

def verify_jss_distribution(n, adj, dist):
    """Independently verifies a distribution [(Q_mask, Fraction prob), ...] satisfies JointStrongSim(D)."""
    all_m = (1 << n) - 1
    assert sum(p for _, p in dist) == 1
    for Q, p in dist:
        assert p >= 0
        assert is_indep_mask(adj, Q), f"Q={Q} not independent"
        assert reach2_mask(adj, Q, all_m) == all_m, f"Q={Q} does not 2-reach V"
    for v in range(n):
        pr_in = sum(p for Q, p in dist if (Q >> v) & 1)
        pr_cov = Fraction(0)
        for Q, p in dist:
            cov = Q
            m = Q
            while m:
                lsb = m & -m; m ^= lsb
                cov |= adj[lsb.bit_length() - 1]
            if (cov >> v) & 1:
                pr_cov += p
        assert pr_in <= Fraction(1, 2), f"v={v} Pr[in]={pr_in} > 1/2"
        assert pr_cov >= Fraction(1, 2), f"v={v} Pr[cov]={pr_cov} < 1/2"

# ---------------------------------------------------------------------------
# SUITE 1: Independent Audit of Lane 193
# ---------------------------------------------------------------------------
def run_suite_1():
    print("=== SUITE 1: Independent Audit of Lane 193 ===")
    # 1.1 Lemma 1.1 (Zero-Induction GID Weight-Transfer) on adversarial edge cases:
    # Build a 6-vertex digraph with chained GID vertices (including a sink and digons!)
    # Vertices 0,1,2 form a C_3 (0->1->2->0), vertex 3 is a sink? No, source-free:
    # 0->1->2->0, 3 <-> 0, 4 -> {0,1,2,3}, 5 -> {0,1,2,3,4}? Wait: make 4 and 5 GID vertices!
    # For u to be GID: V \ N[u] = empty AND u not king (U(u) != empty).
    # Take 0->1->2->0 (all kings), 3 with 0,1,2->3 (3 is a SINK! U(3)={0,1,2}, V\N[3]=empty),
    # 4 with 0,1,2,3->4 (4 is ALSO a GID sink! |N^-(4)|=4 > |N^-(3)|=3, U(4)={0,1,2,3}).
    # Add a digon 0<->1 to test digon invariance!
    adj_gid = [
        (1<<1)|(1<<3)|(1<<4),          # 0 -> 1, 3, 4
        (1<<0)|(1<<2)|(1<<3)|(1<<4),   # 1 -> 0 (digon!), 2, 3, 4
        (1<<0)|(1<<3)|(1<<4),          # 2 -> 0, 3, 4
        (1<<4),                        # 3 -> 4 (3 fails to reach 0,1,2; V\N[3]=empty)
        0,                             # 4 is a SINK! (V\N[4]=empty, U(4)={0,1,2,3})
    ]
    n_gid = 5
    all_gid = (1 << n_gid) - 1
    for u in [3, 4]:
        # Verify V \ N[u] = empty
        nu = (1 << u) | adj_gid[u]
        for x in range(n_gid):
            if (adj_gid[x] >> u) & 1: nu |= (1 << x)
        assert nu == all_gid
        # Verify u not a king, and for every z in U(u), N^-[z] <= N^-(u) and |N^-(z)| < |N^-(u)|
        r2u = reach2_mask(adj_gid, 1 << u, all_gid)
        Uu = [z for z in range(n_gid) if not ((r2u >> z) & 1)]
        assert len(Uu) > 0
        in_u = {x for x in range(n_gid) if (adj_gid[x] >> u) & 1}
        for z in Uu:
            in_z = {x for x in range(n_gid) if (adj_gid[x] >> z) & 1}
            assert (in_z | {z}).issubset(in_u), f"N^-[{z}] not <= N^-[{u}]"
            assert len(in_z) < len(in_u)
    print("  [PASS] 1.1 Lemma 1.1 (Zero-Induction GID Weight-Transfer): chained GID + digon + sink verified.")

    # 1.2 Audit of Thm 2.1 (Sum-of-Squares Averaging):
    # Catch: Naive singleton Sum-of-Squares fails on C_5 (0->2->1->3->4->0, forbidden (0,1))
    # when P_K = {2,3,4} has non-adjacent pairs!
    adj_c5 = [1<<2, 1<<3, 1<<1, 1<<4, 1<<0]
    w_c5 = [Fraction(2, 9), Fraction(1, 6), Fraction(2, 9), Fraction(5, 18), Fraction(1, 9)]
    assert sum(w_c5) == 1
    for v in range(5):
        cov = (1 << v) | adj_c5[v]
        s = sum(w_c5[j] for j in range(5) if (cov >> j) & 1)
        assert s <= Fraction(4, 9) < Fraction(1, 2)
    # Yet the repaired 1-Forbidden-Pair Sum-of-Squares Averaging (adding +1/2 w(x) w(V\N[x]))
    # immediately catches C_5 because {2,3}, {2,4}, {0,3}, {1,4} are valid QKs:
    # Check sum_v w_v (w(N^+[v]) + 1/2 w(allowed non-adj)) >= 1/2 + 1/2 (w0-w1)^2 + 1/2 sum_{x>=2} w_x^2:
    lhs = Fraction(0)
    for v in range(5):
        cov = (1 << v) | adj_c5[v]
        val = sum(w_c5[j] for j in range(5) if (cov >> j) & 1)
        for j in range(5):
            if j == v or ((adj_c5[v] >> j) & 1) or ((adj_c5[j] >> v) & 1):
                continue
            if {v, j} == {0, 1}:
                continue
            val += Fraction(1, 2) * w_c5[j]
        lhs += w_c5[v] * val
    rhs = Fraction(1, 2) + Fraction(1, 2) * (w_c5[0] - w_c5[1])**2 + Fraction(1, 2) * sum(w_c5[x]**2 for x in [2, 3, 4])
    assert lhs == rhs and lhs > Fraction(1, 2)
    print(f"  [PASS] 1.2 Thm 2.1 Audit: C_5 singleton-SoS catch (max singleton=4/9<1/2) & repaired SoS identity (LHS=RHS={lhs}>1/2) verified.")

    # 1.3 Audit of Thm 2.3 (Semicomplete |B|<=3 One-Way C_3) & exact |B cap P|=4 (12/25) obstruction
    rng = random.Random(193)
    for trial in range(100):
        b_cnt = 3
        nP = rng.choice([4, 5, 6, 7])
        adj = [0] * nP
        adj[0] |= (1<<1); adj[1] |= (1<<2); adj[2] |= (1<<0)
        for i in range(b_cnt, nP):
            for j in range(i + 1, nP):
                if rng.random() < 0.5: adj[i] |= (1<<j)
                else: adj[j] |= (1<<i)
        for b in range(b_cnt):
            for x in range(b_cnt, nP):
                if rng.random() < 0.5: adj[b] |= (1<<x)
                else: adj[x] |= (1<<b)
            if not any((adj[x] >> b) & 1 for x in range(b_cnt, nP)):
                x = rng.randrange(b_cnt, nP)
                adj[b] &= ~(1<<x); adj[x] |= (1<<b)
        c = [0]*nP + [1]
        A_ub = [[1]*nP + [0], [1]*b_cnt + [0]*(nP - b_cnt) + [1]]
        b_ub = [1, 1]
        for v in range(nP):
            row = [0]*nP + [1]
            for i in range(nP):
                if i == v or ((adj[i] >> v) & 1): row[i] = -1
            A_ub.append(row); b_ub.append(0)
        st, val, _ = solve_lp_exact(c, A_ub, b_ub)
        assert st == 'optimal' and val >= Fraction(1, 2)

    # Exact |B cap P|=4, nP=9 (12/25 < 1/2) obstruction
    adj_bp4 = [440, 113, 483, 470, 484, 200, 257, 322, 34]
    w_bp4 = [5, 4, 2, 4, 2, 1, 0, 0, 0]
    m_bp4 = 7
    thresh_bp4 = Fraction(sum(w_bp4) - m_bp4, 2) # 11/2
    for b in range(4):
        assert any((adj_bp4[x] >> b) & 1 for x in range(4, 9))
    for i in range(9):
        cov = (1 << i) | adj_bp4[i]
        phi = sum(w_bp4[v] for v in range(9) if (cov >> v) & 1) - (m_bp4 if i < 4 else 0)
        assert phi <= 5 < thresh_bp4
    # Confirm exact LP value is 12/25
    c = [0]*9 + [1]
    A_ub = [[1]*9 + [0], [1]*4 + [0]*5 + [1]]
    b_ub = [1, 1]
    for v in range(9):
        row = [0]*9 + [1]
        for i in range(9):
            if i == v or ((adj_bp4[i] >> v) & 1): row[i] = -1
        A_ub.append(row); b_ub.append(0)
    _, val_bp4, _ = solve_lp_exact(c, A_ub, b_ub)
    assert val_bp4 == Fraction(12, 25)
    print(f"  [PASS] 1.3 Thm 2.3 Audit: 100/100 |B_P|=3 C_3 LP >= 1/2; exact |B_P|=4 obstruction t*={val_bp4} (Phi<=5 < 11/2) verified.")

    # 1.4 Audit of C-Swap-W & C-DigonW (exact constructive 50/50 pushforward verification)
    # C_4: 0->1->2->3->0, u=0, S0={2}, W={1}, S1={3} -> A1={0,2}, A2={1,3}
    adj_c4 = [1<<1, 1<<2, 1<<3, 1<<0]
    verify_jss_distribution(4, adj_c4, [((1<<0)|(1<<2), Fraction(1, 2)), ((1<<1)|(1<<3), Fraction(1, 2))])
    # Digon + non-SC residual + sink test for C-DigonW:
    # 5-vertex digraph: 0<->1 (digon), 0->2, 1->2, 2->3->4->3 (non-SC residual H={3,4}, plus 2 is a sink? No, 2->3; add sink 5 with 0->5, 1->5!)
    adj_dig = [
        (1<<1)|(1<<2)|(1<<5),  # 0 -> 1, 2, 5
        (1<<0)|(1<<2)|(1<<5),  # 1 -> 0, 2, 5
        (1<<3),                # 2 -> 3
        (1<<4)|(1<<0),         # 3 -> 4, 0
        (1<<3)|(1<<1),         # 4 -> 3, 1
        0,                     # 5 is a SINK! (covered by 0 and 1)
    ]
    # Branch 1: A1={0}, H1={4} (wait: 4->3 not in H1; instead make 3<->4 so H1=H2={3,4}!)
    adj_dig2 = [
        (1<<1)|(1<<2)|(1<<5),  # 0 -> 1, 2, 5
        (1<<0)|(1<<2)|(1<<5),  # 1 -> 0, 2, 5
        (1<<3)|(1<<4),         # 2 -> 3, 4
        (1<<4),                # 3 -> 4 (no arc to 0 or 1!)
        (1<<3),                # 4 -> 3 (no arc to 0 or 1!)
        0,                     # 5 is a SINK!
    ]
    # Branch 1: {0} U mu({3,4}) = 1/2({0,3}) + 1/2({0,4}); Branch 2: {1} U mu({3,4}) = 1/2({1,3}) + 1/2({1,4})
    verify_jss_distribution(6, adj_dig2, [
        ((1<<0)|(1<<3), Fraction(1, 4)),
        ((1<<0)|(1<<4), Fraction(1, 4)),
        ((1<<1)|(1<<3), Fraction(1, 4)),
        ((1<<1)|(1<<4), Fraction(1, 4)),
    ])
    print("  [PASS] 1.4 C-Swap-W & C-DigonW Audit: exact 50/50 pushforward verified on C_4 & digon+sink+non-SC residual.")

# ---------------------------------------------------------------------------
# SUITE 2: Target 2.1 — |V\K(D)|<=3 Closure (P_3 Proved, K_2+K_1 Obstruction)
# ---------------------------------------------------------------------------
def run_suite_2():
    print("\n=== SUITE 2: Target 2.1 — |V\\K(D)| <= 3 (P_3 Closure & K_2+K_1 15/31 Obstruction) ===")
    # 2.1 Exact 7-vertex K_2+K_1 abstract obstruction W7_K2K1_15_31 (15/31 < 1/2)
    # Obtained by deleting zero-weight vertex 4 from the 8-vertex SA witness:
    # Relabeled vertices: 0=c, 1=y1, 2=y2 (1->2), X={3,4,5,6} (formerly {3,5,6,7})
    adj_w7 = [
        (1<<4)|(1<<6),                 # 0 (w=9): N^+ = {4,6} -> 9+4+2 = 15
        (1<<2)|(1<<3),                 # 1 (w=5): N^+ = {2,3} -> 5+7+3 = 15
        (1<<3)|(1<<4)|(1<<5),          # 2 (w=7): N^+ = {3,4,5} -> 7+3+4+1 = 15
        (1<<0)|(1<<5)|(1<<6),          # 3 (w=3): N^+ = {0,5,6} -> 3+9+1+2 = 15
        (1<<1)|(1<<3)|(1<<5)|(1<<6),   # 4 (w=4): N^+ = {1,3,5,6} -> 4+5+3+1+2 = 15
        (1<<0)|(1<<1),                 # 5 (w=1): N^+ = {0,1} -> 1+9+5 = 15
        (1<<1)|(1<<2)|(1<<5),          # 6 (w=2): N^+ = {1,2,5} -> 2+5+7+1 = 15
    ]
    w7 = [9, 5, 7, 3, 4, 1, 2]
    assert sum(w7) == 31
    # Verify tournament minus {(0,1), (0,2)}, 1->2 one-way, alpha=2
    for i in range(7):
        for j in range(i + 1, 7):
            e_ij = (adj_w7[i] >> j) & 1
            e_ji = (adj_w7[j] >> i) & 1
            if (i, j) in [(0, 1), (0, 2)]:
                assert e_ij == 0 and e_ji == 0
            else:
                assert e_ij + e_ji == 1
    assert (adj_w7[1] >> 2) & 1 == 1
    for i in range(7):
        cov = (1 << i) | adj_w7[i]
        assert sum(w7[v] for v in range(7) if (cov >> v) & 1) == 15
    # Verify exact minimax LP value = 15/31
    c = [0]*7 + [1]
    A_ub = [[1]*7 + [0]]
    b_ub = [1]
    for v in range(7):
        row = [0]*7 + [1]
        for i in range(7):
            if i == v or ((adj_w7[i] >> v) & 1): row[i] = -1
        A_ub.append(row); b_ub.append(0)
    st, val_w7, _ = solve_lp_exact(c, A_ub, b_ub)
    assert st == 'optimal' and val_w7 == Fraction(15, 31)
    print(f"  [PASS] 2.1 Exact 7-vertex K_2+K_1 abstract obstruction W7_K2K1_15_31 verified: t* = {val_w7} < 1/2.")

    # 2.2 Screen 150 real source-free alpha<=2 |B|=3 digraphs (75 P_3 + 75 K_2+K_1) in exact Fraction
    rng = random.Random(2026)
    counts = {'P3': 0, 'K2+K1': 0}
    target = 75
    attempts = 0
    while min(counts.values()) < target and attempts < 60000:
        attempts += 1
        n = rng.choice([7, 8, 9])
        und = [[False]*n for _ in range(n)]
        p_e = rng.uniform(0.68, 0.90)
        for i in range(n):
            for j in range(i+1, n):
                if rng.random() < p_e: und[i][j] = und[j][i] = True
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]: continue
                for k in range(j+1, n):
                    if not und[i][k] and not und[j][k]:
                        a, b = rng.choice([(i,j),(i,k),(j,k)])
                        und[a][b] = und[b][a] = True
        adj = [0]*n
        p_dig = rng.uniform(0.0, 0.15)
        for i in range(n):
            for j in range(i+1, n):
                if not und[i][j]: continue
                if rng.random() < p_dig:
                    adj[i] |= (1<<j); adj[j] |= (1<<i)
                else:
                    p_ij = 0.25 if (i < 3 and j >= 3) else 0.5
                    if rng.random() < p_ij: adj[i] |= (1<<j)
                    else: adj[j] |= (1<<i)
        if not is_source_free(n, adj): continue
        kings, qks = get_kings_and_qks_alpha2(n, adj)
        B = [v for v in range(n) if v not in kings]
        if len(B) != 3: continue
        edges_B = sum(1 for a in range(3) for b in range(a+1, 3)
                      if ((adj[B[a]] >> B[b]) & 1) or ((adj[B[b]] >> B[a]) & 1))
        if edges_B == 2: shape = 'P3'
        elif edges_B == 1: shape = 'K2+K1'
        else: continue
        if counts[shape] >= target: continue
        t_val, _ = check_jss_exact(n, adj, qks)
        assert t_val >= Fraction(1, 2), f"JSS fail on {shape}"
        counts[shape] += 1
    print(f"  [PASS] 2.2 Real source-free alpha<=2 |B|=3 exact Fraction JSS: P_3={counts['P3']}/{target}, K_2+K_1={counts['K2+K1']}/{target} (0 fails).")

# ---------------------------------------------------------------------------
# SUITE 3: Target 2.2 — Breaking the |B cap P| = 4 (12/25) Barrier
# ---------------------------------------------------------------------------
def run_suite_3():
    print("\n=== SUITE 3: Target 2.2 — Breaking the |B cap P| = 4 (12/25) Barrier ===")
    adj_bp4 = [440, 113, 483, 470, 484, 200, 257, 322, 34]
    def solve_aug(extra_masks):
        covs = [(1 << i) | adj_bp4[i] for i in range(9)] + extra_masks
        hits = [i < 4 for i in range(9)] + [False]*len(extra_masks)
        k = len(covs)
        c = [0]*k + [1]
        A_ub = [[1]*k + [0], [1 if h else 0 for h in hits] + [1]]
        b_ub = [1, 1]
        for v in range(9):
            row = [0]*k + [1]
            for idx, cov in enumerate(covs):
                if (cov >> v) & 1: row[idx] = -1
            A_ub.append(row); b_ub.append(0)
        _, val, _ = solve_lp_exact(c, A_ub, b_ub)
        return val

    t_base = solve_aug([])
    t_fam1 = solve_aug([0b1111]) # Family 1: y in N^-(v*) covering B_P
    t_fam2 = [solve_aug([(1 << b) | adj_bp4[b]]) for b in range(4)] # Family 2: z_b in U(b)\{v*}
    assert t_base == Fraction(12, 25)
    assert t_fam1 == Fraction(7, 12)
    assert t_fam2 == [Fraction(5, 9), Fraction(1, 2), Fraction(5, 9), Fraction(13, 23)]
    print(f"  [PASS] 3.1 Baseline={t_base} -> Family 1 (Q_y)={t_fam1}, Family 2 (Q_{{z_b}})={t_fam2} (all >= 1/2).")

    # Real 11-vertex alpha<=2 embedding (P=0..8, v*=9, z=10 with v*<->z, z->P, K_P->z)
    adjD11 = adj_bp4[:] + [0, 0]
    adjD11[9] |= (1 << 10); adjD11[10] |= (1 << 9)
    for v in range(9): adjD11[10] |= (1 << v)
    for x in range(4, 9): adjD11[x] |= (1 << 10)
    assert is_source_free(11, adjD11)
    kings11, qks11 = get_kings_and_qks_alpha2(11, adjD11)
    assert [v for v in range(11) if v not in kings11] == [0, 1, 2, 3]
    t11, _ = check_jss_exact(11, adjD11, qks11)
    assert t11 == Fraction(5, 8)
    print(f"  [PASS] 3.2 Real 11-vertex alpha<=2 embedding D11 (B={{0,1,2,3}}): exact full JSS t* = {t11} >= 1/2.")

# ---------------------------------------------------------------------------
# SUITE 4: Target 3 — Unified Gen-5050 & Pair-5050 Pushforward
# ---------------------------------------------------------------------------
def sf_core(adj, mask):
    while True:
        has_in = 0
        m = mask
        while m:
            lsb = m & -m; m ^= lsb
            has_in |= (adj[lsb.bit_length() - 1] & mask)
        if has_in == mask:
            return mask
        mask = has_in

def check_5050_pair(n, adj, rev, A1, A2):
    if A1 == 0 or A2 == 0 or (A1 & A2): return False
    if not is_indep_mask(adj, A1) or not is_indep_mask(adj, A2): return False
    all_m = (1 << n) - 1
    Np1 = A1
    N1 = A1
    m = A1
    while m:
        lsb = m & -m; m ^= lsb; u = lsb.bit_length() - 1
        Np1 |= adj[u]; N1 |= adj[u] | rev[u]
    Np2 = A2
    N2 = A2
    m = A2
    while m:
        lsb = m & -m; m ^= lsb; u = lsb.bit_length() - 1
        Np2 |= adj[u]; N2 |= adj[u] | rev[u]
    r2_1 = reach2_mask(adj, A1, all_m)
    r2_2 = reach2_mask(adj, A2, all_m)
    M_req = all_m & ~(Np1 | Np2)
    req1 = M_req | (all_m & ~r2_1)
    req2 = M_req | (all_m & ~r2_2)
    H1_max = all_m & ~(N1 | A2)
    H2_max = all_m & ~(N2 | A1)
    if (req1 & ~H1_max) or (req2 & ~H2_max): return False
    c1 = sf_core(adj, H1_max)
    if req1 & ~c1: return False
    c2 = sf_core(adj, H2_max)
    if req2 & ~c2: return False
    return (c1, c2)

def find_pair5050(n, adj):
    rev = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m; m ^= lsb
            rev[lsb.bit_length() - 1] |= (1 << u)
    indeps = []
    for i in range(n):
        indeps.append(1 << i)
        for j in range(i + 1, n):
            m = (1 << i) | (1 << j)
            if is_indep_mask(adj, m): indeps.append(m)
    for i in range(len(indeps)):
        for j in range(i + 1, len(indeps)):
            if (indeps[i] & indeps[j]) == 0:
                res = check_5050_pair(n, adj, rev, indeps[i], indeps[j])
                if res is not False:
                    return (indeps[i], indeps[j], res[0], res[1])
    return None

def run_suite_4():
    print("\n=== SUITE 4: Target 3 — Unified Gen-5050 & Pair-5050 Verification ===")
    # Benchmark digraphs
    benchmarks = {
        'C_4': (4, [1<<1, 1<<2, 1<<3, 1<<0], True),
        'C_5(1,2)': (5, [(1<<((i+1)%5))|(1<<((i+2)%5)) for i in range(5)], True),
        'K_{2,2}_digon': (4, [(1<<2)|(1<<3), (1<<2)|(1<<3), (1<<0)|(1<<1), (1<<0)|(1<<1)], True),
        'C_7(1,2)': (7, [(1<<((i+1)%7))|(1<<((i+2)%7)) for i in range(7)], True),
        'P_7': (7, [(1<<((i+1)%7))|(1<<((i+2)%7))|(1<<((i+4)%7)) for i in range(7)], False),
    }
    for name, (n, adj, expected) in benchmarks.items():
        res = find_pair5050(n, adj)
        assert (res is not None) == expected, f"{name}: got {res}, expected {expected}"
        if res is not None:
            A1, A2, H1, H2 = res
            if H1 == 0 and H2 == 0:
                verify_jss_distribution(n, adj, [(A1, Fraction(1, 2)), (A2, Fraction(1, 2))])
    print("  [PASS] 4.1 Benchmarks: Pair-5050 kills C_4, C_5(1,2), K_{2,2} digon, C_7(1,2); P_7 escapes as expected.")

    # Exhaustive n=4 ALL SC (1,606 digraphs)
    pairs = [(i, j) for i in range(4) for j in range(4) if i != j]
    total_sc = 0
    esc = 0
    for mask in range(1 << 12):
        adj = [0, 0, 0, 0]
        for e in range(12):
            if (mask >> e) & 1:
                adj[pairs[e][0]] |= (1 << pairs[e][1])
        if not is_sc(4, adj):
            continue
        total_sc += 1
        if find_pair5050(4, adj) is None:
            esc += 1
    assert total_sc == 1606 and esc == 0
    print(f"  [PASS] 4.2 Exhaustive n=4 ALL SC: {total_sc}/{total_sc} killed by Pair-5050 (0 escapers, down from 12 in L193).")

if __name__ == '__main__':
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    print("\nALL 4 SUITES PASSED (EXACT INTEGER / FRACTION ARITHMETIC).")
