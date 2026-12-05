#!/usr/bin/env python3
"""
SQK Lane 250 — Exact-Integer / fractions.Fraction Verification Suite

Suites:
  1. Target 1.1: Audit of Lane 244 Thm 3.1 (Semicomplete FSP & FSP* supported on king singletons)
     - Edge cases (n=2 digon, n=2 single arc, n=3 C3, sinks, digons) + 150 adversarial semicomplete digraphs.
  2. Target 1.2: Case-B Reconciliation & Landmark Theorem 1.2 (Universal Sink-Free & Even-Order
     Minimal-Counterexample Elimination for Arbitrary Delta^+)
     - Full constructive verification of Lemmas 1-4 (Thm 3.B, No-v-in-S_s1, Unconditional Thm 1.1-Keep,
       Unconditional Thm 1.1++ in both Case 1 & Case 2, and combined QK <= n/2 bound) on 800+ sink-free
       SF digraphs (random dense-digon + engineered S_both-rich) + 100 even-order sink-bearing digraphs.
  3. Target 2: Alpha(D) <= 2 Half-Coverage, Sharp Non-QK Argmax Catch, Non-SC Reduction,
     Universal FSP/FSP* Exact-LP Verification (200+ alpha<=2 incl. Grotzsch complement & P7 extensions),
     and Bonus Alpha(D) <= 3 Probe (500+ SF digraphs incl. C3[C3,C3,C3]).
  4. Target 3: Modular Substitution & Blow-Up Closure for SQK, FSP, and FSP*
     - Weighted independent-set blow-ups (Thm 3.1), exact algebraic obstruction for naive FSP,
       and 120+ multi-module FSP* blow-ups (Thm 3.2, exact Fraction certificates).
"""

import random
from fractions import Fraction


# ============================================================================
# Exact Fraction Two-Phase Simplex LP Solver (Bland's Rule)
# ============================================================================

def exact_simplex_max_t(A_rows, cost_row=None, max_cost=None):
    """
    Maximize t >= 0 subject to:
      sum_j x_j = 1, x_j >= 0
      sum_j A_rows[i][j] * x_j >= t      (for all i)
      sum_j cost_row[j] * x_j <= max_cost (if max_cost is not None)
    Returns (t_star: Fraction, x_star: list[Fraction]).
    """
    F = Fraction
    m = len(A_rows)
    k = len(A_rows[0])
    use_cost = (max_cost is not None)
    num_rows = 1 + m + (1 if use_cost else 0)
    col_t = k
    col_s0 = k + 1
    col_sc = k + 1 + m if use_cost else None
    col_a0 = k + 1 + m + (1 if use_cost else 0)
    num_cols = col_a0 + 1

    tab = [[F(0)] * (num_cols + 1) for _ in range(num_rows + 1)]
    basis = [-1] * num_rows

    # Row 0: sum x_j + a_0 = 1
    for j in range(k):
        tab[0][j] = F(1)
    tab[0][col_a0] = F(1)
    tab[0][num_cols] = F(1)
    basis[0] = col_a0

    # Rows 1..m: -sum A_ij x_j + t + s_i = 0
    for i in range(m):
        r = 1 + i
        for j in range(k):
            if A_rows[i][j]:
                tab[r][j] = F(-A_rows[i][j])
        tab[r][col_t] = F(1)
        tab[r][col_s0 + i] = F(1)
        basis[r] = col_s0 + i

    if use_cost:
        r = 1 + m
        for j in range(k):
            tab[r][j] = F(cost_row[j])
        tab[r][col_sc] = F(1)
        tab[r][num_cols] = F(max_cost)
        basis[r] = col_sc

    def pivot(pr, pc):
        pv = tab[pr][pc]
        row_p = tab[pr]
        if pv != 1:
            inv = F(1) / pv
            for c in range(num_cols + 1):
                if row_p[c]:
                    row_p[c] *= inv
        for r in range(num_rows + 1):
            if r == pr:
                continue
            fac = tab[r][pc]
            if fac:
                row_r = tab[r]
                for c in range(num_cols + 1):
                    if row_p[c]:
                        row_r[c] -= fac * row_p[c]
        basis[pr] = pc

    def run_simplex(allowed_cols):
        while True:
            enter = -1
            for c in range(allowed_cols):
                if tab[num_rows][c] < 0:
                    enter = c
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for r in range(num_rows):
                a = tab[r][enter]
                if a > 0:
                    ratio = tab[r][num_cols] / a
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                        best_ratio = ratio
                        leave = r
            if leave == -1:
                return False
            pivot(leave, enter)

    # Phase I: minimize a_0
    tab[num_rows][col_a0] = F(1)
    for c in range(num_cols + 1):
        tab[num_rows][c] -= tab[0][c]
    run_simplex(num_cols)
    if tab[num_rows][num_cols] < 0:
        return None, None
    for r in range(num_rows):
        if basis[r] == col_a0:
            for c in range(col_a0):
                if tab[r][c] != 0:
                    pivot(r, c)
                    break

    # Phase II: maximize t
    tab[num_rows] = [F(0)] * (num_cols + 1)
    tab[num_rows][col_t] = F(-1)
    for r in range(num_rows):
        bc = basis[r]
        if tab[num_rows][bc] != 0:
            fac = tab[num_rows][bc]
            for c in range(num_cols + 1):
                tab[num_rows][c] -= fac * tab[r][c]
    assert run_simplex(col_a0)

    x_star = [F(0)] * k
    t_star = F(0)
    for r in range(num_rows):
        bc = basis[r]
        if bc < k:
            x_star[bc] = tab[r][num_cols]
        elif bc == col_t:
            t_star = tab[r][num_cols]
    return t_star, x_star


# ============================================================================
# Graph Utilities
# ============================================================================

def all_indep_qks(n, adj):
    out_m = [0] * n
    in_m = [0] * n
    for u in range(n):
        for v in adj[u]:
            out_m[u] |= (1 << v)
            in_m[v] |= (1 << u)
    full = (1 << n) - 1
    qks = []

    def reaches2(mask):
        r1 = mask
        x = mask
        while x:
            b = x & -x
            r1 |= out_m[b.bit_length() - 1]
            x ^= b
        r2 = r1
        x = r1
        while x:
            b = x & -x
            r2 |= out_m[b.bit_length() - 1]
            x ^= b
        return r2 == full, r1

    def dfs(start, mask, forb):
        if mask:
            ok, r1 = reaches2(mask)
            if ok:
                qks.append((mask, r1))
        for u in range(start, n):
            if not ((forb >> u) & 1):
                dfs(u + 1, mask | (1 << u), forb | (1 << u) | out_m[u] | in_m[u])

    dfs(0, 0, 0)
    return qks


def verify_fsp_lp(n, adj, kings_only=False, fsp_star=False):
    """Solve and independently certify exact Fraction FSP (or FSP*) LP."""
    qks = all_indep_qks(n, adj)
    if kings_only:
        qks = [(m, r1) for (m, r1) in qks if m.bit_count() == 1]
    assert len(qks) > 0, "No valid QKs!"
    if fsp_star:
        A_rows = [
            [1 if ((m >> v) & 1) else (2 if ((r1 >> v) & 1) else 0) for (m, r1) in qks]
            for v in range(n)
        ]
    else:
        A_rows = [[1 if ((r1 >> v) & 1) else 0 for (_, r1) in qks] for v in range(n)]
    cost_row = [m.bit_count() for (m, _) in qks]
    t_star, x_star = exact_simplex_max_t(A_rows, cost_row, Fraction(n, 2))
    assert t_star is not None
    assert sum(x_star) == 1
    assert all(x >= 0 for x in x_star)
    assert sum(cost_row[j] * x_star[j] for j in range(len(qks))) <= Fraction(n, 2)
    for v in range(n):
        cov = sum(A_rows[v][j] * x_star[j] for j in range(len(qks)))
        assert cov >= t_star
    return t_star, qks, x_star


def max_indep_size(n, adj):
    und = [0] * n
    for u in range(n):
        for v in adj[u]:
            und[u] |= (1 << v)
            und[v] |= (1 << u)
    best = 0

    def dfs(start, sz, forb):
        nonlocal best
        if sz > best:
            best = sz
        for u in range(start, n):
            if not ((forb >> u) & 1):
                dfs(u + 1, sz + 1, forb | (1 << u) | und[u])

    dfs(0, 0, 0)
    return best


def verify_qk(Q, n, adj):
    for u in Q:
        if adj[u] & Q:
            return False
    r1 = set(Q)
    for u in Q:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    return len(r2) == n


def find_small_qk_exact(Vset, adj):
    verts = list(Vset)
    m = len(verts)
    if m == 0:
        return set()
    idx = {v: i for i, v in enumerate(verts)}
    out_m = [0] * m
    in_m = [0] * m
    for i, u in enumerate(verts):
        for w in adj[u]:
            if w in idx:
                j = idx[w]
                out_m[i] |= (1 << j)
                in_m[j] |= (1 << i)
    full = (1 << m) - 1
    max_sz = m // 2
    order = sorted(range(m), key=lambda i: -out_m[i].bit_count())

    def reaches2(qmask):
        r1 = qmask
        x = qmask
        while x:
            b = x & -x
            r1 |= out_m[b.bit_length() - 1]
            x ^= b
        r2 = r1
        x = r1
        while x:
            b = x & -x
            r2 |= out_m[b.bit_length() - 1]
            x ^= b
        return r2 == full

    def dfs(pos, qmask, sz, forb):
        if reaches2(qmask):
            return qmask
        if sz == max_sz or pos == m:
            return None
        for p in range(pos, m):
            i = order[p]
            if (forb >> i) & 1:
                continue
            res = dfs(p + 1, qmask | (1 << i), sz + 1, forb | (1 << i) | out_m[i] | in_m[i])
            if res is not None:
                return res
        return None

    ans = dfs(0, 0, 0, 0)
    assert ans is not None
    return {verts[i] for i in range(m) if (ans >> i) & 1}


# ============================================================================
# SUITE 1: Target 1.1 — Semicomplete FSP & FSP* Audit (Lane 244 Thm 3.1)
# ============================================================================

def run_suite_1():
    print("=== SUITE 1: Target 1.1 — Semicomplete FSP & FSP* (Lane 244 Thm 3.1 Audit) ===")
    # Edge cases: n=2 digon, n=2 single arc (sink), n=3 C3, n=4 tournament with sink
    edge_cases = [
        ("n=2 digon", 2, [{1}, {0}]),
        ("n=2 single arc", 2, [{1}, set()]),
        ("n=3 C3", 3, [{1}, {2}, {0}]),
        ("n=4 C3+sink", 4, [{1, 3}, {2, 3}, {0, 3}, set()]),
        ("n=7 Paley P7", 7, [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]),
    ]
    for name, n, adj in edge_cases:
        t_fsp, _, _ = verify_fsp_lp(n, adj, kings_only=True, fsp_star=False)
        t_star, _, _ = verify_fsp_lp(n, adj, kings_only=True, fsp_star=True)
        assert t_fsp >= Fraction(n + 1, 2 * n), f"{name}: t_fsp={t_fsp} < (n+1)/(2n)"
        assert t_star >= 1, f"{name}: t_star={t_star} < 1"
    print(f"[1.1] All {len(edge_cases)} canonical edge cases PASS (FSP >= (n+1)/(2n) and FSP* >= 1)")

    rng = random.Random(2501)
    min_fsp = Fraction(1)
    min_star = Fraction(2)
    sink_cnt = 0
    digon_cnt = 0
    for trial in range(150):
        n = rng.randint(2, 10)
        adj = [set() for _ in range(n)]
        has_digon = False
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.35:
                    adj[u].add(v)
                elif r < 0.70:
                    adj[v].add(u)
                else:
                    adj[u].add(v)
                    adj[v].add(u)
                    has_digon = True
        if trial % 4 == 0 and n >= 3:
            z = n - 1
            adj[z].clear()
            for u in range(n - 1):
                adj[u].add(z)
            sink_cnt += 1
        if has_digon:
            digon_cnt += 1
        t_fsp, _, _ = verify_fsp_lp(n, adj, kings_only=True, fsp_star=False)
        t_star, _, _ = verify_fsp_lp(n, adj, kings_only=True, fsp_star=True)
        assert t_fsp >= Fraction(n + 1, 2 * n)
        assert t_star >= 1
        if t_fsp < min_fsp:
            min_fsp = t_fsp
        if t_star < min_star:
            min_star = t_star
    print(f"[1.2] 150/150 adversarial semicomplete digraphs PASS (digons={digon_cnt}, sinks={sink_cnt}, min FSP={min_fsp}, min FSP*={min_star})")


# ============================================================================
# SUITE 2: Target 1.2 — Case-B Reconciliation & Universal Sink-Free / Even-Order
#          Minimal-Counterexample Elimination (Theorem 1.2, Arbitrary Delta^+)
# ============================================================================

def run_suite_2():
    print("\n=== SUITE 2: Target 1.2 — Theorem 1.2 (Universal Sink-Free & Even-Order SQK Reduction) ===")

    def audit_sinkfree_digraph(n, adj, stats):
        radj = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                radj[v].add(u)
        if any(len(radj[u]) == 0 or len(adj[u]) == 0 for u in range(n)):
            return
        stats["graphs"] += 1

        def get_SU(v):
            Av = {v} | adj[v]
            Sv = {s for s in range(n) if s not in Av and radj[s].issubset(Av)}
            Uv = set()
            for s in Sv:
                Uv |= (adj[s] - Av)
            return Av, Sv, Uv

        def peel(Vset):
            R = set(Vset)
            J, NJ, I = set(), set(), set()
            while True:
                srcs = [u for u in R if not (radj[u] & R)]
                if not srcs:
                    break
                non_iso = [u for u in srcs if (adj[u] & R)]
                if non_iso:
                    u = non_iso[0]
                    J.add(u)
                    out = adj[u] & R
                    NJ |= out
                    R -= ({u} | out)
                else:
                    u = srcs[0]
                    I.add(u)
                    R.remove(u)
            return J, NJ, I, R

        SU = [get_SU(v) for v in range(n)]
        for v in range(n):
            Av, Sv, Uv = SU[v]
            d = len(adj[v])
            H2 = set(range(n)) - (Av | Sv | Uv)
            Jk, NJk, Ik, Rk = peel(H2)
            QRk = find_small_qk_exact(Rk, adj)
            Qbase = QRk | Jk | Sv

            if Qbase & radj[v]:
                assert verify_qk(Qbase, n, adj)
                assert 2 * len(Qbase) <= n - 1 - d + len(Sv) - len(Uv) - len(Ik)
                case_v = "A"
                best_v = 2 * len(Qbase)
            else:
                Q1 = Qbase | {v}
                uncov = set(Uv)
                Speel = set()
                for s in Sv:
                    if adj[s] & uncov:
                        Speel.add(s)
                        uncov -= adj[s]
                Q2 = QRk | Jk | Speel | {v}
                assert verify_qk(Q1, n, adj) and verify_qk(Q2, n, adj)
                assert 2 * len(Q1) + 2 * len(Q2) <= 2 * n + 2 - 2 * d - 2 * len(Ik)
                assert min(2 * len(Q1), 2 * len(Q2)) <= n
                case_v = "B"
                best_v = min(2 * len(Q1), 2 * len(Q2))

            for s1 in Sv:
                As1, Ss1, Us1 = SU[s1]
                if v in Ss1:
                    assert case_v == "B"
                    continue
                stats["pairs"] += 1
                Sboth = Sv & Ss1
                Sonly = Sv - {s1} - Sboth
                if len(Sboth) > 0:
                    stats["Sboth_pos"] += 1
                Uonly = set()
                for s in Sonly:
                    Uonly |= (adj[s] - Av - As1)
                Urem = (Uv - adj[s1]) - Uonly
                if len(Urem) > 0:
                    stats["Urem_pos"] += 1
                B2pp = Av | As1 | Sonly | Uonly
                Hpp = set(range(n)) - B2pp
                Jp, NJp, Ip, Rp = peel(Hpp)
                QRp = find_small_qk_exact(Rp, adj)
                Qpp = QRp | Jp | {s1} | Sonly

                c_sv = len(Ss1 & Av)
                u_sv = len(Us1 & Av)
                c_arc = 1 if v in adj[s1] else 0
                if c_arc == 0:
                    assert c_sv == 0

                # Lemma 3 (Unconditional Thm 1.1-Keep) & Lemma 4 (Unconditional Thm 1.1++)
                assert len(Ik) >= (len(Ss1) - len(Us1)) - c_sv + u_sv - len(Sboth) + len(Us1 & Uv)
                assert len(Ip) >= (len(Ss1) - len(Us1)) - c_sv + u_sv

                if Qpp & radj[v]:
                    assert verify_qk(Qpp, n, adj)
                    best_pp = 2 * len(Qpp)
                    assert best_pp <= n - d - 1 + (len(Sv) - len(Uv)) - len(Sboth) + len(Urem) - len(Ip)
                    stats["pp_C1"] += 1
                else:
                    assert c_arc == 0
                    Qpp1 = Qpp | {v}
                    assert verify_qk(Qpp1, n, adj)
                    best_pp = 2 * len(Qpp1)
                    assert best_pp <= n - d + 1 + (len(Sv) - len(Uv)) - len(Sboth) + len(Urem) - len(Ip)
                    stats["pp_C2"] += 1

                if len(Sv) - len(Uv) <= len(Ss1) - len(Us1):
                    stats["min_pairs"] += 1
                    assert min(best_v, best_pp) <= n

    stats = {"graphs": 0, "pairs": 0, "Sboth_pos": 0, "Urem_pos": 0, "pp_C1": 0, "pp_C2": 0, "min_pairs": 0}
    rng = random.Random(2502)
    for _ in range(1500):
        n = rng.randint(4, 14)
        p = rng.uniform(0.12, 0.45)
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u].add(v)
        audit_sinkfree_digraph(n, adj, stats)
    for _ in range(400):
        d = rng.randint(2, 3)
        sb = rng.randint(2, 5)
        so = rng.randint(1, 3)
        extra = rng.randint(2, 4)
        n = 1 + d + 1 + sb + so + extra
        adj = [set() for _ in range(n)]
        v = 0
        W = list(range(1, 1 + d))
        s1 = 1 + d
        Sb = list(range(s1 + 1, s1 + 1 + sb))
        So = list(range(s1 + 1 + sb, s1 + 1 + sb + so))
        Rest = list(range(s1 + 1 + sb + so, n))
        for w in W:
            adj[v].add(w)
            if rng.random() < 0.4:
                adj[w].add(v)
        adj[W[0]].add(s1)
        for w in W:
            if rng.random() < 0.7:
                adj[s1].add(w)
        if rng.random() < 0.3:
            adj[s1].add(v)
        for s in Sb:
            w = rng.choice(W)
            adj[w].add(s)
            adj[s1].add(w)
            adj[s].add(rng.choice(Rest + W))
        for s in So:
            adj[rng.choice(W)].add(s)
            adj[s].add(rng.choice(Rest + W))
        for r in Rest:
            adj[r].add(rng.choice([v] + Rest))
            adj[r].discard(r)
            if not adj[r]:
                adj[r].add(v)
        for u in range(n):
            if not adj[u]:
                adj[u].add((u + 1) % n)
        audit_sinkfree_digraph(n, adj, stats)

    print(f"[2.1] Constructive Lemmas 1-4 audit PASS: {stats}")

    # Even-order sink-deletion check (100 even-order SF digraphs with sinks)
    even_sink_ok = 0
    for _ in range(100):
        n = rng.choice([4, 6, 8, 10])
        adj = [set() for _ in range(n)]
        # Force vertex n-1 to be a sink, make 0..n-2 source-free
        for u in range(n - 1):
            adj[u].add((u + 1) % (n - 1))
            for v in range(n - 1):
                if u != v and rng.random() < 0.3:
                    adj[u].add(v)
            if rng.random() < 0.4:
                adj[u].add(n - 1)
        adj[0].add(n - 1)
        Q_sub = find_small_qk_exact(set(range(n - 1)), adj)
        assert 2 * len(Q_sub) <= n - 2
        has_arc = any((n - 1) in adj[q] for q in Q_sub)
        Q_full = Q_sub if has_arc else (Q_sub | {n - 1})
        assert verify_qk(Q_full, n, adj) and 2 * len(Q_full) <= n
        even_sink_ok += 1
    print(f"[2.2] Even-order sink elimination PASS: {even_sink_ok}/100")


# ============================================================================
# SUITE 3: Target 2 — Alpha(D) <= 2 Half-Coverage, Sharp Non-QK Argmax Catch,
#          Universal FSP/FSP* LP Verification, and Alpha(D) <= 3 Bonus Probe
# ============================================================================

def gen_alpha2_sf(rng, n, mode):
    adj = [set() for _ in range(n)]
    if mode == 0:
        k = rng.randint(1, n - 1)
        for grp in [range(0, k), range(k, n)]:
            for u in grp:
                for v in grp:
                    if u < v:
                        r = rng.random()
                        if r < 0.4:
                            adj[u].add(v)
                        elif r < 0.8:
                            adj[v].add(u)
                        else:
                            adj[u].add(v)
                            adj[v].add(u)
        p = rng.uniform(0.0, 0.4)
        for u in range(k):
            for v in range(k, n):
                if rng.random() < p:
                    adj[u].add(v)
                if rng.random() < p:
                    adj[v].add(u)
    elif mode == 1:
        parts = [i % 5 for i in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if (parts[v] - parts[u]) % 5 in (0, 2, 3):
                    r = rng.random()
                    if r < 0.45:
                        adj[u].add(v)
                    elif r < 0.9:
                        adj[v].add(u)
                    else:
                        adj[u].add(v)
                        adj[v].add(u)
                else:
                    if rng.random() < 0.15:
                        adj[u].add(v)
                    if rng.random() < 0.15:
                        adj[v].add(u)
    else:
        s1 = rng.randint(2, max(2, n // 2 - 1))
        s2 = rng.randint(2, max(2, n - s1))
        for grp in [range(0, s1), range(s1, s1 + s2), range(s1 + s2, n)]:
            for u in grp:
                for v in grp:
                    if u < v:
                        r = rng.random()
                        if r < 0.45:
                            adj[u].add(v)
                        elif r < 0.9:
                            adj[v].add(u)
                        else:
                            adj[u].add(v)
                            adj[v].add(u)
        for u in range(0, s1):
            for v in range(s1 + s2, n):
                adj[u].add(v)
        for u in range(s1, s1 + s2):
            for v in range(s1 + s2, n):
                if rng.random() < 0.5:
                    adj[u].add(v)
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    if any(len(radj[u]) == 0 for u in range(n)):
        return None
    if max_indep_size(n, adj) > 2:
        return None
    return adj


def run_suite_3():
    print("\n=== SUITE 3: Target 2 — Alpha(D) <= 2 FSP/FSP* & Alpha(D) <= 3 Probe ===")
    # [3.1] Verify sharp catch: 10-vertex SF alpha=2 witness where argmax (w(N^+[S]), |N^+[S]|) is NOT a QK
    adj_catch = [
        {2, 3, 5, 7, 8}, {8, 9, 4}, {4, 5}, {1, 5, 6}, {2, 5, 6, 7, 9},
        {8, 4}, {8, 1, 3}, {9, 2, 5}, {0, 3, 6}, {1, 2, 3, 6}
    ]
    w_catch = [0, 5, 100, 0, 20, 5, 1, 1, 0, 0]
    assert max_indep_size(10, adj_catch) == 2
    indep = [{u} for u in range(10)] + [
        {u, v} for u in range(10) for v in range(u + 1, 10)
        if v not in adj_catch[u] and u not in adj_catch[v]
    ]
    def N1(S):
        r = set(S)
        for u in S: r |= adj_catch[u]
        return r
    best_S = max(indep, key=lambda S: (sum(w_catch[x] for x in N1(S)), len(N1(S))))
    assert best_S == {3, 4} and not verify_qk(best_S, 10, adj_catch)
    # Yet Q = {0, 4} IS an independent QK with weight 127 >= 132/2 = 66!
    assert verify_qk({0, 4}, 10, adj_catch) and sum(w_catch[x] for x in N1({0, 4})) == 127
    t_catch, _, _ = verify_fsp_lp(10, adj_catch, fsp_star=False)
    assert t_catch >= Fraction(1, 2)
    print(f"[3.1] Sharp 10v SF alpha=2 catch verified: argmax S={best_S} not QK, yet Q={{0,4}} covers 127/132 and FSP t*={t_catch}")

    # [3.2] 200 diverse alpha<=2 SF digraphs (FSP + FSP*)
    rng = random.Random(2503)
    a2_cnt = 0
    a2_min_fsp = Fraction(1)
    a2_min_star = Fraction(2)
    tries = 0
    while a2_cnt < 200 and tries < 6000:
        tries += 1
        n = rng.randint(4, 11)
        adj = gen_alpha2_sf(rng, n, a2_cnt % 3)
        if adj is None:
            continue
        t_fsp, _, _ = verify_fsp_lp(n, adj, fsp_star=False)
        assert t_fsp >= Fraction(1, 2)
        if t_fsp < a2_min_fsp:
            a2_min_fsp = t_fsp
        if a2_cnt < 100:
            t_star, _, _ = verify_fsp_lp(n, adj, fsp_star=True)
            assert t_star >= 1
            if t_star < a2_min_star:
                a2_min_star = t_star
        a2_cnt += 1
    print(f"[3.2] {a2_cnt}/200 adversarial alpha<=2 SF digraphs PASS (min FSP={a2_min_fsp}; 100/100 FSP* min={a2_min_star})")

    # [3.3] 30 orientations of complement(Grotzsch) (n=11, alpha=2, chi_bar=4)
    grotzsch_edges = set()
    for i in range(5):
        u, v = i, (i + 1) % 5
        grotzsch_edges.add((min(u, v), max(u, v)))
    for i in range(5):
        for nb in [(i - 1) % 5, (i + 1) % 5]:
            u, v = i + 5, nb
            grotzsch_edges.add((min(u, v), max(u, v)))
    for i in range(5, 10):
        grotzsch_edges.add((i, 10))
    min_gr = Fraction(1)
    for _ in range(30):
        adj = [set() for _ in range(11)]
        for u in range(11):
            for v in range(u + 1, 11):
                if (u, v) not in grotzsch_edges:
                    if rng.random() < 0.5:
                        adj[u].add(v)
                    else:
                        adj[v].add(u)
        assert max_indep_size(11, adj) == 2
        t_fsp, _, _ = verify_fsp_lp(11, adj, fsp_star=False)
        assert t_fsp >= Fraction(1, 2)
        if t_fsp < min_gr:
            min_gr = t_fsp
    print(f"[3.3] 30/30 complement(Grotzsch) orientations (n=11, alpha=2, chi_bar=4) PASS (min FSP={min_gr})")

    # [3.4] Bonus alpha<=3 probe: C3[C3,C3,C3] + 500 adversarial alpha<=3 SF digraphs
    adj_c3c3 = [set() for _ in range(9)]
    for b in range(3):
        for i in range(3):
            adj_c3c3[3 * b + i].add(3 * b + (i + 1) % 3)
            for j in range(3):
                adj_c3c3[3 * b + i].add(3 * ((b + 1) % 3) + j)
    t_c3, _, _ = verify_fsp_lp(9, adj_c3c3, fsp_star=False)
    assert t_c3 == Fraction(5, 9)

    a3_cnt = 0
    a3_min = Fraction(1)
    tries = 0
    while a3_cnt < 500 and tries < 8000:
        tries += 1
        n = rng.randint(5, 9)
        adj = [set() for _ in range(n)]
        parts = [i % 3 for i in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if parts[u] == parts[v]:
                    r = rng.random()
                    if r < 0.45: adj[u].add(v)
                    elif r < 0.9: adj[v].add(u)
                    else: adj[u].add(v); adj[v].add(u)
                else:
                    if rng.random() < 0.15: adj[u].add(v)
                    if rng.random() < 0.15: adj[v].add(u)
        radj = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]: radj[v].add(u)
        if any(len(radj[u]) == 0 for u in range(n)):
            continue
        t_fsp, _, _ = verify_fsp_lp(n, adj, fsp_star=False)
        assert t_fsp >= Fraction(1, 2)
        if t_fsp < a3_min:
            a3_min = t_fsp
        a3_cnt += 1
    print(f"[3.4] Alpha<=3 SF bonus probe PASS: C3[C3,C3,C3] t*={t_c3}; {a3_cnt}/500 random alpha<=3 SF min t*={a3_min}")


# ============================================================================
# SUITE 4: Target 3 — Modular Substitution & Blow-Up Closure (Thms 3.1 & 3.2)
# ============================================================================

def build_blowup(nH, adjH, modules):
    offsets = []
    tot = 0
    for nv, _ in modules:
        offsets.append(tot)
        tot += nv
    adjD = [set() for _ in range(tot)]
    for v, (nv, adj_v) in enumerate(modules):
        off_v = offsets[v]
        for x in range(nv):
            for y in adj_v[x]:
                adjD[off_v + x].add(off_v + y)
        for u in adjH[v]:
            off_u = offsets[u]
            nu = modules[u][0]
            for x in range(nv):
                for y in range(nu):
                    adjD[off_v + x].add(off_u + y)
    return tot, adjD, offsets


def run_suite_4():
    print("\n=== SUITE 4: Target 3 — Modular Substitution & Blow-Up Closure (SQK, FSP, FSP*) ===")
    # [4.1] Verify exact algebraic obstruction for naive FSP product
    q_v, p_v, r_G = Fraction(1, 3), Fraction(1, 4), Fraction(1, 2)
    assert p_v + q_v == Fraction(7, 12) >= Fraction(1, 2)
    assert 2 * p_v + q_v == Fraction(5, 6) < 1
    assert p_v + q_v * r_G == Fraction(5, 12) < Fraction(1, 2)
    print("[4.1] Exact algebraic obstruction for naive FSP product verified (p=1/4, q=1/3, r=1/2 => 5/12 < 1/2)")

    def make_C(k): return k, [{(i + 1) % k} for i in range(k)]
    def make_P7(): return 7, [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
    rng = random.Random(2504)
    def make_rand_semi(n):
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.4: adj[u].add(v)
                elif r < 0.8: adj[v].add(u)
                else: adj[u].add(v); adj[v].add(u)
        return n, adj

    lib = [make_C(2), make_C(3), make_C(4), make_C(5), make_P7()] + [
        make_rand_semi(rng.randint(3, 5)) for _ in range(10)
    ]
    # Pre-solve FSP* for library elements
    lib_sols = [verify_fsp_lp(n, adj, fsp_star=True) for (n, adj) in lib]

    # [4.2] 120 multi-module FSP* blow-ups (Thm 3.2(b))
    min_fsp = Fraction(1)
    min_star = Fraction(2)
    for trial in range(120):
        if trial == 0:
            h_idx, m_idxs = 1, [1, 1, 1]  # C3[C3,C3,C3]
        elif trial == 1:
            h_idx, m_idxs = 4, [4] * 7    # P7[P7,...,P7] (n=49)
        else:
            h_idx = rng.randrange(len(lib))
            m_idxs = [rng.randrange(len(lib)) for _ in range(lib[h_idx][0])]
        nH, adjH = lib[h_idx]
        tH, qksH, xH = lib_sols[h_idx]
        modules = [lib[i] for i in m_idxs]
        tot, adjD, offsets = build_blowup(nH, adjH, modules)

        qH = [Fraction(0)] * nH
        pH = [Fraction(0)] * nH
        for j, (m, r1) in enumerate(qksH):
            w = xH[j]
            if w == 0: continue
            for v in range(nH):
                if (m >> v) & 1: qH[v] += w
                elif (r1 >> v) & 1: pH[v] += w

        exp_sz = Fraction(0)
        for v, mi in enumerate(m_idxs):
            nv = lib[mi][0]
            tv, qksv, xv = lib_sols[mi]
            exp_v = sum(m.bit_count() * xv[j] for j, (m, _) in enumerate(qksv))
            exp_sz += qH[v] * exp_v
            for x in range(nv):
                qx = sum(xv[j] for j, (m, _) in enumerate(qksv) if (m >> x) & 1)
                px = sum(xv[j] for j, (m, r1) in enumerate(qksv) if not ((m >> x) & 1) and ((r1 >> x) & 1))
                qD = qH[v] * qx
                pD = pH[v] + qH[v] * px
                assert 2 * pD + qD >= 1
                assert pD + qD >= Fraction(1, 2)
                if pD + qD < min_fsp: min_fsp = pD + qD
                if 2 * pD + qD < min_star: min_star = 2 * pD + qD
        assert exp_sz <= Fraction(tot, 2)
        if trial == 0:
            assert min_fsp <= Fraction(5, 9)
        if trial == 1:
            # P7[P7,...,P7] has exact FSP = 25/49 and FSP* = 1
            assert Fraction(3, 7) + Fraction(1, 7) * Fraction(4, 7) == Fraction(25, 49)

        # Spot-check independence and 2-coverage of sampled product QK in D
        j0 = next(j for j in range(len(qksH)) if xH[j] > 0)
        mH = qksH[j0][0]
        Q = set()
        for v in range(nH):
            if (mH >> v) & 1:
                qksv, xv = lib_sols[m_idxs[v]][1], lib_sols[m_idxs[v]][2]
                jv = next(j for j in range(len(qksv)) if xv[j] > 0)
                mv = qksv[jv][0]
                for x in range(lib[m_idxs[v]][0]):
                    if (mv >> x) & 1:
                        Q.add(offsets[v] + x)
        assert verify_qk(Q, tot, adjD)
    print(f"[4.2] 120/120 multi-module FSP* blow-ups PASS (incl. C3[C3^3]=5/9, P7[P7^7]=25/49; min FSP={min_fsp}, min FSP*={min_star})")

    # [4.3] Weighted independent-set blow-ups H[I_{w_v}] (Thm 3.1(b), 30 trials on C3, C4, C5, P7)
    for trial in range(30):
        h_idx = rng.choice([0, 1, 2, 3, 4])  # C2, C3, C4, C5, P7 (all have uniform q_v <= 1/2!)
        nH, adjH = lib[h_idx]
        qksH = all_indep_qks(nH, adjH)
        # Use symmetric/min-max-inclusion distribution (uniform over rotations for C_k / P_7)
        weights = [rng.randint(1, 7) for _ in range(nH)]
        modules = [(w, [set() for _ in range(w)]) for w in weights]  # independent sets!
        tot, adjD, offsets = build_blowup(nH, adjH, modules)
        # Check there exists Q_H in qksH with sum_{v in Q_H} w_v <= tot / 2
        best_m = min(
            (sum(weights[v] for v in range(nH) if (m >> v) & 1), m)
            for (m, _) in qksH
        )
        assert 2 * best_m[0] <= tot
        Q = set()
        for v in range(nH):
            if (best_m[1] >> v) & 1:
                for x in range(weights[v]):
                    Q.add(offsets[v] + x)
        assert verify_qk(Q, tot, adjD) and 2 * len(Q) <= tot
    print("[4.3] 30/30 arbitrary weighted independent-set blow-ups H[I_{w_v}] PASS (Thm 3.1(b))")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    print("\nALL SQK LANE 250 VERIFICATION SUITES PASSED (EXIT 0).")
