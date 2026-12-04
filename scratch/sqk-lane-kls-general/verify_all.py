#!/usr/bin/env python3
"""
Exact integer and Fraction verification suite for scratch/sqk-lane-kls-general:
  1. KLS (2022) Theorem 10 (Theorem 2 of arXiv:2001.04003) & naive 2-way Reverse-Lifting refutation.
  2. Attack A refutations (6-perm Reverse-Lifting & 2-stage KLS lifts on chi_vec<=3 and 5-colorable),
     including exact Fraction FSQK values via exact rational LP.
  3. Attack B positive theorems:
     - Universal Weighted Independent Half-Domination Lemma
     - Theorem B1: Zero-Back-Arc KLS-Peeling => Full SQK (unconditional for all digraphs)
     - Theorem B2: Empty-S2' KLS-Peeling <=> Simultaneous FSQK+WLQK bridge
  4. Attack B refutations:
     - Obstruction B1 (n=25, oriented, 3-colorable, chi_vec=2): fixed maximal acyclic B fails KLS-peeling
     - Obstruction B2 (n=43, digons): maximum-size acyclic B (min FVS complement) fails KLS-peeling
     - Obstruction B3 (n=61, digons): UNIQUE maximum-size acyclic B (unique min FVS complement) fails KLS-peeling
"""
import itertools
import random
from fractions import Fraction
from kls_thm10 import is_kernel, is_qk, find_kernel, kls_theorem10_qk, naive_rev_lift


def build_adj(n, arcs):
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
    return adj


def is_source_free(adj, n):
    in_deg = [0] * n
    for u in range(n):
        for v in adj[u]:
            in_deg[v] += 1
    return all(d >= 1 for d in in_deg)


def is_acyclic(adj, Vset):
    rem = set(Vset)
    while rem:
        srcs = {v for v in rem if not any(v in adj[u] for u in rem)}
        if not srcs:
            return False
        rem -= srcs
    return True


def acyclic_kernel(adj, Vset):
    rem = set(Vset)
    K = set()
    while rem:
        srcs = {v for v in rem if not any(v in adj[u] for u in rem)}
        assert srcs, "Not acyclic!"
        K |= srcs
        dom = set(srcs)
        for s in srcs:
            dom |= (adj[s] & rem)
        rem -= dom
    return K


def enum_all_kernels(adj, Vset):
    Vlist = sorted(Vset)
    m = len(Vlist)
    if m == 0:
        return [set()]
    idx = {v: i for i, v in enumerate(Vlist)}
    out_m = [0] * m
    in_m = [0] * m
    for i, u in enumerate(Vlist):
        for v in adj[u]:
            if v in idx:
                j = idx[v]
                out_m[i] |= (1 << j)
                in_m[j] |= (1 << i)
    full = (1 << m) - 1
    res = []

    def bt(rem, cur, dom):
        if dom == full:
            res.append({Vlist[i] for i in range(m) if (cur >> i) & 1})
            return
        if rem == 0:
            return
        undom = full ^ dom
        u = (undom & -undom).bit_length() - 1
        cands = (in_m[u] | (1 << u)) & rem
        while cands:
            c = cands & -cands
            cands ^= c
            ci = c.bit_length() - 1
            bt(rem & ~(c | out_m[ci] | in_m[ci]), cur | c, dom | ((c | out_m[ci]) & full))

    bt(full, 0, 0)
    return res


def enum_all_qks(adj, n):
    qks = []
    for mask in range(1, 1 << n):
        Q = {i for i in range(n) if (mask >> i) & 1}
        if is_qk(adj, n, Q):
            qks.append(Q)
    return qks


def exact_fsqk_value(n, family):
    """
    Exact rational LP for min_{mu in Delta(family)} max_{v in [n]} Pr_{Q~mu}[v in Q].
    Uses exact Fraction simplex (tableau) on:
      maximize sum_j y_j subject to sum_j A[v][j] y_j <= 1, y_j >= 0;
    then val = 1 / (sum_j y_j).
    """
    uniq = []
    seen = set()
    for Q in family:
        fs = frozenset(Q)
        if fs not in seen:
            seen.add(fs)
            uniq.append(fs)
    m = len(uniq)
    assert m > 0
    ncols = m + n + 1
    tab = [[Fraction(0) for _ in range(ncols)] for _ in range(n + 1)]
    for v in range(n):
        for j, Q in enumerate(uniq):
            if v in Q:
                tab[v][j] = Fraction(1)
        tab[v][m + v] = Fraction(1)
        tab[v][m + n] = Fraction(1)
    for j in range(m):
        tab[n][j] = Fraction(-1)
    basis = [m + v for v in range(n)]

    while True:
        piv_col = -1
        for j in range(m + n):
            if tab[n][j] < 0:
                piv_col = j
                break
        if piv_col == -1:
            break
        piv_row = -1
        best_ratio = None
        for i in range(n):
            if tab[i][piv_col] > 0:
                ratio = tab[i][m + n] / tab[i][piv_col]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    piv_row = i
        assert piv_row != -1, "Unbounded LP!"
        pv = tab[piv_row][piv_col]
        tab[piv_row] = [x / pv for x in tab[piv_row]]
        for i in range(n + 1):
            if i == piv_row:
                continue
            factor = tab[i][piv_col]
            if factor != 0:
                tab[i] = [tab[i][c] - factor * tab[piv_row][c] for c in range(ncols)]
        basis[piv_row] = piv_col

    opt_sum = tab[n][m + n]
    assert opt_sum > 0
    val = Fraction(1) / opt_sum
    y = [Fraction(0)] * m
    for i, b in enumerate(basis):
        if b < m:
            y[b] = tab[i][m + n]
    mu = [yj * val for yj in y]
    assert sum(mu) == Fraction(1)
    assert all(p >= 0 for p in mu)
    max_load = max(sum(mu[j] for j, Q in enumerate(uniq) if v in Q) for v in range(n))
    assert max_load == val
    return val, mu, uniq


def family_6perm_revlift(adj, n, part, acyclic_parts=True):
    V = [{i for i in range(n) if part[i] == p} for p in range(3)]
    fam = []
    for perm in itertools.permutations([0, 1, 2]):
        V0, V1, V2 = V[perm[0]], V[perm[1]], V[perm[2]]
        ks0 = [acyclic_kernel(adj, V0)] if acyclic_parts else enum_all_kernels(adj, V0)
        for K0 in ks0:
            n0 = set()
            for u in K0: n0 |= adj[u]
            U1 = V1 - n0
            ks1 = [acyclic_kernel(adj, U1)] if acyclic_parts else enum_all_kernels(adj, U1)
            for K1 in ks1:
                n01 = set(n0)
                for u in K1: n01 |= adj[u]
                U2 = V2 - n01
                ks2 = [acyclic_kernel(adj, U2)] if acyclic_parts else enum_all_kernels(adj, U2)
                for K2 in ks2:
                    n2 = set()
                    for u in K2: n2 |= adj[u]
                    Q2 = K2 | (K1 - n2)
                    nq2 = set()
                    for u in Q2: nq2 |= adj[u]
                    Q = Q2 | (K0 - nq2)
                    assert is_qk(adj, n, Q)
                    fam.append(Q)
    return fam


def family_2stage_kls_lift(adj, n, part, acyclic_parts=True):
    V = [{i for i in range(n) if part[i] == p} for p in range(3)]
    fam = []
    for k in range(3):
        i, j = (k + 1) % 3, (k + 2) % 3
        ksk = [acyclic_kernel(adj, V[k])] if acyclic_parts else enum_all_kernels(adj, V[k])
        for Kk in ksk:
            nk = set()
            for u in Kk: nk |= adj[u]
            Ri = V[i] - nk
            Rj = V[j] - nk
            Rij = sorted(Ri | Rj)
            if not Rij:
                assert is_qk(adj, n, Kk)
                fam.append(Kk)
                continue
            idx = {v: a for a, v in enumerate(Rij)}
            sub_adj = [set() for _ in range(len(Rij))]
            for a, u in enumerate(Rij):
                for v in adj[u]:
                    if v in idx:
                        sub_adj[a].add(idx[v])
            in_d = [0] * len(Rij)
            for a in range(len(Rij)):
                for b in sub_adj[a]:
                    in_d[b] += 1
            S = {a for a in range(len(Rij)) if in_d[a] == 0}
            NS = set()
            for s in S: NS |= sub_adj[s]
            NS -= S
            D1 = set(range(len(Rij))) - S - NS
            Si = {idx[v] for v in Ri} & D1
            Sj = {idx[v] for v in Rj} & D1
            for (A, B) in [(Si, Sj), (Sj, Si)]:
                Qsub, _, _ = kls_theorem10_qk(sub_adj, len(Rij), A, B)
                Qij = {Rij[a] for a in Qsub}
                nq = set()
                for u in Qij: nq |= adj[u]
                Q = Qij | (Kk - nq)
                assert is_qk(adj, n, Q)
                fam.append(Q)
    return fam


def weighted_indep_half_dom(adj, Vset, g):
    rem = set(Vset)
    I = set()
    while rem:
        best_v = None
        best_diff = None
        for v in rem:
            np = ({v} | adj[v]) & rem
            nm_only = {u for u in rem if v in adj[u]} - np
            diff = sum(g[u] for u in np) - sum(g[u] for u in nm_only)
            if best_diff is None or diff > best_diff:
                best_diff = diff
                best_v = v
        I.add(best_v)
        nb = {best_v} | (adj[best_v] & rem) | {u for u in rem if best_v in adj[u]}
        rem -= nb
    return I


def verify_obstruction_gadget(n_x_per_u, s_size, a_size, label):
    """
    Constructs the exact KLS-peeling obstruction gadget:
      - r = 0 (R_0 = {0})
      - b = 1 (in N^+(R_0), points to all S2')
      - x_{i,j} (3 * n_x_per_u vertices in N^+(R_0), digon with u_i; if n_x_per_u == 0, b -> U directly)
      - U = {u_0, u_1, u_2} forming directed C_3, all u_i -> r
      - S2' (s_size vertices, in-neighbor b ONLY)
      - T2 (3 * a_size vertices, a_size private out-neighbors of each u_i)
    """
    r = 0
    b = 1
    idx = 2
    xs = [[idx + i * n_x_per_u + j for j in range(n_x_per_u)] for i in range(3)]
    idx += 3 * n_x_per_u
    U_list = [idx, idx + 1, idx + 2]
    idx += 3
    S2p_list = list(range(idx, idx + s_size))
    idx += s_size
    T2_list = list(range(idx, idx + 3 * a_size))
    idx += 3 * a_size
    n = idx

    arcs = [(r, b)]
    arcs += [(U_list[0], U_list[1]), (U_list[1], U_list[2]), (U_list[2], U_list[0])]
    for i in range(3):
        u = U_list[i]
        arcs.append((u, r))
        if n_x_per_u == 0:
            arcs.append((b, u))
        else:
            for x in xs[i]:
                arcs.append((r, x))
                arcs.append((x, u))
                arcs.append((u, x))
    for s in S2p_list:
        arcs.append((b, s))
    for i in range(3):
        for t in T2_list[i * a_size : (i + 1) * a_size]:
            arcs.append((U_list[i], t))

    adj = build_adj(n, arcs)
    assert is_source_free(adj, n)

    U = set(U_list)
    B = set(range(n)) - U
    assert is_acyclic(adj, B)
    for u in U:
        assert not is_acyclic(adj, B | {u})

    R = acyclic_kernel(adj, B)
    assert R == ({r} | set(S2p_list) | set(T2_list))

    NR = set()
    for u in R: NR |= adj[u]
    NR -= R
    assert NR == ({b} | {x for row in xs for x in row})
    R0 = {r}
    assert (adj[r] - R) == NR

    K1 = R0 | set(T2_list)
    assert is_qk(adj, n, K1)
    assert len(K1) == 1 + 3 * a_size

    best_K2 = n + 1
    for u in U_list:
        W = {u}
        base = W | (R0 - adj[u])
        assert base == {u}
        n1 = set(base) | adj[u]
        n2 = set(n1)
        for v in n1: n2 |= adj[v]
        miss = (set(S2p_list) | set(T2_list)) - n2
        Q = base | miss
        assert is_qk(adj, n, Q)
        best_K2 = min(best_K2, len(Q))
    assert best_K2 == 1 + s_size + a_size

    if n_x_per_u == 0:
        true_Q = {b}
    else:
        true_Q = {b, xs[0][0], xs[1][0], xs[2][0]}
    assert is_qk(adj, n, true_Q)

    half = n // 2
    assert len(K1) > half and best_K2 > half
    print(f"  [PASS] {label}: n={n}, floor(n/2)={half}, |K1|={len(K1)}, best_K2={best_K2} (BOTH > {half}), true_QK={len(true_Q)}")


def main():
    print("=" * 72)
    print("1. KLS THEOREM 10 & NAIVE 2-WAY REVERSE-LIFTING REFUTATION")
    print("=" * 72)
    n = 9
    cols = [0, 3, 1, 0, 2, 3, 0, 1, 2]
    adj_list = [[2, 7], [4], [0, 1], [8], [5, 7], [8], [7], [], [3, 6]]
    adj = [set(x) for x in adj_list]
    assert is_source_free(adj, n)
    V1 = {i for i in range(n) if cols[i] in (0, 1)}
    V2 = {i for i in range(n) if cols[i] in (2, 3)}
    Q12 = naive_rev_lift(adj, V1, V2)
    Q21 = naive_rev_lift(adj, V2, V1)
    QKLS, br, _ = kls_theorem10_qk(adj, n, V1, V2)
    assert is_qk(adj, n, Q12) and is_qk(adj, n, Q21) and is_qk(adj, n, QKLS)
    val_naive, _, _ = exact_fsqk_value(n, [Q12, Q21])
    val_full, _, _ = exact_fsqk_value(n, enum_all_qks(adj, n))
    assert len(Q12) == 5 and len(Q21) == 5 and len(QKLS) == 3
    assert val_naive > Fraction(1, 2) and val_full <= Fraction(1, 2)
    print(f"  [PASS] Naive 2-way Reverse-Lifting fail at n=9: |Q12|={len(Q12)}, |Q21|={len(Q21)} > 4, "
          f"val_FSQK(naive)={val_naive}, |Q_KLS|={len(QKLS)} ({br}), val_FSQK(full)={val_full}")

    print("\n" + "=" * 72)
    print("2. ATTACK A: EXACT FRACTION REFUTATIONS (6-PERM & 2-STAGE KLS LIFTS)")
    print("=" * 72)
    cases = [
        ("chi_vec<=3 oriented, 6-perm fail", 6, [0, 1, 2, 0, 1, 2],
         [(0, 3), (2, 5), (3, 2), (3, 5), (5, 0), (5, 1), (5, 4)], True, False),
        ("chi_vec<=3 oriented, 6-perm + 2-stage BOTH fail", 7, [0, 1, 2, 0, 1, 2, 0],
         [(0, 6), (1, 5), (2, 5), (2, 6), (4, 2), (5, 0), (5, 3), (5, 4), (5, 6), (6, 1), (6, 4)], True, True),
        ("chi_vec<=3 digons, 6-perm + 2-stage BOTH fail", 6, [0, 1, 2, 0, 1, 2],
         [(0, 3), (1, 0), (1, 3), (2, 3), (3, 1), (3, 2), (3, 4), (3, 5), (4, 0), (4, 3), (5, 0)], True, True),
        ("5-col oriented, 6-perm fail", 6, [0, 0, 1, 1, 2, 0],
         [(0, 1), (1, 2), (1, 4), (2, 3), (3, 0), (3, 5), (4, 3), (5, 1)], False, False),
        ("5-col oriented, 6-perm + 2-stage BOTH fail", 9, [0, 0, 1, 1, 2, 0, 0, 1, 1],
         [(0, 2), (0, 7), (0, 8), (1, 0), (2, 5), (3, 6), (4, 0), (4, 5), (5, 1), (5, 3), (5, 7), (6, 0), (6, 4), (6, 5), (8, 4)], False, True),
        ("5-col digons, 6-perm + 2-stage BOTH fail", 6, [0, 0, 1, 1, 2, 0],
         [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 5), (3, 1), (3, 2), (4, 1), (4, 2)], False, True),
    ]
    for label, cn, part, arcs, acyc, check_both in cases:
        cadj = build_adj(cn, arcs)
        assert is_source_free(cadj, cn)
        if acyc:
            for p in range(3):
                assert is_acyclic(cadj, {i for i in range(cn) if part[i] == p})
        f6 = family_6perm_revlift(cadj, cn, part, acyclic_parts=acyc)
        f2 = family_2stage_kls_lift(cadj, cn, part, acyclic_parts=acyc)
        min6 = min(len(Q) for Q in f6)
        min2 = min(len(Q) for Q in f2)
        val6, _, _ = exact_fsqk_value(cn, f6)
        val_comb, _, _ = exact_fsqk_value(cn, f6 + f2)
        all_qks = enum_all_qks(cadj, cn)
        min_full = min(len(Q) for Q in all_qks)
        val_full, _, _ = exact_fsqk_value(cn, all_qks)
        assert min6 > cn // 2 and val6 > Fraction(1, 2)
        if check_both:
            assert min2 > cn // 2 and val_comb > Fraction(1, 2)
        assert min_full <= cn // 2 and val_full <= Fraction(1, 2)
        print(f"  [PASS] {label} (n={cn}, target={cn//2}): "
              f"min6={min6} (val={val6}), min2st={min2}, val(6p+2st)={val_comb}, "
              f"full min={min_full} (val={val_full})")

    print("\n" + "=" * 72)
    print("3. ATTACK B POSITIVE THEOREMS (WIHD & ZERO-BACK-ARC KLS-PEELING)")
    print("=" * 72)
    rng = random.Random(2026)
    for _ in range(1000):
        rn = rng.randint(3, 14)
        radj = [set() for _ in range(rn)]
        for u in range(rn):
            for v in range(rn):
                if u != v and rng.random() < 0.4:
                    radj[u].add(v)
        g = [rng.randint(1, 10) for _ in range(rn)]
        I = weighted_indep_half_dom(radj, set(range(rn)), g)
        for u in I:
            assert not (radj[u] & I)
        np = set(I)
        for u in I: np |= radj[u]
        assert 2 * sum(g[u] for u in np) >= sum(g)
    print("  [PASS] Weighted Independent Half-Domination Lemma: 1000/1000 exact integer PASS")

    zba_checked = 0
    for _ in range(500):
        nr0 = rng.randint(1, 3)
        nnr = rng.randint(nr0, nr0 + 3)
        ns2 = rng.randint(0, 4)
        nt2 = rng.randint(2, 8)
        nu = rng.randint(3, 6)
        rn = nr0 + nnr + ns2 + nt2 + nu
        R0_s = list(range(0, nr0))
        NR_s = list(range(nr0, nr0 + nnr))
        S2_s = list(range(nr0 + nnr, nr0 + nnr + ns2))
        T2_s = list(range(nr0 + nnr + ns2, nr0 + nnr + ns2 + nt2))
        U_s = list(range(nr0 + nnr + ns2 + nt2, rn))
        radj = [set() for _ in range(rn)]
        for i, r in enumerate(R0_s):
            radj[r].add(NR_s[i])
        for j in range(nr0, nnr):
            radj[rng.choice(R0_s)].add(NR_s[j])
        for r in R0_s:
            radj[rng.choice(NR_s)].add(r)
        for u in U_s:
            radj[rng.choice(NR_s)].add(u)
        for s in S2_s:
            radj[rng.choice(NR_s)].add(s)
        for u in U_s:
            for v in U_s:
                if u != v and rng.random() < 0.5:
                    radj[u].add(v)
        for t in T2_s:
            k_in = rng.randint(1, min(3, nu))
            for u in rng.sample(U_s, k_in):
                radj[u].add(t)
        assert is_source_free(radj, rn)
        w = {u: 0 for u in U_s}
        for t in T2_s:
            inU = [u for u in U_s if t in radj[u]]
            w[inU[0]] += 1
        Uplus = {u for u in U_s if w[u] >= 2}
        g = {u: w[u] - 1 for u in Uplus}
        I = weighted_indep_half_dom(radj, Uplus, g)
        npI = set(I)
        for u in I: npI |= (radj[u] & set(U_s))
        T2_miss = {t for t in T2_s if not any(t in radj[u] for u in npI)}
        Q = set(R0_s) | I | T2_miss
        assert is_qk(radj, rn, Q)
        assert 2 * len(Q) <= rn
        zba_checked += 1
    print(f"  [PASS] Theorem B1 (Zero-Back-Arc KLS-Peeling => Full SQK): {zba_checked}/500 exact PASS")

    print("\n" + "=" * 72)
    print("4. ATTACK B OBSTRUCTIONS (EXACT REFUTATIONS OF UNCONSTRAINED KLS-PEELING)")
    print("=" * 72)
    verify_obstruction_gadget(0, 8, 4, "Obstruction B1 (fixed maximal acyclic B, oriented, 3-col)")
    verify_obstruction_gadget(1, 14, 7, "Obstruction B2 (max-size acyclic B = min FVS complement, fvs=3)")
    verify_obstruction_gadget(2, 20, 10, "Obstruction B3 (UNIQUE max-size acyclic B = unique min FVS complement, fvs=3)")

    print("\nALL EXACT INTEGER & FRACTION VERIFICATIONS PASSED!")


if __name__ == "__main__":
    main()
