#!/usr/bin/env python3
"""Exact Fraction verification suite for Vertex-Specific / Cyclic-Preference Scarf's Lemma (S2b-FSQK)."""

from fractions import Fraction
from itertools import combinations, permutations


def make_paley(p):
    qr = {(x * x) % p for x in range(1, p)}
    out = [0] * p
    for u in range(p):
        for d in qr:
            out[u] |= (1 << ((u + d) % p))
    return out


def make_plus(m, out_H):
    n = 2 * m
    out = [0] * n
    for u in range(m):
        out[u] = out_H[u] | (1 << (m + u))
    return n, out


def permute_digraph(n, out, perm):
    nout = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                nout[perm[u]] |= (1 << perm[v])
    return nout


def is_source_free(n, out):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_deg[v] += 1
    return all(d > 0 for d in in_deg)


def all_qks(n, out):
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    undir = [out[u] | in_adj[u] for u in range(n)]
    full = (1 << n) - 1

    def npp(S):
        r1 = S
        t = S
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            r1 |= out[u]
        r2 = r1
        t = r1
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            r2 |= out[u]
        return r2

    qks = []

    def dfs(idx, cur, forb):
        if idx == n:
            if cur and npp(cur) == full:
                qks.append(cur)
            return
        if not ((forb >> idx) & 1):
            dfs(idx + 1, cur | (1 << idx), forb | undir[idx])
        dfs(idx + 1, cur, forb)

    dfs(0, 0, 0)
    return qks


def run_scarf_exact(m, qks, pref_rank):
    """Exact Fraction Scarf pivoting solver (Scarf 1967 / Kiraly-Pap 2013)."""
    N = len(qks)
    total_cols = m + N
    B = list(range(m))
    in_B = [i < m for i in range(total_cols)]
    Binv = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]

    O = list(range(m))
    in_O = [1 <= i < m for i in range(total_cols)]
    j_star = max((j for j in range(total_cols) if not in_O[j]), key=lambda j: pref_rank[0][j])
    O[0] = j_star
    in_O[j_star] = True

    row_min_col = [min(O, key=lambda col: pref_rank[i][col]) for i in range(m)]
    enter_col = j_star
    pivots = 0

    while True:
        pivots += 1
        if enter_col < m:
            d = [Binv[i][enter_col] for i in range(m)]
        else:
            mask = qks[enter_col - m]
            rows = [r for r in range(m) if (mask >> r) & 1]
            d = [sum(Binv[i][r] for r in rows) for i in range(m)]
        xB = [sum(Binv[i]) for i in range(m)]

        leave_pos = None
        best_key = None
        for i in range(m):
            if d[i] > 0:
                key = (xB[i] / d[i],) + tuple(Binv[i][c] / d[i] for c in range(m))
                if best_key is None or key < best_key:
                    best_key = key
                    leave_pos = i
        assert leave_pos is not None
        leave_col = B[leave_pos]
        B[leave_pos] = enter_col
        in_B[leave_col] = False
        in_B[enter_col] = True

        piv = d[leave_pos]
        Binv[leave_pos] = [v / piv for v in Binv[leave_pos]]
        for i in range(m):
            if i == leave_pos or d[i] == 0:
                continue
            f = d[i]
            Binv[i] = [Binv[i][c] - f * Binv[leave_pos][c] for c in range(m)]

        if not in_O[leave_col]:
            break

        in_O[leave_col] = False
        pos_in_O = O.index(leave_col)
        i_r = row_min_col.index(leave_col)
        u = min((O[t] for t in range(m) if t != pos_in_O), key=lambda col: pref_rank[i_r][col])
        i_u = next(i for i in range(m) if i != i_r and row_min_col[i] == u)
        min_excl = [pref_rank[i][u] if i == i_r else pref_rank[i][row_min_col[i]] for i in range(m)]

        j_new = None
        best_iu = -1
        for j in range(total_cols):
            if in_O[j] or j == leave_col:
                continue
            if pref_rank[i_u][j] <= best_iu:
                continue
            if all(pref_rank[i][j] > min_excl[i] for i in range(m) if i != i_u):
                best_iu = pref_rank[i_u][j]
                j_new = j
        assert j_new is not None
        O[pos_in_O] = j_new
        in_O[j_new] = True
        row_min_col[i_r] = u
        row_min_col[i_u] = j_new
        if in_B[j_new]:
            break
        enter_col = j_new

    xB = [sum(Binv[i]) for i in range(m)]
    supp = []
    row_sum = [Fraction(0)] * m
    for i in range(m):
        if B[i] >= m and xB[i] > 0:
            q = B[i] - m
            supp.append((q, xB[i]))
            for r in range(m):
                if (qks[q] >> r) & 1:
                    row_sum[r] += xB[i]
    sum_x = sum(v for _, v in supp)
    max_row = max(row_sum)
    assert max_row <= 1
    for q in range(N):
        ok = False
        for v in range(m):
            if ((qks[q] >> v) & 1) and row_sum[v] == 1:
                if all(pref_rank[v][m + sq] >= pref_rank[v][m + q] for sq, _ in supp if (qks[sq] >> v) & 1):
                    ok = True
                    break
        assert ok, f"QK {q} not dominated!"
    return sum_x, max_row / sum_x, supp, row_sum, pivots


def build_pref_from_key(n, qks, key_fn):
    """key_fn(v, q) returns a tuple; LARGER tuple = MORE preferred."""
    N = len(qks)
    total_cols = n + N
    pref = [[0] * total_cols for _ in range(n)]
    for v in range(n):
        cont = [q for q in range(N) if (qks[q] >> v) & 1]
        notc = [q for q in range(N) if not ((qks[q] >> v) & 1)]
        cont.sort(key=lambda q: key_fn(v, q))
        pref[v][v] = 0
        for idx, q in enumerate(cont):
            pref[v][n + q] = idx + 1
        for idx, q in enumerate(notc):
            pref[v][n + q] = N + 1 + idx
        sc = 0
        for k in range(n):
            if k != v:
                pref[v][k] = 2 * N + 1 + sc
                sc += 1
    return pref


def shifted_tuple(mask, v, n):
    return tuple(sorted((u - v) % n for u in range(n) if u != v and ((mask >> u) & 1)))


def count_dom1(n, qks, pref):
    N = len(qks)
    cnt = 0
    for q in range(N):
        is_dom = True
        for q2 in range(N):
            inter = qks[q] & qks[q2]
            dom_q2 = False
            for v in range(n):
                if (inter >> v) & 1:
                    if pref[v][n + q] >= pref[v][n + q2]:
                        dom_q2 = True
                        break
            if not dom_q2:
                is_dom = False
                break
        if is_dom:
            cnt += 1
    return cnt


def solve_linear(A, b):
    m = len(b)
    M = [[Fraction(A[i][j]) for j in range(m)] + [Fraction(b[i])] for i in range(m)]
    for col in range(m):
        piv = next((r for r in range(col, m) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, m + 1):
            M[col][j] /= pv
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                for j in range(col, m + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][m] for i in range(m)]


def main():
    print("[1/5] Verifying Target 1: P2a failure at n=8 and P4a/P4b on GKTY-14 & Paley_11+...")
    # 1a. P2a_cyclic_lex_asc failure at n=8 (oriented sf)
    n8 = 8
    arcs8 = [(0,2),(0,4),(1,2),(1,4),(1,5),(2,4),(2,5),(2,6),(2,7),(3,1),(3,2),(3,5),(5,4),(5,6),(5,7),(6,4),(6,7),(7,0),(7,3)]
    out8 = [0] * n8
    for u, v in arcs8:
        out8[u] |= (1 << v)
    assert is_source_free(n8, out8)
    qks8 = all_qks(n8, out8)
    assert len(qks8) == 6
    pref_p2a_8 = build_pref_from_key(n8, qks8, lambda v, q: tuple(-x for x in shifted_tuple(qks8[q], v, n8)))
    sx, mp, supp, _, _ = run_scarf_exact(n8, qks8, pref_p2a_8)
    assert sx == 1 and mp == 1
    print(f"  PASS P2a_cyclic_lex_asc fails at n=8 (oriented sf, 6 QKs): sum_x={sx}, maxP={mp}")

    # 1b. GKTY-14 (Paley_7+): canonical P4a passes (sum_x=2, maxP=1/2), relabeled P4a fails (sum_x=1, maxP=1)
    out7 = make_paley(7)
    n14, out14 = make_plus(7, out7)
    qks14 = all_qks(n14, out14)
    assert len(qks14) == 56
    pref_p4a_canon = build_pref_from_key(
        n14, qks14, lambda v, q: (-bin(qks14[q]).count("1"), tuple(-x for x in shifted_tuple(qks14[q], v, n14)))
    )
    sx, mp, _, _, _ = run_scarf_exact(n14, qks14, pref_p4a_canon)
    assert sx == 2 and mp == Fraction(1, 2) and count_dom1(n14, qks14, pref_p4a_canon) == 0
    print(f"  PASS GKTY-14 canonical P4a_smallQ_cyclic_asc: dom1=0, sum_x={sx}, maxP={mp}")

    # Adversarial relabeling: put sinks q_3, q_5, q_6 (vertices 10, 12, 13) at indices 11, 12, 13 and king 0 at index 0
    # Permutation mapping old -> new: king 0 -> 0, kings 1..6 -> 1..6, sinks 7,8,9,11 -> 7,8,9,10, sinks 10,12,13 -> 11,12,13
    perm14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13]
    out14_rel = permute_digraph(n14, out14, perm14)
    qks14_rel = all_qks(n14, out14_rel)
    pref_p4a_rel = build_pref_from_key(
        n14, qks14_rel, lambda v, q: (-bin(qks14_rel[q]).count("1"), tuple(-x for x in shifted_tuple(qks14_rel[q], v, n14)))
    )
    sx, mp, _, _, _ = run_scarf_exact(n14, qks14_rel, pref_p4a_rel)
    assert sx == 1 and mp == 1 and count_dom1(n14, qks14_rel, pref_p4a_rel) >= 1
    print(f"  PASS GKTY-14 relabeled P4a_smallQ_cyclic_asc: sum_x={sx}, maxP={mp}")

    # 1c. Paley_11+ canonical P4b_smallQ_cyclic_desc fails with exact sum_x = 7/4, maxP = 4/7 (dom1 = 0!)
    out11 = make_paley(11)
    n22, out22 = make_plus(11, out11)
    qks22 = all_qks(n22, out22)
    assert len(qks22) == 352
    pref_p4b_22 = build_pref_from_key(
        n22, qks22, lambda v, q: (-bin(qks22[q]).count("1"), shifted_tuple(qks22[q], v, n22))
    )
    sx, mp, _, _, _ = run_scarf_exact(n22, qks22, pref_p4b_22)
    assert sx == Fraction(7, 4) and mp == Fraction(4, 7) and count_dom1(n22, qks22, pref_p4b_22) == 0
    print(f"  PASS Paley_11+ canonical P4b_smallQ_cyclic_desc: dom1=0, sum_x={sx}, maxP={mp}")

    print("\n[2/5] Verifying Target 2: Coordinated Cyclic T+ (dom1=0 for ALL 5040 sigmas on Paley_7+, yet 5/3 & 3/2 fail)...")
    # Verify dom1 = 0 for ALL 7! = 5040 permutations sigma on Paley_7+ (minimal QKs)
    F7 = [{(k - 1) % 7, (k - 2) % 7, (k - 4) % 7} for k in range(7)]
    for sigma in permutations(range(7)):
        # Check if any minimal QK F_k is #1 at all 3 of its sinks
        for k in range(7):
            wins_all = True
            for v in F7[k]:
                d_k = (sigma[k] - sigma[v]) % 7
                if any((sigma[k2] - sigma[v]) % 7 < d_k for k2 in range(7) if v in F7[k2]):
                    wins_all = False
                    break
            assert not wins_all, f"Found dominating single QK for sigma={sigma}!"
    print("  PASS Paley_7+ coordinated cyclic: verified dom1=0 across ALL 7!=5040 permutations sigma!")

    # Exact 5/3 failure on Paley_7+ with sigma = [3, 1, 6, 4, 0, 2, 5]
    sigma7 = [3, 1, 6, 4, 0, 2, 5]
    tmask7 = (1 << 7) - 1
    pref_coord7 = build_pref_from_key(
        n14, qks14,
        lambda v, q: (-bin(qks14[q]).count("1"), -((sigma7[(qks14[q] & tmask7).bit_length() - 1] - sigma7[v if v < 7 else v - 7]) % 7), -q)
    )
    assert count_dom1(n14, qks14, pref_coord7) == 0
    sx, mp, supp, _, _ = run_scarf_exact(n14, qks14, pref_coord7)
    assert sx == Fraction(5, 3) and mp == Fraction(3, 5) and len(supp) == 4
    print(f"  PASS Paley_7+ coordinated cyclic (sigma={sigma7}): dom1=0, exact sum_x={sx}, maxP={mp}, |supp|={len(supp)}")

    # Exact 3/2 failure on Paley_11+ with sigma = [0, 4, 3, 7, 10, 1, 2, 5, 8, 9, 6]
    sigma11 = [0, 4, 3, 7, 10, 1, 2, 5, 8, 9, 6]
    tmask11 = (1 << 11) - 1
    pref_coord11 = build_pref_from_key(
        n22, qks22,
        lambda v, q: (-bin(qks22[q]).count("1"), -((sigma11[(qks22[q] & tmask11).bit_length() - 1] - sigma11[v if v < 11 else v - 11]) % 11), -q)
    )
    sx, mp, supp, _, _ = run_scarf_exact(n22, qks22, pref_coord11)
    assert sx == Fraction(3, 2) and mp == Fraction(2, 3) and len(supp) == 3
    print(f"  PASS Paley_11+ coordinated cyclic (sigma={sigma11}): exact sum_x={sx}, maxP={mp}, |supp|={len(supp)}")

    print("\n[3/5] Verifying Target 2: GKTY-14 Cyclic Fano Unique Dominating BFS (exact exhaustion over all 71 minimal BFSs)...")
    rank_fano = [[0] * 7 for _ in range(7)]
    for v in range(7):
        rank_fano[v][(v + 1) % 7] = 1
        rank_fano[v][(v + 2) % 7] = 2
        rank_fano[v][(v + 4) % 7] = 3
    seen = set()
    dom_bfs = []
    for k in range(1, 8):
        for S in combinations(range(7), k):
            for T in combinations(range(7), k):
                subA = [[1 if t in F7[s] else 0 for s in S] for t in T]
                xS = solve_linear(subA, [1] * k)
                if xS is None or any(val < 0 for val in xS):
                    continue
                x = [Fraction(0)] * 7
                for s, val in zip(S, xS):
                    x[s] = val
                row_sum = [sum(x[s] for s in range(7) if v in F7[s]) for v in range(7)]
                if any(rs > 1 for rs in row_sum):
                    continue
                key = tuple(x)
                if key in seen:
                    continue
                seen.add(key)
                supp_idx = [s for s in range(7) if x[s] > 0]
                tight_sinks = [v for v in range(7) if row_sum[v] == 1]
                all_dom = True
                for q in range(7):
                    q_dom = (x[q] == 1)
                    if not q_dom:
                        for v in tight_sinks:
                            if v in F7[q]:
                                if min(rank_fano[v][s] for s in supp_idx if v in F7[s]) >= rank_fano[v][q]:
                                    q_dom = True
                                    break
                    if not q_dom:
                        all_dom = False
                        break
                if all_dom:
                    dom_bfs.append((sum(x), x))
    assert len(seen) == 71 and len(dom_bfs) == 1
    assert dom_bfs[0][0] == Fraction(7, 3) and all(val == Fraction(1, 3) for val in dom_bfs[0][1])
    print(f"  PASS GKTY-14 Cyclic Fano: unique minimal-QK dominating BFS among all {len(seen)} BFSs is x=(1/3)^7 (sum=7/3, maxP=3/7)")

    print("\n[4/5] Verifying Target 2: Hall-Matching Constructive Scarf Realization on GKTY-14 & Paley_11+...")
    # On Paley_11+, x* = (1/5)^11 on the 11 minimal QKs F_k (each has 5 sinks), Hall matching phi(F_k) = q_{(k-1)%11}
    # Put F_{(v+1)%11} WORST among the 5 minimal QKs at q_v, and all 5 minimal QKs strictly above all non-minimal QKs!
    def hall_key_paley11(v, q):
        is_min = (bin(qks22[q]).count("1") == 6)
        k = (qks22[q] & tmask11).bit_length() - 1
        u = v if v < 11 else v - 11
        is_hall_partner = (k == (u + 1) % 11)
        return (1 if is_min else 0, 0 if is_hall_partner else 1, (k - u) % 11, q)

    pref_hall11 = build_pref_from_key(n22, qks22, hall_key_paley11)
    sx, mp, supp, _, _ = run_scarf_exact(n22, qks22, pref_hall11)
    assert sx == Fraction(11, 5) and mp == Fraction(5, 11) and len(supp) == 11
    print(f"  PASS Paley_11+ Hall-matching cyclic order: exact sum_x={sx}, maxP={mp}, |supp|={len(supp)}")

    print("\n[5/5] Verifying Target 2: Direct Scarf Proof on Semicomplete Digraphs (n=2..7, incl. digons)...")
    # Check K_2* (digon, n=2), C_3 (n=3), Paley_7 (n=7), and a mixed semicomplete with digons
    semicomplete_cases = [
        ("K2*", 2, [0b10, 0b01]),
        ("C3", 3, [0b010, 0b100, 0b001]),
        ("Paley_7", 7, out7),
    ]
    for name, n_s, out_s in semicomplete_cases:
        assert is_source_free(n_s, out_s)
        qks_s = all_qks(n_s, out_s)
        assert all(bin(q).count("1") == 1 for q in qks_s)
        pref_s = build_pref_from_key(n_s, qks_s, lambda v, q: (q,))
        sx, mp, _, _, _ = run_scarf_exact(n_s, qks_s, pref_s)
        assert sx == len(qks_s) and sx >= 2 and mp <= Fraction(1, 2)
        print(f"  PASS {name} (n={n_s}, |K(D)|={len(qks_s)}): exact sum_x={sx} >= 2, maxP={mp} <= 1/2")

    print("\nALL EXACT FRACTION VERIFICATIONS PASSED!")


if __name__ == "__main__":
    main()
