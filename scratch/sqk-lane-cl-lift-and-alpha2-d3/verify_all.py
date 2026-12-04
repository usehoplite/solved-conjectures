#!/usr/bin/env python3
"""
Exact integer / Fraction verification for Lane 123:
  Target 1: Universal Weighted Chvatal-Lovasz (CL) Safe Lift (Plain WLQK & StrongSim)
  Target 2: Delta(D_bar) <= 3, alpha(D) <= 2 & Co-Bipartite Closures
Zero floating-point approximations in any certificate.
"""
from fractions import Fraction
import random
import sys

# ---------- Exact Digraph Utilities ----------

def closed_out(n, out_adj, S):
    cov = set(S)
    for u in S:
        cov |= out_adj[u]
    return cov

def all_qks(n, out_adj, subset=None):
    if subset is None:
        verts = list(range(n))
    else:
        verts = sorted(subset)
    vset = set(verts)
    in_adj = [set() for _ in range(n)]
    for u in verts:
        for v in out_adj[u]:
            if v in vset:
                in_adj[v].add(u)
    qks = []
    if not verts:
        return [frozenset()]
    def dfs(idx, cur, forb):
        if idx == len(verts):
            if not cur:
                return
            n1 = set(cur)
            for u in cur:
                n1 |= (out_adj[u] & vset)
            n2 = set(n1)
            for u in n1:
                n2 |= (out_adj[u] & vset)
            if n2 == vset:
                qks.append(frozenset(cur))
            return
        v = verts[idx]
        dfs(idx + 1, cur, forb)
        if v not in forb:
            nf = forb | {v} | (out_adj[v] & vset) | in_adj[v]
            dfs(idx + 1, cur | {v}, nf)
    dfs(0, set(), set())
    return qks

def is_alpha2(n, out_adj):
    nonadj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and j not in out_adj[i] and i not in out_adj[j]:
                nonadj[i].add(j)
    for i in range(n):
        for j in nonadj[i]:
            if j > i and (nonadj[i] & nonadj[j]):
                return False
    return True

def is_oriented(n, out_adj):
    for i in range(n):
        for j in out_adj[i]:
            if i in out_adj[j]:
                return False
    return True

def is_strongly_connected(n, out_adj):
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in out_adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True

def exact_simplex_game(A):
    """
    Exact Fraction Simplex solver for max_{p in Delta(m)} min_{i in [n]} sum_j A[i][j] p[j].
    Returns (val, p_opt, w_opt) where val = exact Fraction,
    p_opt in Delta(m) satisfies (A p_opt)_i >= val for all i,
    w_opt in Delta(n) satisfies (w_opt^T A)_j <= val for all j.
    """
    n = len(A)
    m = len(A[0])
    # Shift by +1 so value >= 1: maximize sum_{i=0}^{n-1} x_i s.t. sum_i x_i (A[i][j] + 1) <= 1, x_i >= 0.
    R, C = m, n + m
    T = [[Fraction(0) for _ in range(C + 1)] for _ in range(R + 1)]
    for j in range(m):
        for i in range(n):
            T[j][i] = Fraction(A[i][j]) + 1
        T[j][n + j] = Fraction(1)
        T[j][C] = Fraction(1)
    for i in range(n):
        T[R][i] = Fraction(-1)
    basis = [n + j for j in range(R)]
    while True:
        # Bland's rule
        col = -1
        for c in range(C):
            if T[R][c] < 0:
                col = c
                break
        if col == -1:
            break
        row = -1
        min_rat = None
        for r in range(R):
            if T[r][col] > 0:
                rat = T[r][C] / T[r][col]
                if min_rat is None or rat < min_rat or (rat == min_rat and basis[r] < basis[row]):
                    min_rat = rat
                    row = r
        assert row != -1, "Unbounded LP"
        basis[row] = col
        piv = T[row][col]
        T[row] = [x / piv for x in T[row]]
        for r in range(R + 1):
            if r != row and T[r][col] != 0:
                f = T[r][col]
                T[r] = [T[r][c] - f * T[row][c] for c in range(C + 1)]
    opt = T[R][C]
    val = Fraction(1) / opt - 1
    w = [Fraction(0)] * n
    for r in range(R):
        if basis[r] < n:
            w[basis[r]] = T[r][C] / opt
    p = [T[R][n + j] / opt for j in range(m)]
    # Self-verify primal & dual!
    assert sum(w) == 1 and all(x >= 0 for x in w)
    assert sum(p) == 1 and all(x >= 0 for x in p)
    for i in range(n):
        assert sum(Fraction(A[i][j]) * p[j] for j in range(m)) >= val
    for j in range(m):
        assert sum(w[i] * Fraction(A[i][j]) for i in range(n)) <= val
    return val, p, w


# ---------- Suite 1: Target 1 Positive Theorems ----------

def suite1_cl_positive():
    print("=== Suite 1: Exact-Fraction Verification of Theorem 1.1 (Distributional CL-Lift & Digon-Source Deletion) ===")
    rng = random.Random(12345)
    digon_src_checked = 0
    general_p_le_half = 0
    for trial in range(80):
        n = rng.randint(5, 8)
        out_adj = [set() for _ in range(n)]
        # Make vertex 0 a digon-source: every in-neighbor of 0 is also an out-neighbor of 0!
        # Pick 1..3 out-neighbors of 0; some of them also point back to 0 (digons!).
        k_out = rng.randint(1, min(3, n - 1))
        nout0 = set(rng.sample(range(1, n), k_out))
        for y in nout0:
            out_adj[0].add(y)
            if rng.random() < 0.6:
                out_adj[y].add(0)  # digon!
        for i in range(1, n):
            for j in range(i + 1, n):
                if rng.random() < 0.45:
                    out_adj[i].add(j)
                if rng.random() < 0.35:
                    out_adj[j].add(i)
        # Verify N-(0) <= N+(0)
        in0 = {u for u in range(n) if 0 in out_adj[u]}
        assert in0 <= out_adj[0]
        H = set(range(n)) - ({0} | out_adj[0])
        qksH = all_qks(n, out_adj, H)
        if not H:
            mu_prime = [(frozenset(), Fraction(1))]
        else:
            H_list = sorted(H)
            A = [[Fraction(1) if x in (closed_out(n, out_adj, qp) & H) else Fraction(0)
                  for qp in qksH] for x in H_list]
            valH, pH, _ = exact_simplex_game(A)
            assert valH >= Fraction(1, 2)
            mu_prime = [(qksH[j], pH[j]) for j in range(len(qksH)) if pH[j] > 0]
        # CL lift of mu_prime
        p_hit = sum(prob for qp, prob in mu_prime if 0 in closed_out(n, out_adj, qp))
        assert p_hit == 0, f"Expected p=0 for digon-source, got {p_hit}"
        lifted = []
        for qp, prob in mu_prime:
            Q = qp if 0 in closed_out(n, out_adj, qp) else (qp | {0})
            lifted.append((Q, prob))
        # Verify every lifted Q is a valid QK of D and every vertex is covered at >= 1/2
        qksD = set(all_qks(n, out_adj))
        for Q, _ in lifted:
            assert Q in qksD
        for x in range(n):
            cov_x = sum(prob for Q, prob in lifted if x in closed_out(n, out_adj, Q))
            assert cov_x >= Fraction(1, 2)
        digon_src_checked += 1

    # Also test general p <= 1/2 CL lifts (where N-(v) \ N+(v) != empty, so p > 0 is possible!)
    for trial in range(150):
        n = rng.randint(5, 7)
        out_adj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.45:
                    out_adj[i].add(j)
                if rng.random() < 0.2:
                    out_adj[j].add(i)
        for v in range(n):
            H = set(range(n)) - ({v} | out_adj[v])
            if not H:
                continue
            qksH = all_qks(n, out_adj, H)
            H_list = sorted(H)
            A = [[Fraction(1) if x in (closed_out(n, out_adj, qp) & H) else Fraction(0)
                  for qp in qksH] for x in H_list]
            valH, pH, _ = exact_simplex_game(A)
            if valH < Fraction(1, 2):
                continue
            mu_prime = [(qksH[j], pH[j]) for j in range(len(qksH)) if pH[j] > 0]
            p_hit = sum(prob for qp, prob in mu_prime if v in closed_out(n, out_adj, qp))
            if Fraction(0) < p_hit <= Fraction(1, 2):
                lifted = [(qp if v in closed_out(n, out_adj, qp) else (qp | {v}), prob)
                          for qp, prob in mu_prime]
                for x in range(n):
                    cov_x = sum(prob for Q, prob in lifted if x in closed_out(n, out_adj, Q))
                    assert cov_x >= Fraction(1, 2)
                general_p_le_half += 1
                break
    print(f"  [PASS] Verified {digon_src_checked} exact-Fraction digon-source CL lifts (p=0, N-(v)<=N+(v))")
    print(f"  [PASS] Verified {general_p_le_half} nontrivial 0 < p <= 1/2 distributional CL lifts (all cover >= 1/2)")


# ---------- Suite 2: Target 1 Sharp Refutations ----------

def verify_univ_cl_refutation(name, n, arcs, w_int, expect_oriented):
    out_adj = [set() for _ in range(n)]
    for u, v in arcs:
        out_adj[u].add(v)
    assert is_alpha2(n, out_adj), f"{name} is not alpha<=2"
    if expect_oriented:
        assert is_oriented(n, out_adj), f"{name} is not oriented"
    W = sum(w_int)
    witness_per_v = []
    for v in range(n):
        H = set(range(n)) - ({v} | out_adj[v])
        WH = sum(w_int[x] for x in H)
        qksH = all_qks(n, out_adj, H)
        bad_qp = None
        for qp in qksH:
            covH = closed_out(n, out_adj, qp) & H
            if 2 * sum(w_int[x] for x in covH) >= WH:
                Q = qp if v in closed_out(n, out_adj, qp) else (qp | {v})
                covD = closed_out(n, out_adj, Q)
                if 2 * sum(w_int[x] for x in covD) < W:
                    bad_qp = (sorted(qp), sorted(Q), sum(w_int[x] for x in covD))
                    break
        assert bad_qp is not None, f"{name}: vertex {v} did NOT fail Universal-over-Q' CL lift!"
        witness_per_v.append((v, bad_qp))
    worst_cov = max(b[2] for _, b in witness_per_v)
    print(f"  [PASS] {name} (n={n}, alpha<=2, oriented={is_oriented(n, out_adj)}, SC={is_strongly_connected(n, out_adj)}): "
          f"ALL {n} pivots fail Univ-over-Q' CL lift (max lifted cov = {Fraction(worst_cov, W)} < 1/2)")

def suite2_cl_refutations():
    print("\n=== Suite 2: Sharp Refutations of CL Safe Lift Variants (Theorems 1.2, 1.3, 1.4) ===")
    # Theorem 1.2a: D6^CL (n=6, alpha<=2, digons)
    arcs6 = [(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(2,0),(2,4),(3,4),(3,5),(4,1),(4,5),(5,0),(5,2),(5,3)]
    w6 = [161, 0, 228, 270, 104, 237]
    verify_univ_cl_refutation("D6_CL", 6, arcs6, w6, expect_oriented=False)

    # Theorem 1.2b: D7^CL (n=7, ORIENTED, alpha<=2, 0 digons!)
    arcs7 = [(0,1),(0,4),(1,4),(2,3),(2,4),(3,0),(3,5),(4,5),(4,6),(5,1),(5,2),(5,6),(6,0),(6,1),(6,3)]
    w7 = [110, 0, 86, 230, 180, 149, 245]
    verify_univ_cl_refutation("D7_CL", 7, arcs7, w7, expect_oriented=True)

    # Theorem 1.3: T5 refutes Distributional CL Safe Lift (even existential over v and mu')
    out_T5 = [{(i + 1) % 5, (i + 2) % 5} for i in range(5)]
    assert is_oriented(5, out_T5) and is_strongly_connected(5, out_T5)
    for v in range(5):
        H = set(range(5)) - ({v} | out_T5[v])
        qksH = all_qks(5, out_T5, H)
        assert len(qksH) == 1
        qp = qksH[0]
        Q = qp if v in closed_out(5, out_T5, qp) else (qp | {v})
        cov = closed_out(5, out_T5, Q)
        for y in out_T5[v]:
            assert y not in cov
    print("  [PASS] T5 (n=5 regular tournament): refutes Distributional CL Safe Lift (every v has unique lift with 0 cov on N+(v))")

    # Theorem 1.4a: Algebraic (w,c)-dual CL inequalities fail on T5 at w=1, c=0
    w_T5 = [1, 1, 1, 1, 1]
    c_T5 = [0, 0, 0, 0, 0]
    for v in range(5):
        lhs1 = w_T5[v] + c_T5[v] + sum(c_T5[y] for y in out_T5[v])
        rhs1 = sum(w_T5[y] for y in out_T5[v])
        assert lhs1 < rhs1
    print("  [PASS] T5 with w=1, c=0: refutes algebraic (w,c)-dual CL inequalities (1 < 2 at every vertex)")

    # Theorem 1.4b: T4 (n=4, oriented, SC, sf, sink-free) with w=0, c=(1,0,1,5) refutes Existential (w,c)-dual CL lift
    out_T4 = [{1, 2}, {2}, {3}, {0, 1}]
    assert is_oriented(4, out_T4) and is_strongly_connected(4, out_T4)
    w_T4 = [0, 0, 0, 0]
    c_T4 = [1, 0, 1, 5]
    for v in range(4):
        H = set(range(4)) - ({v} | out_T4[v])
        rhsH = Fraction(sum(w_T4[x] for x in H) - sum(c_T4[x] for x in H), 2)
        qksH = all_qks(4, out_T4, H)
        for qp in qksH:
            valH = sum(w_T4[x] for x in (closed_out(4, out_T4, qp) & H)) - sum(c_T4[x] for x in qp)
            assert valH < rhsH, f"Unexpected valid Q' at v={v}"
    print("  [PASS] T4 (n=4 SC sf sink-free tournament) with w=0, c=(1,0,1,5): refutes Existential (w,c)-dual CL lift at ALL 4 pivots")


# ---------- Suite 3: Target 2 Theorems & Witnesses ----------

def blockers_of(n, out_adj, u):
    n1 = {u} | out_adj[u]
    n2 = set(n1)
    for x in n1:
        n2 |= out_adj[x]
    return set(range(n)) - n2

def nonadj_of(n, out_adj, u):
    return {v for v in range(n) if v != u and v not in out_adj[u] and u not in out_adj[v]}

def is_bcov(n, out_adj, u):
    B = blockers_of(n, out_adj, u)
    M = nonadj_of(n, out_adj, u)
    for b in B:
        in_b = {x for x in range(n) if b in out_adj[x]} | {b}
        if not (in_b & M):
            return True
    return False

def is_sok_exact(n, out_adj, u):
    B = blockers_of(n, out_adj, u)
    if not B:
        return True
    M = sorted(nonadj_of(n, out_adj, u))
    mqk = []
    for x in M:
        Bx = blockers_of(n, out_adj, x)
        if not (B & Bx):
            mqk.append(x)
    if not mqk:
        return False
    A = [[Fraction(1) if (y == x or y in out_adj[x]) else Fraction(0) for x in mqk] for y in M]
    val, _, _ = exact_simplex_game(A)
    return val >= Fraction(1, 2)

def suite3_target2():
    print("\n=== Suite 3: Exact-Fraction Verification of Target 2 (Theorem 2.2 & Sharp Witness D7_bip) ===")
    # 1. Exact verification of D7_bip (n=7, oriented, Delta(D_bar)=3, B-cov-irred, |V \ S_ok|=1)
    n = 7
    arcs_D7 = [(0,4),(0,6),(1,3),(1,4),(1,5),(2,0),(2,1),(3,2),(4,3),(4,6),(5,2),(5,3),(6,5)]
    out_D7 = [set() for _ in range(n)]
    for u, v in arcs_D7:
        out_D7[u].add(v)
    assert is_alpha2(n, out_D7) and is_oriented(n, out_D7) and is_strongly_connected(n, out_D7)
    max_dbar = max(len(nonadj_of(n, out_D7, u)) for u in range(n))
    assert max_dbar == 3
    assert not any(is_bcov(n, out_D7, u) for u in range(n))
    sok = [u for u in range(n) if is_sok_exact(n, out_D7, u)]
    non_sok = [u for u in range(n) if u not in sok]
    assert non_sok == [6]
    # Check Bipartisan Support Closure LP (diagonal = 1/2) on S_ok: exact 17/36 < 1/2!
    B_mat = []
    for y in range(n):
        row = []
        for u in sok:
            if y in out_D7[u] and u not in out_D7[y]:
                row.append(Fraction(1))
            elif u in out_D7[y] and y not in out_D7[u]:
                row.append(Fraction(0))
            else:
                row.append(Fraction(1, 2))
        B_mat.append(row)
    val_bip, _, w_bip = exact_simplex_game(B_mat)
    assert val_bip == Fraction(17, 36)
    # Check V x S_ok LP (diagonal = 1): exact 30/53 >= 1/2 (guaranteed by Theorem 2.2!)
    R_mat = []
    for y in range(n):
        row = []
        for u in sok:
            if y == u or y in out_D7[u]:
                row.append(Fraction(1))
            elif y in nonadj_of(n, out_D7, u):
                row.append(Fraction(1, 2))
            else:
                row.append(Fraction(0))
        R_mat.append(row)
    val_vsok, _, _ = exact_simplex_game(R_mat)
    assert val_vsok == Fraction(30, 53)
    print(f"  [PASS] D7_bip (n=7, oriented, SC, alpha<=2, Delta(D_bar)=3, B-cov-irred, V\\S_ok={{6}}): "
          f"exact bip_S_ok = {val_bip} < 1/2 (refutes supp(p*)<=S_ok), exact V x S_ok = {val_vsok} >= 1/2")

    # 2. Exact-Fraction stress-test of Theorem 2.2 on 50 random B-covered-irreducible alpha<=2 digraphs
    #    with |V \ S_ok| = 1, M(u) = C_3, |M(b)| <= 4 (oriented & digons, sinks allowed)
    rng = random.Random(2026)
    checked = 0
    min_vsok = Fraction(1)
    for trial in range(500):
        if checked >= 50:
            break
        n = rng.randint(7, 10)
        out_adj = [set() for _ in range(n)]
        # Seed vertex 0 with M(0)={1,2,3} C3, B(0)={4,5} (or {4,5,6})
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    out_adj[i].add(j)
                else:
                    out_adj[j].add(i)
                if rng.random() < 0.12:  # occasional digons
                    out_adj[i].add(j)
                    out_adj[j].add(i)
        # Clear edges (0,1),(0,2),(0,3) and make {1,2,3} a C3
        for a in [1, 2, 3]:
            out_adj[0].discard(a)
            out_adj[a].discard(0)
        for a, b in [(1, 2), (2, 3), (3, 1)]:
            out_adj[a].add(b)
            out_adj[b].discard(a)
        # Blockers 4, 5 -> 0; 1->4, 4->2,3; 2->5, 5->1,3
        for b in [4, 5]:
            out_adj[b].add(0)
            out_adj[0].discard(b)
        out_adj[1].add(4); out_adj[4].discard(1)
        out_adj[4].add(2); out_adj[2].discard(4)
        out_adj[4].add(3); out_adj[3].discard(4)
        out_adj[2].add(5); out_adj[5].discard(2)
        out_adj[5].add(1); out_adj[1].discard(5)
        out_adj[5].add(3); out_adj[3].discard(5)
        for x in range(6, n):
            out_adj[0].add(x); out_adj[x].discard(0)
            for b in [4, 5]:
                if rng.random() < 0.5 and len(nonadj_of(n, out_adj, b)) < 4:
                    out_adj[b].discard(x); out_adj[x].discard(b)
                else:
                    out_adj[b].add(x); out_adj[x].discard(b)
            for a in [1, 2, 3]:
                out_adj[x].add(a); out_adj[a].discard(x)
        if not is_alpha2(n, out_adj):
            continue
        if any(is_bcov(n, out_adj, u) for u in range(n)):
            continue
        sok_list = [u for u in range(n) if is_sok_exact(n, out_adj, u)]
        non_sok_list = [u for u in range(n) if u not in sok_list]
        if len(non_sok_list) != 1:
            continue
        u0 = non_sok_list[0]
        if len(nonadj_of(n, out_adj, u0)) != 3:
            continue
        B0 = blockers_of(n, out_adj, u0)
        if any(len(nonadj_of(n, out_adj, b)) > 4 for b in B0):
            continue
        R = [[Fraction(1) if (y == u or y in out_adj[u]) else
              (Fraction(1, 2) if y in nonadj_of(n, out_adj, u) else Fraction(0))
              for u in sok_list] for y in range(n)]
        val, _, _ = exact_simplex_game(R)
        assert val >= Fraction(1, 2), f"Theorem 2.2 failed on trial {trial}: val={val}"
        if val < min_vsok:
            min_vsok = val
        checked += 1
    assert checked == 50, f"Only checked {checked} instances"
    print(f"  [PASS] Verified Theorem 2.2 on {checked} exact-Fraction B-cov-irred |V\\S_ok|=1, M(u)=C3, |M(b)|<=4 digraphs (min V x S_ok = {min_vsok} >= 1/2)")

if __name__ == "__main__":
    suite1_cl_positive()
    suite2_cl_refutations()
    suite3_target2()
    print("\nALL 3 EXACT-FRACTION VERIFICATION SUITES PASSED!")
