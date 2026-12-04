#!/usr/bin/env python3
"""
Exact integer and Fraction verification suite for Lane 71:
  Target 1: alpha(D) <= 2 Plain WLQK (>= 1/2) — Unconditional Source-Component
            Reduction (Thm 1.1), 2-Vertex Remainder Closure (Thm 1.2), and
            Sharp Refutation of Phi>=1/2-restricted Canonical S_u (G7_canon_phi_CE,
            including strictly positive w > 0) & Bipartisan-Pair (p*, q_u*).
  Target 2: General Non-Adjacent M(u)-Completion — Exact D35 (149/221) and D68
            (72/221) clearance, sharp refutations of unpruned M-Completion alone
            for Full FSQK (G4_MComp_FSQK_CE & SC oriented G5_MComp_FSQK_CE, both
            exact 1 > 1/2), and exact clearance of G4/G5/D68 by D-pruned
            M-Completion and M-Completion U CL1.
"""
from fractions import Fraction
import random


def exact_lp_max_min(A):
    """Exact rational simplex for max_{p in Delta} min_j (p^T A)_j = min_{w in Delta} max_i (A w)_i."""
    m = len(A)
    n = len(A[0])
    tab = []
    for i in range(m):
        row = [A[i][j] + Fraction(1) for j in range(n)] + [Fraction(1 if k == i else 0) for k in range(m)] + [Fraction(1)]
        tab.append(row)
    tab.append([Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)])
    basis = list(range(n, n + m))
    cols = n + m
    while True:
        enter = next((j for j in range(cols) if tab[m][j] < 0), -1)
        if enter == -1:
            break
        leave = -1
        best_r = None
        for i in range(m):
            if tab[i][enter] > 0:
                rat = tab[i][cols] / tab[i][enter]
                if best_r is None or rat < best_r or (rat == best_r and basis[i] < basis[leave]):
                    best_r = rat
                    leave = i
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for i in range(m + 1):
            if i == leave:
                continue
            f = tab[i][enter]
            if f != 0:
                tab[i] = [tab[i][j] - f * tab[leave][j] for j in range(cols + 1)]
        basis[leave] = enter
    opt_sum = tab[m][cols]
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][cols]
    w = [v / opt_sum for v in x]
    y = [tab[m][n + i] for i in range(m)]
    sy = sum(y)
    p = [v / sy for v in y]
    v_opt = Fraction(1) / opt_sum - Fraction(1)
    for i in range(m):
        assert sum(A[i][j] * w[j] for j in range(n)) <= v_opt
    for j in range(n):
        assert sum(p[i] * A[i][j] for i in range(m)) >= v_opt
    return v_opt, p, w


def exact_lp_min_max(A):
    """Exact rational simplex for min_{p in Delta} max_j (p^T A)_j = max_{w in Delta} min_i (A w)_i."""
    m = len(A)
    n = len(A[0])
    tab = []
    for j in range(n):
        row = [A[i][j] + Fraction(1) for i in range(m)] + [Fraction(1 if k == j else 0) for k in range(n)] + [Fraction(1)]
        tab.append(row)
    tab.append([Fraction(-1)] * m + [Fraction(0)] * n + [Fraction(0)])
    basis = list(range(m, m + n))
    cols = m + n
    while True:
        enter = next((c for c in range(cols) if tab[n][c] < 0), -1)
        if enter == -1:
            break
        leave = -1
        best_r = None
        for r in range(n):
            if tab[r][enter] > 0:
                rat = tab[r][cols] / tab[r][enter]
                if best_r is None or rat < best_r or (rat == best_r and basis[r] < basis[leave]):
                    best_r = rat
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(n + 1):
            if r == leave:
                continue
            f = tab[r][enter]
            if f != 0:
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    opt_sum = tab[n][cols]
    y = [Fraction(0)] * m
    for r in range(n):
        if basis[r] < m:
            y[basis[r]] = tab[r][cols]
    p = [v / opt_sum for v in y]
    w_raw = [tab[n][m + j] for j in range(n)]
    sw = sum(w_raw)
    w = [v / sw for v in w_raw]
    v_opt = Fraction(1) / opt_sum - Fraction(1)
    for j in range(n):
        assert sum(p[i] * A[i][j] for i in range(m)) <= v_opt
    for i in range(m):
        assert sum(A[i][j] * w[j] for j in range(n)) >= v_opt
    return v_opt, p, w


def is_alpha_le_2(out):
    n = len(out)
    adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if j in adj[i]:
                continue
            for k in range(j + 1, n):
                if k not in adj[i] and k not in adj[j]:
                    return False
    return True


def is_oriented(out):
    for u, nbrs in enumerate(out):
        if u in nbrs:
            return False
        for v in nbrs:
            if u in out[v]:
                return False
    return True


def is_source_free(out):
    n = len(out)
    in_deg = [0] * n
    for u in range(n):
        for v in out[u]:
            in_deg[v] += 1
    return all(d > 0 for d in in_deg)


def is_strongly_connected(out):
    n = len(out)
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in out[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True


def npp_sub(out, u, sub):
    o = out[u] & sub
    r = {u} | o
    for v in o:
        r |= (out[v] & sub)
    return r


def all_qks_sub(out, sub):
    n = len(out)
    adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
    verts = sorted(sub)
    res = []

    def dfs(idx, cur, forb, cov):
        if cov == sub:
            res.append(frozenset(cur))
        for i in range(idx, len(verts)):
            v = verts[i]
            if v in forb:
                continue
            dfs(i + 1, cur | {v}, forb | adj[v] | {v}, cov | npp_sub(out, v, sub))

    dfs(0, set(), set(), set())
    return res


def verify_target1():
    # 1. Exact verification of G7_canon_phi_CE (both w >= 0 and strictly positive w > 0)
    out7 = [{3, 6}, {3, 5}, {0, 6}, {4}, {0, 1}, {2, 3}, {3, 4}]
    assert is_oriented(out7) and is_source_free(out7) and is_alpha_le_2(out7)
    n = 7
    all_v = set(range(n))
    in7 = [{v for v in range(n) if u in out7[v]} for u in range(n)]
    npl7 = [{u} | out7[u] for u in range(n)]
    npp7 = [npp_sub(out7, u, all_v) for u in range(n)]
    M7 = [all_v - {u} - out7[u] - in7[u] for u in range(n)]

    w_base = [
        Fraction(15826, 100000), Fraction(0), Fraction(36759, 100000),
        Fraction(8898, 100000), Fraction(15431, 100000), Fraction(0),
        Fraction(23086, 100000),
    ]
    assert sum(w_base) == 1
    eps = Fraction(1, 1000000)
    w_pos = [x + eps for x in w_base]
    s_pos = sum(w_pos)
    w_pos = [x / s_pos for x in w_pos]
    assert all(x > 0 for x in w_pos) and sum(w_pos) == 1

    for _, w in [("w_base", w_base), ("w_pos (>0)", w_pos)]:
        phi_ge_half = []
        valid_canon_phi = []
        best_canon_all = Fraction(0)
        best_flex_phi = Fraction(0)
        for u in range(n):
            phi = sum(w[v] for v in npl7[u]) + Fraction(1, 2) * sum(w[v] for v in M7[u])
            x_u = max(M7[u], key=lambda x: (sum(w[v] for v in npl7[x] & M7[u]), len(npl7[x] & M7[u])))
            su_ok = (npp7[u] | npp7[x_u]) == all_v
            if phi >= Fraction(1, 2):
                phi_ge_half.append(u)
                if su_ok:
                    valid_canon_phi.append(u)
                for x in M7[u]:
                    if (npp7[u] | npp7[x]) == all_v:
                        best_flex_phi = max(best_flex_phi, sum(w[v] for v in npl7[u] | npl7[x]))
            if su_ok:
                best_canon_all = max(best_canon_all, sum(w[v] for v in npl7[u] | npl7[x_u]))
        assert phi_ge_half == [2, 5], f"Unexpected phi>=1/2 set: {phi_ge_half}"
        assert valid_canon_phi == [], f"Expected 0 valid Canonical S_u among Phi>=1/2, got {valid_canon_phi}"
        assert best_canon_all > Fraction(1, 2) and best_flex_phi > Fraction(1, 2)

    # 2. Constructive verification of Theorem 1.1 (Source-Component Reduction) &
    #    Theorem 1.2 (2-Vertex Remainder Closure) on 300 random alpha<=2 digraphs
    rng = random.Random(2026)
    thm11_checks = 0
    thm12_checks = 0
    for t in range(300):
        nn = 5 + (t % 5)
        digons = (t % 2 == 1)
        out = [set() for _ in range(nn)]
        for i in range(nn):
            for j in range(i + 1, nn):
                r = rng.randrange(3 if digons else 2)
                if r == 0:
                    out[i].add(j)
                elif r == 1:
                    out[j].add(i)
                else:
                    out[i].add(j)
                    out[j].add(i)
        for _ in range(nn * 2):
            u, v = rng.randrange(nn), rng.randrange(nn)
            if u == v:
                continue
            ou, ov = (v in out[u]), (u in out[v])
            out[u].discard(v)
            out[v].discard(u)
            if not is_alpha_le_2(out):
                if ou:
                    out[u].add(v)
                if ov:
                    out[v].add(u)
        raw = [rng.randrange(1, 50) for _ in range(nn)]
        sw = sum(raw)
        w = [Fraction(x, sw) for x in raw]
        all_nn = set(range(nn))
        reach = []
        for s in range(nn):
            vis = {s}
            q = [s]
            while q:
                u = q.pop()
                for v in out[u]:
                    if v not in vis:
                        vis.add(v)
                        q.append(v)
            reach.append(vis)
        sccs = []
        seen = set()
        for u in range(nn):
            if u in seen:
                continue
            comp = {v for v in range(nn) if v in reach[u] and u in reach[v]}
            sccs.append(comp)
            seen |= comp
        if len(sccs) > 1:
            src_scc = None
            for comp in sccs:
                if not any(v in comp for u in (all_nn - comp) for v in out[u]):
                    src_scc = comp
                    break
            assert src_scc is not None
            q1_best = None
            w_c1 = sum(w[v] for v in src_scc)
            for q1 in all_qks_sub(out, src_scc):
                cov1 = set().union(*(({u} | (out[u] & src_scc)) for u in q1))
                if sum(w[v] for v in cov1) >= Fraction(1, 2) * w_c1:
                    q1_best = q1
                    break
            assert q1_best is not None
            if len(q1_best) == 2:
                cov2_D = set().union(*(npp_sub(out, u, all_nn) for u in q1_best))
                cov1_D = set().union(*(({u} | out[u]) for u in q1_best))
                assert cov2_D == all_nn and sum(w[v] for v in cov1_D) >= Fraction(1, 2)
            else:
                u = next(iter(q1_best))
                in_u = {v for v in range(nn) if u in out[v]}
                mu = all_nn - {u} - out[u] - in_u
                if not mu:
                    S = {u}
                else:
                    x_u = max(mu, key=lambda x: (sum(w[v] for v in ({x} | out[x]) & mu), len(({x} | out[x]) & mu)))
                    S = {u, x_u}
                cov2_D = set().union(*(npp_sub(out, x, all_nn) for x in S))
                cov1_D = set().union(*(({x} | out[x]) for x in S))
                assert cov2_D == all_nn and sum(w[v] for v in cov1_D) >= Fraction(1, 2)
            thm11_checks += 1

        in_n = [{v for v in range(nn) if u in out[v]} for u in range(nn)]
        for u in range(nn):
            mu = all_nn - {u} - out[u] - in_n[u]
            S = {u} if not mu else {u, max(mu, key=lambda x: sum(w[v] for v in ({x} | out[x]) & mu))}
            A = set().union(*(({x} | out[x]) for x in S))
            if sum(w[v] for v in A) < Fraction(1, 2):
                continue
            Z = all_nn - set().union(*(npp_sub(out, x, all_nn) for x in S))
            if not Z:
                continue
            assert not any(z in out[a] for a in A for z in Z)
            for qz in all_qks_sub(out, Z):
                if len(qz) == 2:
                    cov2_D = set().union(*(npp_sub(out, x, all_nn) for x in qz))
                    cov1_D = set().union(*(({x} | out[x]) for x in qz))
                    assert cov2_D == all_nn and A.issubset(cov1_D) and sum(w[v] for v in cov1_D) >= Fraction(1, 2)
                    thm12_checks += 1
                elif len(qz) == 1:
                    z = next(iter(qz))
                    mz = all_nn - {z} - out[z] - in_n[z]
                    if not (A & mz):
                        assert npp_sub(out, z, all_nn) == all_nn and A.issubset({z} | out[z])
                        thm12_checks += 1

    print("[PASS 1] Target 1 (alpha<=2 Plain WLQK):")
    print("   G7_canon_phi_CE (n=7 ori sf alpha=2): Phi>=1/2 = {2, 5}, 0/2 valid Canonical S_u (both w>=0 & w>0)")
    print(f"   Theorem 1.1 (Source-Component Reduction): {thm11_checks} constructive non-SC checks passed")
    print(f"   Theorem 1.2 (2-Vertex Remainder Closure): {thm12_checks} constructive remainder checks passed")


def verify_target2():
    adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
    blowup = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]
    groups = []
    idx = 0
    for sz in blowup:
        groups.append(list(range(idx, idx + sz)))
        idx += sz
    n32 = idx
    assert n32 == 32 and groups[4] == [12]
    out32 = [set() for _ in range(n32)]
    for i in range(10):
        for j in range(10):
            if i == j:
                sz = len(groups[i])
                for a in range(sz):
                    for d in range(1, (sz - 1) // 2 + 1):
                        out32[groups[i][a]].add(groups[i][(a + d) % sz])
            elif (adj0[i] >> j) & 1:
                for u in groups[i]:
                    for v in groups[j]:
                        out32[u].add(v)
    q_cl1 = [u for u in range(32) if u != 12]
    A_cl1 = [[Fraction(1 if (v == u or v in out32[u]) else 0) for v in range(32)] for u in q_cl1]
    val_cl1, _, w32 = exact_lp_max_min(A_cl1)
    assert val_cl1 == Fraction(441, 884)

    # D35 = T32[12 <- C_4]
    n35 = 35
    out35 = [set(s) for s in out32] + [set(), set(), set()]
    c4 = [12, 32, 33, 34]
    for u in range(32):
        if u == 12:
            continue
        if 12 in out35[u]:
            for x in [32, 33, 34]:
                out35[u].add(x)
        if u in out35[12]:
            for x in [32, 33, 34]:
                out35[x].add(u)
    for i in range(4):
        out35[c4[i]].add(c4[(i + 1) % 4])
    assert is_oriented(out35) and is_source_free(out35) and is_strongly_connected(out35) and is_alpha_le_2(out35)
    w35 = list(w32) + [Fraction(0), Fraction(0), Fraction(0)]
    for x in c4:
        w35[x] = w32[12] / 4
    assert sum(w35) == 1

    all35 = set(range(n35))
    in35 = [{v for v in range(n35) if u in out35[v]} for u in range(n35)]
    npp35 = [npp_sub(out35, u, all35) for u in range(n35)]
    mcomp35 = set()
    for u in range(n35):
        mu = all35 - {u} - out35[u] - in35[u]
        if not mu:
            if npp35[u] == all35:
                mcomp35.add(frozenset([u]))
        else:
            assert len(mu) == 1
            x = next(iter(mu))
            if (npp35[u] | npp35[x]) == all35:
                mcomp35.add(frozenset([u, x]))
    assert len(mcomp35) == 33
    best_mcomp35 = max(sum(w35[v] for v in set().union(*(({u} | out35[u]) for u in q))) for q in mcomp35)
    assert best_mcomp35 == Fraction(149, 221)

    # D68 = (D35)^+
    supp35 = [u for u in range(n35) if w35[u] > 0]
    assert len(supp35) == 33
    n68 = n35 + len(supp35)
    assert n68 == 68
    out68 = [set(s) for s in out35] + [set() for _ in supp35]
    u_to_q = {}
    w68 = [Fraction(0)] * n68
    for i, u in enumerate(supp35):
        qid = n35 + i
        u_to_q[u] = qid
        out68[u].add(qid)
        w68[qid] = w35[u]
    assert is_oriented(out68) and is_source_free(out68) and sum(w68) == 1
    all68 = set(range(n68))
    in68 = [{v for v in range(n68) if u in out68[v]} for u in range(n68)]
    npp68 = [npp_sub(out68, u, all68) for u in range(n68)]

    req_Q = {u_to_q[x] for x in supp35 if x not in ({12, 33} | out35[12] | out35[33])}
    Q_star = {12, 33} | req_Q
    assert set().union(*(npp68[x] for x in Q_star)) == all68
    for x in Q_star:
        assert not (out68[x] & Q_star)
    assert sum(w68[x] for x in Q_star) == Fraction(72, 221)

    # U-seed u=12 in D-pruned M-Completion(D68) gives Q_star
    mu12 = all68 - {12} - out68[12] - in68[12]
    qm12 = {33} | (mu12 - {33, u_to_q[33]})
    assert set().union(*(npp_sub(out68, x, mu12) for x in qm12)) == mu12
    assert Q_star.issubset({12} | qm12)

    # Q_0-seed q_1 in unpruned M-Completion(D68) gives Q_star directly
    q1 = u_to_q[1]
    assert q1 in Q_star
    mu_q1 = all68 - {q1} - out68[q1] - in68[q1]
    qm_q1 = Q_star - {q1}
    assert qm_q1.issubset(mu_q1)
    assert set().union(*(npp_sub(out68, x, mu_q1) for x in qm_q1)) == mu_q1

    def check_fsqk_ce(out, expect_ori_sc):
        n = len(out)
        assert is_source_free(out)
        if expect_ori_sc:
            assert is_oriented(out) and is_strongly_connected(out) and is_alpha_le_2(out)
        all_v = set(range(n))
        in_n = [{v for v in range(n) if u in out[v]} for u in range(n)]
        adj = [out[u] | in_n[u] for u in range(n)]
        npp = [npp_sub(out, u, all_v) for u in range(n)]
        mc_unp, mc_pruned, cl1 = set(), set(), set()
        for u in range(n):
            mu = all_v - {u} - adj[u]
            for qm in all_qks_sub(out, mu):
                q = frozenset({u} | qm)
                if set().union(*(npp[v] for v in q)) == all_v:
                    mc_unp.add(q)
                    ql = sorted(q)
                    for mask in range(1, 1 << len(ql)):
                        sq = frozenset(ql[i] for i in range(len(ql)) if (mask >> i) & 1)
                        if set().union(*(npp[v] for v in sq)) == all_v:
                            mc_pruned.add(sq)
            sub = all_v - {u} - out[u]
            for qp in all_qks_sub(out, sub):
                q = set(qp)
                if not (in_n[u] & q):
                    q.add(u)
                cl1.add(frozenset(q))

        def lp_val(fam):
            fl = sorted(fam, key=lambda s: (len(s), sorted(s)))
            A = [[Fraction(1 if j in q else 0) for j in range(n)] for q in fl]
            return exact_lp_min_max(A)[0]

        v_unp = lp_val(mc_unp)
        v_pr = lp_val(mc_pruned)
        v_cl = lp_val(mc_unp | cl1)
        assert v_unp == Fraction(1)
        assert v_pr == Fraction(1, 2)
        assert v_cl == Fraction(1, 2)
        return len(mc_unp), v_unp, v_pr, v_cl

    g4_res = check_fsqk_ce([{3}, {0, 2}, {0, 1}, set()], False)
    g5_res = check_fsqk_ce([{4}, {0, 4}, {1, 4}, {1, 2}, {3}], True)

    print("[PASS 2] Target 2 (General Non-Adjacent M(u)-Completion):")
    print("   D35 (n=35 ori sf SC alpha=2): M-Completion clears at exact 149/221 > 1/2 (33 QKs)")
    print("   D68 (n=68 ori sf alpha(U)=2): Unpruned M-Comp (Q_0-seed q_1) & D-pruned M-Comp (U-seed 12) BOTH clear at exact 72/221 < 1/2")
    print(f"   G4_MComp_FSQK_CE (n=4 digon sf): Unpruned M-Comp = {g4_res[1]} > 1/2 (|Q|={g4_res[0]}), D-pruned = {g4_res[2]}, M-Comp U CL1 = {g4_res[3]}")
    print(f"   G5_MComp_FSQK_CE (n=5 ori sf SC alpha=2): Unpruned M-Comp = {g5_res[1]} > 1/2 (|Q|={g5_res[0]}), D-pruned = {g5_res[2]}, M-Comp U CL1 = {g5_res[3]}")


if __name__ == "__main__":
    verify_target1()
    verify_target2()
    print("\nALL EXACT-ARITHMETIC VERIFICATION SUITES PASSED!")
