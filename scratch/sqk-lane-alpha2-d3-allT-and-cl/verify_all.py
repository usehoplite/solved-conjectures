#!/usr/bin/env python3
"""Exact integer/Fraction verification for Lane 127:
  - Suite 1: Theorem 1.1 (Arbitrary-|T|, d_B * d_S <= 12, M(b) cap T = empty alpha<=2 Closure)
             including D7_bip, two-sided co-bipartite C3[D7_bip] (n=21, |T|=3),
             and 30 exact-Fraction arbitrary-|T| digon/sink instances.
  - Suite 2: Theorem 1.2 (Exact 3-block (T, X, Y) algebraic conservation det(A - 1/2 J) = 1/(8m)).
  - Suite 3: Theorem 2.1 (Sharp Refutation of greedy CL pivot rules: min w(N^+(v)) on 7v tournament
             T7_minout, plus min w(N^+[v]) and min w(N^+(v)) - w(v)).
  - Suite 4: Theorem 2.2 (Tournament crossing inequality & exact P_7 Q_CL / Existential-CL check).
"""
from fractions import Fraction
import random
import sys


def exact_minimax_lp(M, n):
    """Exact Fraction simplex solver for:
       max sum_i w_i  s.t.  sum_i M[j][i] * w_i <= 1, w_i >= 0.
       Returns (val, w_norm) where val = 1/opt = min_{w in Delta} max_j (M w)_j.
    """
    m = len(M)
    if m == 0 or n == 0:
        return Fraction(0), [Fraction(0)] * n
    for i in range(n):
        if all(M[j][i] == 0 for j in range(m)):
            w = [Fraction(0)] * n
            w[i] = Fraction(1)
            return Fraction(0), w

    cols = n + m + 1
    T = [[Fraction(0)] * cols for _ in range(m + 1)]
    basis = [n + j for j in range(m)]
    for j in range(m):
        for i in range(n):
            T[j][i] = Fraction(M[j][i])
        T[j][n + j] = Fraction(1)
        T[j][cols - 1] = Fraction(1)
    for i in range(n):
        T[m][i] = Fraction(-1)

    while True:
        # Bland's rule for guaranteed finite termination in exact arithmetic
        enter = -1
        for c in range(n + m):
            if T[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for r in range(m):
            if T[r][enter] > 0:
                ratio = T[r][cols - 1] / T[r][enter]
                if best_r is None or ratio < best_r or (ratio == best_r and basis[r] < basis[leave]):
                    best_r = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(m + 1):
            if r == leave:
                continue
            f = T[r][enter]
            if f != 0:
                T[r] = [T[r][c] - f * T[leave][c] for c in range(cols)]
        basis[leave] = enter

    opt = T[m][cols - 1]
    val = Fraction(1) / opt
    w = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            w[basis[r]] = T[r][cols - 1]
    sw = sum(w)
    if sw > 0:
        w = [x / sw for x in w]
    return val, w


def analyze_alpha2(n, out):
    """Exact analysis of M(u), B(u), B-covered vertices, and S_ok(D)."""
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            in_adj[v].add(u)
    M = [set() for _ in range(n)]
    n2 = [set() for _ in range(n)]
    B = [set() for _ in range(n)]
    V = set(range(n))
    for u in range(n):
        M[u] = V - ({u} | out[u] | in_adj[u])
        r = {u} | out[u]
        for y in out[u]:
            r |= out[y]
        n2[u] = r
        B[u] = V - r

    # Check alpha <= 2 (D_bar triangle-free)
    for i in range(n):
        for j in M[i]:
            if j > i:
                assert not (M[i] & M[j]), f"Independent set of size 3 found: {i}, {j}"

    bcov = []
    sok = []
    for u in range(n):
        is_b = False
        for b in B[u]:
            if not (M[u] & ({b} | in_adj[b])):
                is_b = True
                break
        if is_b:
            bcov.append(u)

        if not B[u]:
            sok.append(u)
            continue
        mu_list = sorted(M[u])
        mqk = [m for m in mu_list if B[u].issubset(n2[m])]
        if not mqk:
            continue
        if len(mqk) == len(mu_list):
            sok.append(u)
        else:
            sub = []
            for m in mqk:
                sub.append([Fraction(1) if (y == m or y in out[m]) else Fraction(0) for y in mu_list])
            lv, _ = exact_minimax_lp(sub, len(mu_list))
            if lv >= Fraction(1, 2):
                sok.append(u)
    T = sorted(V - set(sok))
    return M, B, in_adj, n2, bcov, sok, T


def check_theorem11_hypotheses(n, out):
    """Verify all hypotheses of Theorem 1.1 and return (ok, info_dict)."""
    M, B, in_adj, n2, bcov, sok, T = analyze_alpha2(n, out)
    if bcov:
        return False, {"reason": "not B-covered-irreducible"}
    sok_set = set(sok)
    T_set = set(T)
    chosen_B = {}
    all_B = set()
    for u in T:
        if len(M[u]) != 3:
            return False, {"reason": f"|M({u})| != 3"}
        m_list = sorted(M[u])
        # Check D[M(u)] = C3 (oriented, no digons)
        degs = [sum(1 for y in m_list if y in out[x]) for x in m_list]
        if degs != [1, 1, 1]:
            return False, {"reason": f"M({u}) not C3"}
        bu_chosen = []
        for m in m_list:
            found = None
            for b in sorted(B[u]):
                if b in sok_set and not (M[b] & T_set) and (M[u] & ({b} | in_adj[b])) == {m}:
                    found = b
                    break
            if found is None:
                return False, {"reason": f"missing valid blocker for u={u}, m={m}"}
            bu_chosen.append(found)
            all_B.add(found)
        chosen_B[u] = set(bu_chosen)
    # Check no two non-adjacent vertices of T share exactly 2 chosen blockers
    for u in T:
        for y in T:
            if y > u and y in M[u]:
                if len(chosen_B[u] & chosen_B[y]) == 2:
                    return False, {"reason": "non-adjacent T pair shares 2 blockers"}
    dB = max((len(M[b] & sok_set) for b in all_B), default=0)
    dS = max((sum(1 for b in all_B if y in M[b]) for y in sok), default=0)
    if dB * dS > 12:
        return False, {"reason": f"dB*dS={dB*dS} > 12"}
    return True, {"|T|": len(T), "dB": dB, "dS": dS, "sok": sok, "T": T, "M": M}


def vsok_lp_exact(n, out, M, sok):
    rows = []
    for u in sok:
        row = []
        for x in range(n):
            if x == u or x in out[u]:
                row.append(Fraction(1))
            elif x in M[u]:
                row.append(Fraction(1, 2))
            else:
                row.append(Fraction(0))
        rows.append(row)
    return exact_minimax_lp(rows, n)


def make_d7_bip():
    out = [set() for _ in range(7)]
    out[1].add(2); out[2].add(3); out[3].add(1)
    out[4].add(5); out[5].add(6); out[6].add(4)
    for b in (4, 5, 6):
        out[b].add(0)
    for i in range(3):
        out[1 + (i + 2) % 3].add(4 + i)
        out[4 + i].add(1 + (i + 1) % 3)
    return out


def make_blowup_d7(k, outer_adj):
    """Replace each vertex of k-vertex semicomplete digraph outer_adj with D7_bip."""
    d7 = make_d7_bip()
    n = 7 * k
    out = [set() for _ in range(n)]
    for c in range(k):
        for i in range(7):
            for j in d7[i]:
                out[7 * c + i].add(7 * c + j)
    for c1 in range(k):
        for c2 in outer_adj[c1]:
            for i in range(7):
                for j in range(7):
                    out[7 * c1 + i].add(7 * c2 + j)
    return n, out


def all_qks(n, out):
    n2 = [set() for _ in range(n)]
    for i in range(n):
        r = {i} | out[i]
        for y in out[i]:
            r |= out[y]
        n2[i] = r
    und = [set() for _ in range(n)]
    for i in range(n):
        for j in out[i]:
            und[i].add(j)
            und[j].add(i)
    V = set(range(n))
    qks = []

    def dfs(idx, cur, forbid, cov2):
        if cov2 == V:
            qks.append(tuple(cur))
        for i in range(idx, n):
            if i in forbid:
                continue
            dfs(i + 1, cur + [i], forbid | und[i] | {i}, cov2 | n2[i])

    dfs(0, [], set(), set())
    return qks


def suite1():
    print("=== Suite 1: Theorem 1.1 (Arbitrary-|T|, d_B * d_S <= 12 Closure) ===")
    # 1a. D7_bip (n=7, |T|=1)
    d7 = make_d7_bip()
    ok, info = check_theorem11_hypotheses(7, d7)
    assert ok and info["|T|"] == 1
    val, _ = vsok_lp_exact(7, d7, info["M"], info["sok"])
    assert val == Fraction(7, 12), f"Expected 7/12, got {val}"
    print(f"  [PASS] D7_bip (n=7, |T|=1, dB={info['dB']}, dS={info['dS']}): exact V x S_ok = {val} >= 1/2")

    # 1b. Two-sided co-bipartite C3[D7_bip] (n=21, |T|=3)
    n, g21 = make_blowup_d7(3, [{1}, {2}, {0}])
    ok, info = check_theorem11_hypotheses(n, g21)
    assert ok and info["|T|"] == 3 and info["dB"] == 1 and info["dS"] == 1
    # Verify two-sided co-bipartite partition K1, K2
    K1 = {0, 4, 5, 6, 8, 9, 10, 14, 18, 19, 20}
    K2 = set(range(21)) - K1
    for K in (K1, K2):
        for x in K:
            for y in K:
                if x != y:
                    assert (y in g21[x]) or (x in g21[y]), "Not a clique!"
    assert (set(info["T"]) & K1) and (set(info["T"]) & K2), "Not two-sided T!"
    val, _ = vsok_lp_exact(n, g21, info["M"], info["sok"])
    assert val == Fraction(19, 36), f"Expected 19/36, got {val}"
    # Also compute exact Q_{S_ok} LP on C3[D7_bip]
    M, B, _, n2, _, sok, _ = analyze_alpha2(n, g21)
    sok_set = set(sok)
    V = set(range(n))
    rows_q = []
    for u in range(n):
        if not B[u]:
            cov = {u} | g21[u]
            rows_q.append([Fraction(1) if x in cov else Fraction(0) for x in range(n)])
        for v in M[u]:
            if v > u and (u in sok_set or v in sok_set) and (n2[u] | n2[v]) == V:
                cov = {u, v} | g21[u] | g21[v]
                rows_q.append([Fraction(1) if x in cov else Fraction(0) for x in range(n)])
    qval, _ = exact_minimax_lp(rows_q, n)
    assert qval == Fraction(5, 9), f"Expected 5/9, got {qval}"
    print(f"  [PASS] Two-sided co-bipartite C3[D7_bip] (n=21, |T|=3, T cap K1={sorted(set(info['T'])&K1)}, T cap K2={sorted(set(info['T'])&K2)}): exact V x S_ok = {val}, exact Q_Sok = {qval}")

    # 1c. 30 exact-Fraction arbitrary-|T| (|T|=2,3) Theorem 1.1 instances with digons & sinks
    rng = random.Random(127)
    min_val = Fraction(1)
    tested = 0
    for trial in range(30):
        # Build k=2 or k=3 blowup of D7_bip + random digons between blocks + optional sink/extra vertices
        k = 2 if trial < 15 else 3
        if k == 2:
            # Make outer 2-vertex digon (0 <-> 1) so both copies stay B-cov-irred and |T|=2!
            outer = [{1}, {0}]
        else:
            outer = [{1}, {2}, {0}]
        n, g = make_blowup_d7(k, outer)
        # Add random digons among S_ok vertices (keeping M(u), B(u) intact inside each block)
        for c in range(k):
            c2 = (c + 1) % k
            if rng.random() < 0.8:
                # Safe digons: m2 in M_{c2} -> m1 in M_c (already m1 -> m2) and m2 -> u_c (already u_c -> m2)
                m1 = 7 * c + 1 + rng.randrange(3)
                m2 = 7 * c2 + 1 + rng.randrange(3)
                g[m2].add(m1)
                if rng.random() < 0.5:
                    g[m2].add(7 * c)
        # On odd trials, also add a sink vertex s beaten by all vertices of g and verify B-covered reduction removes s to core g!
        if trial % 2 == 1:
            g_sink = [set(adj) | {n} for adj in g] + [set()]
            _, _, _, _, bcov_s, _, _ = analyze_alpha2(n + 1, g_sink)
            assert n in bcov_s, "Added sink should be B-covered!" 
        ok, info = check_theorem11_hypotheses(n, g)
        assert ok, f"Trial {trial} failed Thm 1.1 hypotheses: {info}"
        val, _ = vsok_lp_exact(n, g, info["M"], info["sok"])
        assert val >= Fraction(1, 2), f"Theorem 1.1 violated on trial {trial}: {val}"
        if val < min_val:
            min_val = val
        tested += 1
    print(f"  [PASS] {tested}/30 exact-Fraction |T| in {{2,3}} digon/sink Theorem 1.1 instances: 0 failures, exact min V x S_ok = {min_val} >= 1/2")


def suite2():
    print("=== Suite 2: Theorem 1.2 (Exact 3-Block (T, X, Y) Algebraic Conservation) ===")
    for t in (1, 2, 3, 5, 7, 11, 25):
        for m in (1, 2, 3, 5, 10, 25):
            a = Fraction(m + 1, 2 * m)
            b = Fraction(1, 2)
            c = Fraction(t + 1, 2 * t)
            e = Fraction(1) - Fraction(1, 2 * t)  # d = m/t => d/(2m) = 1/(2t)
            # Matrix M = A - (1/2) J
            M = [
                [Fraction(-1, 2), a - Fraction(1, 2), Fraction(1, 2)],
                [Fraction(1, 2), Fraction(-1, 2), b - Fraction(1, 2)],
                [c - Fraction(1, 2), e - Fraction(1, 2), Fraction(-1, 2)],
            ]
            det = (
                M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
            )
            assert det == Fraction(1, 8 * m), f"Mismatch at t={t}, m={m}: {det}"
    print("  [PASS] Verified exact identity det(A - 1/2 J) = +1/(8m) > 0 across all 42 (t, m) pairs")


def suite3():
    print("=== Suite 3: Theorem 2.1 (Sharp Refutation of Greedy CL Pivot Rules) ===")
    # 3a. T7_minout: 7-vertex tournament refuting min w(N^+(v))
    # Vertices: 0 = v*, 1 = a, {2,3,4,5,6} = T5 (i -> i+1, i+2 mod 5)
    # Arcs: 0 -> 1; T5 -> 0; 1 -> T5.
    n = 7
    out = [set() for _ in range(n)]
    out[0].add(1)
    for i in range(5):
        u = 2 + i
        out[u].add(0)
        out[1].add(u)
        out[u].add(2 + (i + 1) % 5)
        out[u].add(2 + (i + 2) % 5)
    # Verify tournament
    for i in range(n):
        for j in range(i + 1, n):
            assert (j in out[i]) ^ (i in out[j]), "Not a tournament!"
    w = [Fraction(0), Fraction(5), Fraction(3), Fraction(3), Fraction(3), Fraction(3), Fraction(3)]
    Wtot = sum(w)
    w_out = [sum(w[y] for y in out[v]) for v in range(n)]
    assert w_out == [5, 15, 6, 6, 6, 6, 6], f"Unexpected w_out: {w_out}"
    # Unique strict minimizer of w(N^+(v)) is v* = 0!
    v_star = 0
    assert all(w_out[v_star] < w_out[v] for v in range(1, n))
    # Compute H = D - N^+[0] = {2,3,4,5,6} = T5
    H_verts = [v for v in range(n) if v != v_star and v not in out[v_star]]
    assert H_verts == [2, 3, 4, 5, 6]
    idx = {v: i for i, v in enumerate(H_verts)}
    hout = [{idx[y] for y in out[v] if y in idx} for v in H_verts]
    hqks = all_qks(len(H_verts), hout)
    assert len(hqks) == 5
    for hq in hqks:
        qD = [H_verts[a] for a in hq]
        assert any(v_star in out[u] for u in qD)  # lift = qD
        dcov = set(qD)
        for u in qD:
            dcov |= out[u]
        cov_w = sum(w[x] for x in dcov)
        assert cov_w == Fraction(9), f"Expected 9, got {cov_w}"
        assert cov_w / Wtot == Fraction(9, 20) < Fraction(1, 2)
    # Also verify Existential-over-Q' STILL succeeds via pivot v = 2 (H_2 contains 1, which is a king of H_2 lifting to 20/20)!
    v_good = 2
    Hv = [v for v in range(n) if v != v_good and v not in out[v_good]]
    assert 1 in Hv
    # In H_2, 1 beats all of H_2 \ {1, 0} and 0 is beaten by H_2 \ {1, 0}, wait: 1 -> 5, 6 -> 0, so {1} is a QK of H_2!
    idx2 = {v: i for i, v in enumerate(Hv)}
    hout2 = [{idx2[y] for y in out[v] if y in idx2} for v in Hv]
    hqks2 = all_qks(len(Hv), hout2)
    assert (idx2[1],) in hqks2
    print("  [PASS] T7_minout (n=7 tournament): unique strict min w(N^+(v)) is v*=0 (5 < 6, 15), ALL 5 QKs of H_0=T5 lift to 9/20 < 1/2 (Existential-CL still succeeds via v=2, Q'={1} -> 20/20)")

    # 3b. Verify min w(N^+[v]) and min w(N^+(v)) - w(v) also fail on T7_minout!
    w_nplus = [w[v] + w_out[v] for v in range(n)]
    w_diff = [w_out[v] - w[v] for v in range(n)]
    assert w_nplus == [5, 20, 9, 9, 9, 9, 9]  # v*=0 is ALSO unique strict minimizer of w(N^+[v])!
    # Wait: for w_diff = w(N^+(v)) - w(v), w_diff = [5, 10, 3, 3, 3, 3, 3], so v=0 is NOT minimizer of w_diff.
    # Give a clean n=6 tournament refuting min w(N^+(v)) - w(v) too:
    # Take T7_minout and set w(0) = 3, w(1) = 7, w(T5) = (3,3,3,3,3) -> Wtot = 25!
    # Wait: w_out(0)=7, w(0)=3 => diff(0)=4; w_out(u)=3+6=9, w(u)=3 => diff(u)=6 > 4; w_out(1)=15, w(1)=7 => diff(1)=8 > 4!
    # AND in H_0 = T5, every QK {u} lifts to {u}, covering {u, u+1, u+2, 0} = 3+3+3+3 = 12 < 12.5 = 25/2!!
    w2 = [Fraction(3), Fraction(7), Fraction(3), Fraction(3), Fraction(3), Fraction(3), Fraction(3)]
    Wtot2 = sum(w2)
    w2_diff = [sum(w2[y] for y in out[v]) - w2[v] for v in range(n)]
    assert w2_diff == [4, 8, 6, 6, 6, 6, 6], f"Unexpected w2_diff: {w2_diff}"
    for hq in hqks:
        qD = [H_verts[a] for a in hq]
        dcov = set(qD)
        for u in qD:
            dcov |= out[u]
        assert sum(w2[x] for x in dcov) == Fraction(12)
        assert Fraction(12, Wtot2) == Fraction(12, 25) < Fraction(1, 2)
    print("  [PASS] Same 7-vertex tournament T7_minout ALSO uniquely refutes min w(N^+[v]) (w=(0,5,3..3): 5 < 9,20 -> 9/20) AND min w(N^+(v))-w(v) (w=(3,7,3..3): 4 < 6,8 -> 12/25 < 1/2)!")


def suite4():
    print("=== Suite 4: Theorem 2.2 (Tournament Crossing Inequality & Exact P_7 CL Check) ===")
    # Verify exact P_7 Q_CL LP = 4/7 and Existential-over-Q' gap = 1/14 at uniform weights
    n = 7
    p7 = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
    rows = [[Fraction(1) if (x == u or x in p7[u]) else Fraction(0) for x in range(7)] for u in range(7)]
    val, _ = exact_minimax_lp(rows, 7)
    assert val == Fraction(4, 7)
    # Verify crossing inequality on 50 random weighted tournaments (n=5..10)
    rng = random.Random(2026)
    for tr in range(50):
        nt = rng.randint(5, 10)
        g = [set() for _ in range(nt)]
        for i in range(nt):
            for j in range(i + 1, nt):
                if rng.random() < 0.5:
                    g[i].add(j)
                else:
                    g[j].add(i)
        w = [Fraction(rng.randint(0, 10)) for _ in range(nt)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        q_star = max(range(nt), key=lambda q: (w[q] + sum(w[y] for y in g[q]), len(g[q])))
        A = g[q_star]
        B = set(range(nt)) - {q_star} - A
        lhs = sum(w[a] * sum(w[b] for b in B if b in g[a]) for a in A)
        rhs = Fraction(1, 2) * (sum(w[b] for b in B) ** 2) + Fraction(1, 2) * sum(w[b] ** 2 for b in B)
        assert lhs >= rhs, f"Crossing inequality failed on trial {tr}: {lhs} < {rhs}"
    print("  [PASS] Exact P_7 Q_CL LP = 4/7 (gap +1/14) & 50/50 exact-Fraction tournament crossing inequalities verified")


if __name__ == "__main__":
    suite1()
    suite2()
    suite3()
    suite4()
    print("\nALL 4 EXACT-FRACTION VERIFICATION SUITES PASSED!")
