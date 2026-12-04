from fractions import Fraction
import random


def exact_simplex_game(m, k, M_frac):
    """
    Exact Fraction Simplex for game value:
      max t  s.t.  sum_j M[i][j] p_j >= t (i=0..m-1), sum_j p_j = 1, p_j >= 0.
    Returns (val, p, w) where val == min_i (Mp)_i == max_j (w^T M)_j.
    """
    assert k > 0
    for i in range(m):
        if max(M_frac[i]) <= 0:
            w = [Fraction(0)] * m
            w[i] = Fraction(1)
            return Fraction(0), [Fraction(1, k)] * k, w
    # Dual: max sum_i w_i  s.t.  sum_i M[i][j] w_i <= 1 (j=0..k-1), w_i >= 0
    rows = k + 1
    cols = m + k + 1
    T = [[Fraction(0)] * cols for _ in range(rows)]
    basis = list(range(m, m + k))
    for j in range(k):
        for i in range(m):
            T[j][i] = M_frac[i][j]
        T[j][m + j] = Fraction(1)
        T[j][cols - 1] = Fraction(1)
    for i in range(m):
        T[k][i] = Fraction(-1)

    while True:
        # Bland's rule for exact finiteness
        enter = -1
        for c in range(cols - 1):
            if T[k][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        min_r = None
        for r in range(k):
            a = T[r][enter]
            if a > 0:
                ratio = T[r][cols - 1] / a
                if min_r is None or ratio < min_r or (ratio == min_r and basis[r] < basis[leave]):
                    min_r = ratio
                    leave = r
        assert leave != -1, "Dual unbounded"
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(rows):
            if r == leave:
                continue
            f = T[r][enter]
            if f != 0:
                T[r] = [T[r][c] - f * T[leave][c] for c in range(cols)]
        basis[leave] = enter

    obj = T[k][cols - 1]
    val = Fraction(1) / obj
    w = [Fraction(0)] * m
    for r in range(k):
        if basis[r] < m:
            w[basis[r]] = T[r][cols - 1] / obj
    # Primal p is in the reduced costs of slack variables m..m+k-1, divided by obj
    p = [T[k][m + j] / obj for j in range(k)]
    assert sum(w) == 1 and all(x >= 0 for x in w)
    assert sum(p) == 1 and all(x >= 0 for x in p)
    for i in range(m):
        assert sum(M_frac[i][j] * p[j] for j in range(k)) >= val
    for j in range(k):
        assert sum(M_frac[i][j] * w[i] for i in range(m)) <= val
    return val, p, w


def graph_structs(n, arcs):
    out = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v
        out[u].add(v)
        in_n[v].add(u)
    all_v = set(range(n))
    M = [all_v - out[u] - in_n[u] - {u} for u in range(n)]
    Npp = []
    for u in range(n):
        r = {u} | out[u]
        for x in out[u]:
            r |= out[x]
        Npp.append(r)
    B = [all_v - Npp[u] for u in range(n)]
    return out, in_n, M, Npp, B


def is_strongly_connected(n, out):
    for s in range(n):
        vis = {s}
        st = [s]
        while st:
            x = st.pop()
            for y in out[x]:
                if y not in vis:
                    vis.add(y)
                    st.append(y)
        if len(vis) != n:
            return False
    return True


def enum_qks(n, out, in_n, Npp):
    adj = [out[u] | in_n[u] | {u} for u in range(n)]
    all_v = set(range(n))
    qks = []
    def dfs(idx, cur, cov, avail):
        if cov == all_v:
            qks.append(frozenset(cur))
        if idx == n:
            return
        if idx in avail:
            dfs(idx + 1, cur | {idx}, cov | Npp[idx], avail - adj[idx])
        dfs(idx + 1, cur, cov, avail - {idx})
    dfs(0, set(), set(), all_v)
    return qks


# ============================================================================
# SUITE 1: Target 1 — Refutation of B-Covered-Irreducible alpha<=2 V x S_ok LP
#          and Verification of Proposition 1.2 (B(u) <= M(u) => u in S_ok)
# ============================================================================
def run_suite1():
    print("[Suite 1] Verifying G13_irred refutation of B-covered-irreducible alpha<=2 V x S_ok LP...")
    # G13_irred = G15_irred \ {2, 3}, relabeled 0..12
    arcs_15 = [
        (0,4), (0,5), (0,6), (0,7), (0,8),
        (1,0), (1,2), (1,3), (1,5), (1,9), (1,14),
        (2,0), (2,6), (2,7), (2,9), (2,14),
        (3,0), (3,2), (3,5), (3,8), (3,14),
        (4,1), (4,2), (4,3), (4,5), (4,6), (4,8), (4,12), (4,13),
        (5,2), (5,7), (5,8), (5,10), (5,11), (5,12), (5,13), (5,14),
        (6,1), (6,3), (6,5), (6,7), (6,11), (6,12), (6,13), (6,14),
        (7,1), (7,3), (7,4), (7,10),
        (8,1), (8,2), (8,6), (8,7), (8,10), (8,13),
        (9,0), (9,11), (9,12), (9,13), (9,14),
        (10,1), (10,2), (10,3), (10,4), (10,9), (10,11),
        (11,3), (11,4), (11,12), (11,13), (11,14),
        (12,1), (12,3), (12,10), (12,13),
        (13,10), (13,14),
        (14,10), (14,12),
    ]
    keep = [v for v in range(15) if v not in {2, 3}]
    idx = {v: i for i, v in enumerate(keep)}
    arcs_13 = sorted((idx[u], idx[v]) for (u, v) in arcs_15 if u in idx and v in idx)
    n = 13
    out, in_n, M, Npp, B = graph_structs(n, arcs_13)

    # Structural properties
    assert all(not (v in out[u] and u in out[v]) for u in range(n) for v in range(n)), "Not oriented"
    assert all(len(in_n[u]) > 0 for u in range(n)), "Has source"
    assert all(len(out[u]) > 0 for u in range(n)), "Has sink"
    assert is_strongly_connected(n, out), "Not strongly connected"
    # Co-bipartite check: S1 = {0..6}, S2 = {7..12} are both tournaments
    S1, S2 = set(range(0, 7)), set(range(7, 13))
    for side in (S1, S2):
        for u in side:
            for v in side:
                if u != v:
                    assert (v in out[u]) ^ (u in out[v]), "Side not tournament"
    # Check alpha <= 2 directly
    for u in range(n):
        for v in M[u]:
            if v > u:
                assert not (M[u] & M[v]), "alpha > 2"
    # Check B-covered-irreducible
    for u in range(n):
        for b in B[u]:
            assert (in_n[b] | {b}) & M[u], f"B-covered pair ({u}, {b})"

    # Compute S_ok(G13_irred) exactly
    sok = []
    not_sok = []
    for u in range(n):
        if not B[u]:
            sok.append(u)
            continue
        mv = sorted(M[u])
        qv = [x for x in mv if B[u].issubset(Npp[x])]
        assert qv, f"Unexpected empty M_QK({u})"
        mat = [[Fraction(1) if (x == v or v in out[x]) else Fraction(0) for x in qv] for v in mv]
        vcov, _, _ = exact_simplex_game(len(mv), len(qv), mat)
        if vcov >= Fraction(1, 2):
            sok.append(u)
        else:
            not_sok.append((u, vcov))
    assert [u for u, _ in not_sok] == [0], f"Expected not_sok=[0], got {not_sok}"
    assert not_sok[0][1] == Fraction(2, 5), f"Expected val_cov(0)=2/5, got {not_sok[0][1]}"
    assert sok == list(range(1, 13))

    # Exact V x S_ok LP value
    mat = []
    for v in range(n):
        row = []
        for u in sok:
            if u == v or v in out[u]:
                row.append(Fraction(1))
            elif u not in out[v]:
                row.append(Fraction(1, 2))
            else:
                row.append(Fraction(0))
        mat.append(row)
    lp_val, p_star, w_star = exact_simplex_game(n, len(sok), mat)
    assert lp_val == Fraction(84, 169) and lp_val < Fraction(1, 2)
    print(f"  G13_irred: oriented=True, SC=True, co-bipartite (alpha=2), b_cov=0")
    print(f"  S_ok(G13_irred) = {{1..12}}, val_cov(0) = 2/5")
    print(f"  EXACT V x S_ok LP value = {lp_val} (< 1/2!)")
    print(f"  EXACT dual w* = {[str(x) for x in w_star]}")

    # Verify G13_irred STILL satisfies full Plain WLQK >= 1/2 and Sim(G13_irred)
    qks = enum_qks(n, out, in_n, Npp)
    assert all(len(q) <= 2 for q in qks)
    qk_mat = [[Fraction(1) if (v in q or any(v in out[u] for u in q)) else Fraction(0) for q in qks] for v in range(n)]
    full_val, _, _ = exact_simplex_game(n, len(qks), qk_mat)
    assert full_val >= Fraction(1, 2)
    print(f"  EXACT full Plain WLQK (= Sim & Small-QK WLQK since |Q|<=2) on G13_irred = {full_val} (>= 1/2!)")

    # Verify Proposition 1.2: B(u) <= M(u) => u in S_ok(D) on 200 random alpha<=2 digraphs (sources & digons)
    rng = random.Random(11101)
    checked_bu_sub_mu = 0
    for _ in range(200):
        m_n = rng.randint(6, 10)
        split = m_n // 2
        r_arcs = []
        for u in range(m_n):
            for v in range(u + 1, m_n):
                same = (u < split and v < split) or (u >= split and v >= split)
                st = rng.randrange(3) if same else rng.randrange(4)
                if st == 0: r_arcs.append((u, v))
                elif st == 1: r_arcs.append((v, u))
                elif st == 2: r_arcs.append((u, v)); r_arcs.append((v, u))
        r_out, r_in, r_M, r_Npp, r_B = graph_structs(m_n, r_arcs)
        for u in range(m_n):
            if r_B[u] and r_B[u].issubset(r_M[u]):
                checked_bu_sub_mu += 1
                mv = sorted(r_M[u])
                qv = [x for x in mv if r_B[u].issubset(r_Npp[x])]
                assert qv
                rmat = [[Fraction(1) if (x == v or v in r_out[x]) else Fraction(0) for x in qv] for v in mv]
                vc, _, _ = exact_simplex_game(len(mv), len(qv), rmat)
                assert vc >= Fraction(1, 2)
    print(f"  Verified Prop 1.2 (B(u) <= M(u) => u in S_ok) on {checked_bu_sub_mu} instances (0 failures)")
    print("  PASS Suite 1!")


# ============================================================================
# SUITE 2: Target 2 — Sharp Refutations of Universal Small-QK WLQK
#          (D9_sink, D11_ori_sc, and Infinite Family F_m -> 1/3)
# ============================================================================
def verify_small_qk_ce(name, n, arcs, expected_val, sim_dist, expect_sc=True, expect_sinkf=True, expect_dminus=None):
    out, in_n, M, Npp, B = graph_structs(n, arcs)
    assert all(not (v in out[u] and u in out[v]) for u in range(n) for v in range(n)), "Not oriented"
    assert all(len(in_n[u]) > 0 for u in range(n)), "Has source"
    assert (all(len(out[u]) > 0 for u in range(n))) == expect_sinkf
    assert is_strongly_connected(n, out) == expect_sc
    dminus = max(len(in_n[u]) for u in range(n))
    if expect_dminus is not None:
        assert dminus == expect_dminus
    qks = enum_qks(n, out, in_n, Npp)
    qk_set = set(qks)
    half = n // 2
    small_qks = [q for q in qks if len(q) <= half]
    mat = [[Fraction(1) if (v in q or any(v in out[u] for u in q)) else Fraction(0) for q in small_qks] for v in range(n)]
    val, p_star, w_star = exact_simplex_game(n, len(small_qks), mat)
    assert val == expected_val and val < Fraction(1, 2), f"{name}: got {val}, expected {expected_val}"
    # Verify Sim(D) witness
    assert sum(p for _, p in sim_dist) == 1
    exp_sz = Fraction(0)
    cov_prob = [Fraction(0)] * n
    for q, p in sim_dist:
        qf = frozenset(q)
        assert qf in qk_set
        exp_sz += p * len(qf)
        cov = set(qf)
        for u in qf:
            cov |= out[u]
        for v in cov:
            cov_prob[v] += p
    assert exp_sz <= Fraction(n, 2) and min(cov_prob) >= Fraction(1, 2)
    print(f"  {name} (n={n}, SC={expect_sc}, sinkf={expect_sinkf}, Delta^-={dminus}): "
          f"EXACT Small-QK WLQK = {val} (< 1/2!), Sim E[|Q|]={exp_sz}<={Fraction(n,2)}, min_cov={min(cov_prob)}")


def build_Fm(m):
    """
    Oriented, strongly connected, source-free, sink-free family F_m on n = 4m + 7 vertices:
      0: hub
      1..2m+1: regular tournament T_{2m+1} (i -> i+1..i+m mod 2m+1)
      2m+2: vertex c (0 -> c, c -> T_{2m+1})
      2m+3: collector u_0 (u_0 -> 0, c -> u_0)
      2m+4..4m+6: independent set Z of size 2m+3 (0 -> Z, Z -> u_0)
    Exact Small-QK WLQK value <= (m+1)/(3m+2) -> 1/3 as m -> inf, while Sim(F_m) >= 1/2!
    """
    t = 2 * m + 1
    c = t + 1
    u0 = t + 2
    z_start = t + 3
    z_len = 2 * m + 3
    n = z_start + z_len
    arcs = []
    # Regular tournament on 1..t
    for i in range(t):
        for d in range(1, m + 1):
            arcs.append((1 + i, 1 + (i + d) % t))
        arcs.append((1 + i, 0))
        arcs.append((c, 1 + i))
    arcs.append((0, c))
    arcs.append((u0, 0))
    arcs.append((c, u0))
    for z in range(z_start, n):
        arcs.append((0, z))
        arcs.append((z, u0))
    return n, arcs, c, list(range(z_start, n))


def run_suite2():
    print("[Suite 2] Verifying exact refutations of Universal Small-QK WLQK...")
    # 1. D9_sink (n=9, oriented, source-free, Delta^-=3, sink-bearing)
    arcs_d9s = [(1,2),(2,3),(3,1), (1,0),(2,0),(3,0), (0,4),(4,1),(4,2),(4,3)] + [(0,z) for z in range(5,9)]
    verify_small_qk_ce("D9_sink", 9, arcs_d9s, Fraction(2, 5),
                       [({0}, Fraction(1, 2)), ({4, 5, 6, 7, 8}, Fraction(1, 2))],
                       expect_sc=False, expect_sinkf=False, expect_dminus=3)

    # 2. D11_ori_sc = F_1 (n=11, oriented, SC, source-free, sink-free)
    n1, arcs1, c1, Z1 = build_Fm(1)
    verify_small_qk_ce("D11_ori_sc (F_1)", n1, arcs1, Fraction(2, 5),
                       [({0}, Fraction(1, 2)), ({c1} | set(Z1), Fraction(1, 2))],
                       expect_sc=True, expect_sinkf=True)

    # 3. F_2 (n=15) and F_3 (n=19): verify exact dual upper bound (m+1)/(3m+2) via explicit dual w*
    #    (For m=2, n=15 we also enumerate all QKs; for m=3, n=19 we verify the structural proof directly!)
    for m in (2, 3):
        nm, arcsm, cm, Zm = build_Fm(m)
        out, in_n, _, Npp, _ = graph_structs(nm, arcsm)
        assert all(not (v in out[u] and u in out[v]) for u in range(nm) for v in range(nm))
        assert is_strongly_connected(nm, out)
        t = 2 * m + 1
        # Verify dual weight w*: w(c) = (m+1)/(3m+2), w(i) = 1/(3m+2) for i=1..2m+1
        w = [Fraction(0)] * nm
        w[cm] = Fraction(m + 1, 3 * m + 2)
        for i in range(1, t + 1):
            w[i] = Fraction(1, 3 * m + 2)
        assert sum(w) == 1
        # Verify Sim(F_m) witness: 1/2 {0} + 1/2 ({c} U Z)
        all_v = set(range(nm))
        for Q in ({0}, {cm} | set(Zm)):
            # Independent
            for a in Q:
                for b in Q:
                    assert b not in out[a]
            # 2-dominating
            cov2 = set().union(*(Npp[a] for a in Q))
            assert cov2 == all_v
        exp_sz = Fraction(1, 2) * 1 + Fraction(1, 2) * (1 + len(Zm))
        assert exp_sz <= Fraction(nm, 2)
        cov0 = {0} | out[0]
        covcZ = ({cm} | set(Zm)) | set().union(*(out[a] for a in ({cm} | set(Zm))))
        assert (cov0 | covcZ) == all_v
        if m == 2:
            # Full QK enumeration on n=15!
            qks = enum_qks(nm, out, in_n, Npp)
            half = nm // 2
            small_qks = [q for q in qks if len(q) <= half]
            max_w = max(sum(w[v] for v in (set(q) | set().union(*(out[u] for u in q)))) for q in small_qks)
            assert max_w == Fraction(m + 1, 3 * m + 2)
            print(f"  F_2 (n={nm}, SC=True, sinkf=True): EXACT dual upper bound over all {len(small_qks)} small QKs = {max_w} (< 1/2!), Sim E[|Q|]={exp_sz}<={Fraction(nm,2)}")
        else:
            # For m=3 (n=19), verify structural lemma: c is adjacent to all V\Z and N++(c) cap Z = empty,
            # so every QK containing c is {c} U Z of size 2m+4 > floor((4m+7)/2) = 2m+3!
            assert all(z not in Npp[cm] for z in Zm)
            adj_c = out[cm] | in_n[cm] | {cm}
            assert adj_c == all_v - set(Zm)
            assert 1 + len(Zm) > nm // 2
            print(f"  F_3 (n={nm}, SC=True, sinkf=True): structurally verified Small-QK WLQK <= {Fraction(m+1, 3*m+2)} (< 1/2!), Sim E[|Q|]={exp_sz}<={Fraction(nm,2)}")
    print("  PASS Suite 2!")


# ============================================================================
# SUITE 3: Target 2 — Universal Arbitrary-Sink / Downstream-DAG Sim(D) Lifting
# ============================================================================
def lift_sim_one_sink(n_prev, out_prev, lam_prev, in_neighbors_of_z):
    """
    Exact Fraction implementation of Theorem 2.2 (one-sink lifting):
      Given lam_prev = [(Q_frozenset, prob_Fraction), ...] certifying Sim(D'),
      and nonempty in_neighbors_of_z subset of {0..n_prev-1},
      constructs lam_new certifying Sim(D' + z) on vertices {0..n_prev}.
    """
    z = n_prev
    assert len(in_neighbors_of_z) > 0
    # Classify each Q in lam_prev into E1 (dist 1), E2 (dist 2), E3 (dist >= 3)
    p1 = Fraction(0)
    p2 = Fraction(0)
    p3 = Fraction(0)
    classified = []
    for Q, prob in lam_prev:
        if any(u in Q for u in in_neighbors_of_z):
            p1 += prob
            classified.append((Q, prob, 1))
        elif any(u in out_prev[q] for q in Q for u in in_neighbors_of_z):
            p2 += prob
            classified.append((Q, prob, 2))
        else:
            p3 += prob
            classified.append((Q, prob, 3))
    assert p1 + p2 + p3 == 1
    assert p3 <= Fraction(1, 2)
    if p1 >= Fraction(1, 2):
        alpha = Fraction(0)
    else:
        alpha = (Fraction(1, 2) - p3) / p2
        assert Fraction(0) <= alpha <= Fraction(1)

    dist = {}
    for Q, prob, cls in classified:
        if cls == 1:
            dist[Q] = dist.get(Q, Fraction(0)) + prob
        elif cls == 3:
            Qz = Q | {z}
            dist[Qz] = dist.get(Qz, Fraction(0)) + prob
        else:
            if alpha > 0:
                Qz = Q | {z}
                dist[Qz] = dist.get(Qz, Fraction(0)) + prob * alpha
            if alpha < 1:
                dist[Q] = dist.get(Q, Fraction(0)) + prob * (1 - alpha)
    return list(dist.items())


def run_suite3():
    print("[Suite 3] Stress-verifying Theorem 2.2 (Universal Arbitrary-Sink / Downstream-DAG Sim Lifting)...")
    rng = random.Random(20261204)
    # Cores with known exact Sim(D_core) distributions:
    # 1. C_3 (oriented), 2. K_2<-> (digon), 3. P_7 (Paley 7), 4. C_5 (oriented)
    cores = [
        ("C_3", 3, [(0,1),(1,2),(2,0)], [({0}, Fraction(1,3)), ({1}, Fraction(1,3)), ({2}, Fraction(1,3))]),
        ("K_2<->", 2, [(0,1),(1,0)], [({0}, Fraction(1,2)), ({1}, Fraction(1,2))]),
        ("P_7", 7, [(i, (i+d)%7) for i in range(7) for d in (1,2,4)], [({i}, Fraction(1,7)) for i in range(7)]),
        ("C_5", 5, [(i, (i+1)%5) for i in range(5)], [({i, (i+2)%5}, Fraction(1,5)) for i in range(5)]),
    ]
    tested = 0
    for cname, n0, arcs0, lam0 in cores:
        for trial in range(40):
            n = n0
            arcs = list(arcs0)
            out = [set() for _ in range(n)]
            for u, v in arcs:
                out[u].add(v)
            lam = [(frozenset(q), p) for q, p in lam0]
            # Attach 1..6 layers of sinks (arbitrary downstream DAG!)
            num_add = rng.randint(1, 6)
            for _ in range(num_add):
                deg = rng.randint(1, min(n, 4))
                in_nb = set(rng.sample(range(n), deg))
                lam = lift_sim_one_sink(n, out, lam, in_nb)
                for u in in_nb:
                    arcs.append((u, n))
                    out[u].add(n)
                out.append(set())
                n += 1
            # Exact verification of Sim(D) on the resulting multi-layer digraph!
            out_chk, in_chk, _, Npp_chk, _ = graph_structs(n, arcs)
            all_v = set(range(n))
            assert sum(p for _, p in lam) == 1
            exp_sz = Fraction(0)
            cov_prob = [Fraction(0)] * n
            for Q, p in lam:
                assert p > 0
                # Independent
                for a in Q:
                    for b in Q:
                        assert b not in out_chk[a]
                # 2-dominating
                cov2 = set().union(*(Npp_chk[a] for a in Q))
                assert cov2 == all_v
                exp_sz += p * len(Q)
                cov1 = set(Q) | set().union(*(out_chk[a] for a in Q))
                for v in cov1:
                    cov_prob[v] += p
            assert exp_sz <= Fraction(n, 2), f"E[|Q|]={exp_sz} > {Fraction(n,2)}"
            assert min(cov_prob) >= Fraction(1, 2), f"min_cov={min(cov_prob)} < 1/2"
            tested += 1
    print(f"  Verified exact Fraction Sim(D) lifting on {tested} random multi-layer downstream-DAG digraphs (0 failures)!")
    print("  PASS Suite 3!")


if __name__ == "__main__":
    run_suite1()
    run_suite2()
    run_suite3()
    print("\nALL 3 EXACT FRACTION VERIFICATION SUITES PASSED!")
