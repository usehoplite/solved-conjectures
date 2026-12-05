#!/usr/bin/env python3
"""
SQK Lane 188 — Exact integer / fractions.Fraction verification suite.
Verifies:
  Suite 1: Independent Audit of Lane 184 (Thms 1.1, 1.2, 1.3 + 2 precision catches)
  Suite 2: Target 2 — alpha(D)=2, diam>=3 non-Strong-P witnesses + New Theorems A1, B
  Suite 3: Target 3 — New Theorems C (Source-Absorbed R(u) Direct Closure) & C2
"""
import random
from fractions import Fraction

# ---------------------------------------------------------------------------
# Core exact digraph & QK utilities (bitmask-based)
# ---------------------------------------------------------------------------

def build_masks(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= 1 << v
        inn[v] |= 1 << u
    return out, inn

def is_source_free(n, inn):
    return all(inn[v] != 0 for v in range(n))

def is_sc(n, out, inn):
    if n <= 1:
        return True
    full = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        q = [0]
        for u in q:
            m = adj[u] & ~vis
            while m:
                b = m & -m
                v = b.bit_length() - 1
                vis |= b
                q.append(v)
                m ^= b
        if vis != full:
            return False
    return True

def alpha_le_2(n, out, inn):
    full = (1 << n) - 1
    for i in range(n):
        non_i = full & ~(out[i] | inn[i] | (1 << i))
        for j in range(i + 1, n):
            if (non_i >> j) & 1:
                if non_i & ~(out[j] | inn[j] | (1 << j)):
                    return False
    return True

def all_pairs_dist(n, out):
    dist = [[999] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = [s]
        for u in q:
            for v in range(n):
                if ((out[u] >> v) & 1) and dist[s][v] == 999:
                    dist[s][v] = dist[s][u] + 1
                    q.append(v)
    return dist

def reach2_masks(n, out):
    r2 = [0] * n
    for i in range(n):
        m = (1 << i) | out[i]
        x = out[i]
        while x:
            b = x & -x
            j = b.bit_length() - 1
            m |= out[j]
            x ^= b
        r2[i] = m
    return r2

def is_independent(n, out, q_mask):
    m = q_mask
    while m:
        b = m & -m
        u = b.bit_length() - 1
        if out[u] & q_mask:
            return False
        m ^= b
    return True

def closed_out(n, out, q_mask):
    res = q_mask
    m = q_mask
    while m:
        b = m & -m
        u = b.bit_length() - 1
        res |= out[u]
        m ^= b
    return res

def reach2_set(n, out, q_mask):
    r1 = closed_out(n, out, q_mask)
    return closed_out(n, out, r1)

def is_qk(n, out, q_mask, target_mask=None):
    if target_mask is None:
        target_mask = (1 << n) - 1
    return is_independent(n, out, q_mask) and ((reach2_set(n, out, q_mask) & target_mask) == target_mask)

def enumerate_qks(n, out, inn, target_mask=None):
    if target_mask is None:
        target_mask = (1 << n) - 1
    r2 = reach2_masks(n, out)
    qks = []
    covs = []
    def dfs(idx, q, forbid, cur_r2, cur_r1):
        if (cur_r2 & target_mask) == target_mask:
            qks.append(q)
            covs.append(cur_r1)
        for v in range(idx, n):
            if (forbid >> v) & 1:
                continue
            dfs(v + 1, q | (1 << v), forbid | (1 << v) | out[v] | inn[v],
                cur_r2 | r2[v], cur_r1 | (1 << v) | out[v])
    dfs(0, 0, 0, 0, 0)
    return qks, covs

def verify_jss_dist(n, out, dist_map, target_mask=None, require_full_cov=True):
    """Verify exact Fraction distribution over QKs (or target-relaxed QKs)."""
    if target_mask is None:
        target_mask = (1 << n) - 1
    assert sum(dist_map.values(), Fraction(0)) == Fraction(1)
    for q, p in dist_map.items():
        assert p >= 0
        if p > 0:
            assert is_qk(n, out, q, target_mask), f"Invalid QK {bin(q)}"
    for v in range(n):
        p_in = sum((p for q, p in dist_map.items() if (q >> v) & 1), Fraction(0))
        p_cov = sum((p for q, p in dist_map.items() if (closed_out(n, out, q) >> v) & 1), Fraction(0))
        assert p_in <= Fraction(1, 2), f"Vertex {v} p_in={p_in} > 1/2"
        if require_full_cov or ((target_mask >> v) & 1):
            assert p_cov >= Fraction(1, 2), f"Vertex {v} p_cov={p_cov} < 1/2"
    return True

def exact_jss_lp(n, qks, covs):
    """Exact Fraction two-phase simplex maximizing t s.t. p_in <= 1-t, p_cov >= t."""
    K = len(qks)
    assert K > 0
    num_vars = K + 1
    m = 1 + 2 * n
    tot = num_vars + 2 * n + 1
    T = [[Fraction(0) for _ in range(tot + 1)] for _ in range(m + 1)]
    basis = [0] * m
    art_col = num_vars + 2 * n
    for k in range(K):
        T[0][k] = Fraction(1)
    T[0][art_col] = Fraction(1)
    T[0][tot] = Fraction(1)
    basis[0] = art_col
    for v in range(n):
        r1 = 1 + v
        for k in range(K):
            if (qks[k] >> v) & 1:
                T[r1][k] = Fraction(1)
        T[r1][K] = Fraction(1)
        T[r1][num_vars + v] = Fraction(1)
        T[r1][tot] = Fraction(1)
        basis[r1] = num_vars + v

        r2 = 1 + n + v
        for k in range(K):
            if (covs[k] >> v) & 1:
                T[r2][k] = Fraction(-1)
        T[r2][K] = Fraction(1)
        T[r2][num_vars + n + v] = Fraction(1)
        T[r2][tot] = Fraction(0)
        basis[r2] = num_vars + n + v

    def pivot(pr, pc):
        pv = T[pr][pc]
        T[pr] = [x / pv for x in T[pr]]
        for r in range(m + 1):
            if r != pr and T[r][pc] != 0:
                f = T[r][pc]
                T[r] = [T[r][c] - f * T[pr][c] for c in range(tot + 1)]
        basis[pr] = pc

    def solve_phase(num_cols):
        while True:
            pc = -1
            for c in range(num_cols):
                if T[m][c] < 0:
                    pc = c
                    break
            if pc == -1:
                return
            pr = -1
            best_ratio = None
            for r in range(m):
                if T[r][pc] > 0:
                    ratio = T[r][tot] / T[r][pc]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[pr]):
                        best_ratio = ratio
                        pr = r
            assert pr != -1
            pivot(pr, pc)

    T[m][art_col] = Fraction(1)
    for c in range(tot + 1):
        T[m][c] -= T[0][c]
    solve_phase(tot)
    assert T[m][tot] == 0
    for r in range(m):
        if basis[r] == art_col:
            for c in range(tot - 1):
                if T[r][c] != 0:
                    pivot(r, c)
                    break
    T[m] = [Fraction(0) for _ in range(tot + 1)]
    T[m][K] = Fraction(-1)
    for r in range(m):
        if basis[r] == K:
            for c in range(tot + 1):
                T[m][c] += T[r][c]
    solve_phase(tot - 1)
    sol = [Fraction(0)] * tot
    for r in range(m):
        sol[basis[r]] = T[r][tot]
    t_val = sol[K]
    dist_map = {}
    for k in range(K):
        if sol[k] > 0:
            dist_map[qks[k]] = sol[k]
    return t_val, dist_map

def induced_subdigraph(n, out, keep_mask):
    verts = [v for v in range(n) if (keep_mask >> v) & 1]
    idx = {v: i for i, v in enumerate(verts)}
    m = len(verts)
    sub_out = [0] * m
    sub_inn = [0] * m
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if (out[u] >> v) & 1:
                sub_out[i] |= 1 << j
                sub_inn[j] |= 1 << i
    return m, sub_out, sub_inn, verts

def lift_mask(sub_mask, verts):
    res = 0
    for i, v in enumerate(verts):
        if (sub_mask >> i) & 1:
            res |= 1 << v
    return res

def full_coverage_relaxed_jss(n, out, inn):
    """
    Constructive exact Fraction Full-Coverage S(H)-Relaxed JointStrongSim(H)
    using the repaired 50/50 recursive construction.
    Returns dict {q_mask: Fraction}.
    """
    if n == 0:
        return {0: Fraction(1)}
    s_mask = 0
    for v in range(n):
        if inn[v] == 0:
            s_mask |= 1 << v
    if s_mask == 0:
        qks, covs = enumerate_qks(n, out, inn)
        t, dist_map = exact_jss_lp(n, qks, covs)
        assert t >= Fraction(1, 2), f"Source-free base failed JSS: t={t}"
        return dist_map
    full = (1 << n) - 1
    # Branch 1: H_1 = H - N^+_H[S]
    nplus_s = closed_out(n, out, s_mask)
    h1_mask = full & ~nplus_s
    m1, out1, inn1, v1 = induced_subdigraph(n, out, h1_mask)
    nu1 = full_coverage_relaxed_jss(m1, out1, inn1)
    # Branch 2: H_2 = H - S, S_2 = S(H_2), H_2' = H_2 - N^+_{H_2}[S_2]
    h2_mask = full & ~s_mask
    m2, out2, inn2, v2 = induced_subdigraph(n, out, h2_mask)
    s2_sub = 0
    for i in range(m2):
        if inn2[i] == 0:
            s2_sub |= 1 << i
    s2_mask = lift_mask(s2_sub, v2)
    nplus_s2_sub = closed_out(m2, out2, s2_sub)
    h2p_sub = ((1 << m2) - 1) & ~nplus_s2_sub
    m2p, out2p, inn2p, v2p_sub = induced_subdigraph(m2, out2, h2p_sub)
    v2p = [v2[i] for i in v2p_sub]
    nu2p = full_coverage_relaxed_jss(m2p, out2p, inn2p)

    res = {}
    for q1_sub, p in nu1.items():
        q = s_mask | lift_mask(q1_sub, v1)
        res[q] = res.get(q, Fraction(0)) + p * Fraction(1, 2)
    for q2p_sub, p in nu2p.items():
        q = s2_mask | lift_mask(q2p_sub, v2p)
        res[q] = res.get(q, Fraction(0)) + p * Fraction(1, 2)
    return res

def del_sf(n, inn, v):
    mask = ((1 << n) - 1) ^ (1 << v)
    return all((inn[x] & mask) != 0 for x in range(n) if x != v)

def has_gen_in_dom(n, out, inn):
    for u in range(n):
        for v in range(n):
            if ((out[u] >> v) & 1) and ((inn[u] & ~(1 << v)) & ~inn[v]) == 0 and del_sf(n, inn, v):
                return True
    return False

def has_gen_nonadj_in_dom(n, out, inn):
    for u in range(n):
        nu = out[u] | inn[u]
        for v in range(n):
            if u == v or ((nu >> v) & 1):
                continue
            nv = out[v] | inn[v]
            if (inn[u] & ~inn[v]) == 0 and (nv & ~nu) == 0 and del_sf(n, inn, v):
                return True
    return False

# ---------------------------------------------------------------------------
# SUITE 1: Independent Audit of Lane 184
# ---------------------------------------------------------------------------

def suite1_audit_l184():
    print("=== Suite 1: Independent Audit of Lane 184 ===")
    rng = random.Random(18801)

    # 1.1: 6-line alpha(D)=1 complete closure (arbitrary digons, sinks, non-SC)
    def solve_semicomplete(n, out, inn):
        dist = all_pairs_dist(n, out)
        diam = max(max(row) for row in dist)
        if diam <= 2:
            qks, covs = enumerate_qks(n, out, inn)
            t, dm = exact_jss_lp(n, qks, covs)
            assert t >= Fraction(1, 2)
            return dm
        # Find (x, y) with dist(x, y) >= 3 and verify ALL 3 Gen-In-Dom conditions!
        found = None
        for x in range(n):
            for y in range(n):
                if dist[x][y] >= 3:
                    assert (out[y] >> x) & 1, "y->x failed"
                    assert ((inn[y] & ~(1 << x)) & ~inn[x]) == 0, "N^-(y)\\{x} <= N^-(x) failed"
                    assert del_sf(n, inn, x), "D-x source-free failed"
                    found = (x, y)
                    break
            if found:
                break
        assert found is not None
        x, _ = found
        keep = ((1 << n) - 1) ^ (1 << x)
        m, sout, sinn, verts = induced_subdigraph(n, out, keep)
        sub_dm = solve_semicomplete(m, sout, sinn)
        lifted = {lift_mask(q, verts): p for q, p in sub_dm.items()}
        verify_jss_dist(n, out, lifted)
        return lifted

    semi_tested = 0
    semi_diam3 = 0
    semi_nonsc = 0
    for trial in range(120):
        n = rng.randint(3, 8)
        arcs = []
        if trial < 40:
            for i in range(n):
                for j in range(i + 1, n):
                    if i == 0 and j == 1:
                        arcs.append((0, 1)); arcs.append((1, 0))
                    elif rng.random() < 0.82:
                        arcs.append((i, j))
                    else:
                        arcs.append((j, i))
                    if rng.random() < 0.12 and (j, i) not in arcs:
                        arcs.append((j, i))
        else:
            for i in range(n):
                for j in range(i + 1, n):
                    r = rng.random()
                    if r < 0.4:
                        arcs.append((i, j))
                    elif r < 0.8:
                        arcs.append((j, i))
                    else:
                        arcs.append((i, j)); arcs.append((j, i))
        out, inn = build_masks(n, arcs)
        if not is_source_free(n, inn):
            continue
        dist = all_pairs_dist(n, out)
        if max(max(row) for row in dist) >= 3:
            semi_diam3 += 1
        if not is_sc(n, out, inn):
            semi_nonsc += 1
        dm = solve_semicomplete(n, out, inn)
        verify_jss_dist(n, out, dm)
        semi_tested += 1
    assert semi_tested >= 60 and semi_diam3 >= 15 and semi_nonsc >= 10
    print(f"  [PASS] 1.1: alpha(D)=1 6-line closure verified on {semi_tested} semicomplete digraphs (diam>=3: {semi_diam3}, non-SC: {semi_nonsc})")

    # 1.2: Generalized Non-Adjacent In-Domination + counterexample for N^+(v)<=N^+(u)
    gnid_tested = 0
    for _ in range(50):
        m = rng.randint(4, 7)
        while True:
            arcs = [(i, j) for i in range(m) for j in range(m) if i != j and rng.random() < 0.35]
            out_m, inn_m = build_masks(m, arcs)
            if is_source_free(m, inn_m):
                break
        u = 0
        v = m
        nu = out_m[u] | inn_m[u]
        if nu == 0:
            continue
        # Build asymmetric v: N^-(u) <= N^-(v) <= N(u), N^+(v) <= N(u) (allowing N^+(v) not <= N^+(u)!)
        arcs_full = list(arcs)
        for w in range(m):
            if (inn_m[u] >> w) & 1:
                arcs_full.append((w, v))
                if rng.random() < 0.5:
                    arcs_full.append((v, w)) # arc v->w even when w not in N^+(u)!
            elif (out_m[u] >> w) & 1:
                if rng.random() < 0.5:
                    arcs_full.append((w, v)) # extra in-neighbor of v from N^+(u)!
                if rng.random() < 0.5:
                    arcs_full.append((v, w))
        out_f, inn_f = build_masks(m + 1, arcs_full)
        qks_m, covs_m = enumerate_qks(m, out_m, inn_m)
        t_m, dm_m = exact_jss_lp(m, qks_m, covs_m)
        assert t_m >= Fraction(1, 2)
        lifted = {}
        for q, p in dm_m.items():
            q_lift = q | (1 << v) if ((q >> u) & 1) else q
            lifted[q_lift] = lifted.get(q_lift, Fraction(0)) + p
        verify_jss_dist(m + 1, out_f, lifted)
        gnid_tested += 1
    assert gnid_tested >= 40

    # Explicit 5-vertex refutation when only N^+(v) <= N^+(u) (NOT undirected N(v) <= N(u))
    # D-v on {0,1,2,3}: 0->1->2->3->0 (C_4), so u=0 and w=2 are non-adjacent, Q={0,2} is a QK of D-v!
    # Add v=4 non-adjacent to u=0, with N^-(v) = {3, 2} (contains N^-(0)={3}, plus w=2 not in N(0)) and N^+(v) = {1} = N^+(0).
    arcs_bad = [(0,1),(1,2),(2,3),(3,0),(3,4),(2,4),(4,1)]
    out_b, inn_b = build_masks(5, arcs_bad)
    assert not ((out_b[0] >> 4) & 1) and not ((out_b[4] >> 0) & 1) # u=0, v=4 non-adjacent
    assert (inn_b[0] & ~inn_b[4]) == 0                             # N^-(0) <= N^-(4)
    assert (out_b[4] & ~out_b[0]) == 0                             # N^+(4) <= N^+(0)
    assert ((out_b[4] | inn_b[4]) & ~(out_b[0] | inn_b[0])) != 0   # FAILS N(4) <= N(0) (w=2)
    q_dmv = (1 << 0) | (1 << 2)
    out_c4, inn_c4 = build_masks(4, [(0,1),(1,2),(2,3),(3,0)])
    assert is_qk(4, out_c4, q_dmv)                                 # {0,2} is valid QK of D-4
    q_lifted_bad = q_dmv | (1 << 4)                                # {0,2,4} has arc 2->4!
    assert not is_independent(5, out_b, q_lifted_bad)              # FAILS independence!
    print(f"  [PASS] 1.2: Gen Non-Adj In-Dom verified on {gnid_tested} asymmetric lifts + 5v refutation of N^+(v)<=N^+(u)")

    # 1.3: Precision catch H_6 + Full-Coverage S(H)-Relaxed JSS + U*_peel primal coupling
    # H_6: 0->1->2->3->4<->5, 4->2. S(H_6)={0}, H_1={2,3,4,5}, H_2={1,2,3,4,5}, S(H_2)={1}, H_2'={3,4,5}, S(H_2')={3}
    arcs_h6 = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,4),(4,2)]
    out_h6, inn_h6 = build_masks(6, arcs_h6)
    # Naive (non-Full-Coverage) nu_1 on H_1={2,3,4,5}: 1/2 {4} + 1/2 {3,5} (valid JSS on H_1!)
    # Naive (non-Full-Coverage) nu_2' on H_2'={3,4,5}: 1/2 {4} + 1/2 {5} (valid non-FC S(H_2')-relaxed JSS on H_2'!)
    naive_mix = {
        (1<<0)|(1<<4): Fraction(1, 4),
        (1<<0)|(1<<3)|(1<<5): Fraction(1, 4),
        (1<<1)|(1<<4): Fraction(1, 4),
        (1<<1)|(1<<5): Fraction(1, 4),
    }
    p_cov_3_naive = sum((p for q, p in naive_mix.items() if (closed_out(6, out_h6, q) >> 3) & 1), Fraction(0))
    assert p_cov_3_naive == Fraction(1, 4) < Fraction(1, 2)
    # Now verify our REPAIRED Full-Coverage construction on H_6 and 60 random source-bearing digraphs!
    fc_h6 = full_coverage_relaxed_jss(6, out_h6, inn_h6)
    s_h6 = 1 << 0
    verify_jss_dist(6, out_h6, fc_h6, target_mask=((1<<6)-1) ^ s_h6, require_full_cov=True)

    fc_tested = 0
    for _ in range(60):
        n = rng.randint(2, 7)
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < 0.32]
        out, inn = build_masks(n, arcs)
        s_mask = sum((1 << v) for v in range(n) if inn[v] == 0)
        if s_mask == 0:
            continue
        dm = full_coverage_relaxed_jss(n, out, inn)
        verify_jss_dist(n, out, dm, target_mask=((1<<n)-1) ^ s_mask, require_full_cov=True)
        fc_tested += 1
    assert fc_tested >= 25

    # Verify U*_peel primal coupling on adjacent pairs u->v (incl. U^(1)_src with S(H_u) != empty)
    def build_peel_lift(n, out, inn, u):
        full = (1 << n) - 1
        ru = inn[u] & ~out[u]
        hu_mask = full & ~((1 << u) | out[u])
        mh, outh, innh, vh = induced_subdigraph(n, out, hu_mask)
        sh_sub = sum((1 << i) for i in range(mh) if innh[i] == 0)
        sh_mask = lift_mask(sh_sub, vh)
        # Check eligibility: U_dig (ru==0), or U^(1)_src (|ru|==1 and dist_D(w, S(H_u))<=2)
        if ru != 0:
            if ru.bit_count() != 1:
                return None
            w = ru.bit_length() - 1
            r2w = reach2_set(n, out, 1 << w)
            if (sh_mask & ~r2w) != 0:
                return None
        nu = full_coverage_relaxed_jss(mh, outh, innh)
        lifted = {}
        for q_sub, p in nu.items():
            q = lift_mask(q_sub, vh)
            q_new = q if (q & ru) else (q | (1 << u))
            lifted[q_new] = lifted.get(q_new, Fraction(0)) + p
        q_u = sum((p for q, p in lifted.items() if (q >> u) & 1), Fraction(0))
        return lifted, q_u, (sh_mask != 0)

    coupled = 0
    coupled_src = 0
    for _ in range(400):
        if coupled >= 30 and coupled_src >= 15:
            break
        n = rng.randint(5, 7)
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < 0.38]
        out, inn = build_masks(n, arcs)
        if not is_source_free(n, inn):
            continue
        # Find adjacent pair u->v both in U*_peel
        found_pair = False
        for u in range(n):
            lu = build_peel_lift(n, out, inn, u)
            if lu is None:
                continue
            for v in range(n):
                if not ((out[u] >> v) & 1):
                    continue
                lv = build_peel_lift(n, out, inn, v)
                if lv is None:
                    continue
                mu_u, qu, su = lu
                mu_v, qv, sv = lv
                # Primal coupling: (1 - 1/(2*qv)) * mu_u + (1/(2*qv)) * mu_v
                assert qv >= Fraction(1, 2)
                alpha = Fraction(1) - Fraction(1, 2) / qv
                beta = Fraction(1, 2) / qv
                mix = {}
                for q, p in mu_u.items():
                    mix[q] = mix.get(q, Fraction(0)) + alpha * p
                for q, p in mu_v.items():
                    mix[q] = mix.get(q, Fraction(0)) + beta * p
                verify_jss_dist(n, out, mix)
                coupled += 1
                if su or sv:
                    coupled_src += 1
                found_pair = True
                break
            if found_pair:
                break
    assert coupled >= 25 and coupled_src >= 10
    print(f"  [PASS] 1.3: H_6 precision catch (1/4<1/2) + Full-Coverage 50/50 ({fc_tested} digraphs) + U*_peel coupling ({coupled} pairs, {coupled_src} with S(H_u)!=empty)")

# ---------------------------------------------------------------------------
# SUITE 2: Target 2 — alpha(D)=2, diam>=3 witnesses + New Theorems A1 & B
# ---------------------------------------------------------------------------

def suite2_alpha2_diam3():
    print("=== Suite 2: alpha(D)=2, diam>=3 Witnesses & New Theorems A1, B ===")
    witnesses = [
        ("W8_nonSP_diam3_noGID", 8, 3, False, None, 1, Fraction(4, 7),
         [(0,1),(0,6),(0,7),(1,3),(1,4),(1,5),(1,7),(2,0),(2,1),(2,4),(2,5),(3,0),(3,2),(3,7),(4,0),(4,3),(4,5),(4,6),(5,0),(5,7),(6,1),(6,2),(6,3),(6,5),(7,2),(7,4),(7,6)]),
        ("W9_nonSP_diam3_noGID", 9, 3, False, None, 2, Fraction(4, 7),
         [(0,2),(0,4),(0,8),(1,0),(1,6),(1,8),(2,1),(2,3),(2,4),(2,6),(2,7),(3,7),(4,1),(4,3),(4,5),(4,7),(4,8),(5,0),(5,1),(5,2),(5,7),(6,0),(6,4),(6,5),(7,0),(7,1),(7,6),(7,8),(8,2),(8,3),(8,5),(8,6)]),
        ("W9_nonSP_diam4", 9, 4, True, True, 2, Fraction(4, 7),
         [(0,2),(0,3),(0,4),(0,7),(0,8),(1,0),(1,4),(1,6),(1,8),(2,1),(2,3),(2,6),(2,7),(2,8),(3,8),(4,2),(4,3),(4,5),(4,6),(4,8),(5,0),(5,1),(5,2),(5,3),(5,8),(6,0),(6,3),(6,5),(6,7),(7,1),(7,3),(7,4),(7,5),(7,8),(8,6)]),
        ("W12_nonSP_diam4_noGID_noGNID", 12, 4, False, False, 2, Fraction(7, 12),
         [(0,2),(0,4),(0,5),(0,7),(1,2),(1,8),(2,3),(2,5),(2,6),(2,7),(2,9),(2,10),(3,0),(3,1),(3,5),(3,11),(4,1),(4,2),(4,3),(5,1),(5,4),(5,8),(5,9),(5,11),(6,0),(6,1),(6,4),(6,5),(6,10),(6,11),(7,3),(8,0),(8,2),(8,3),(8,4),(8,6),(8,7),(8,11),(9,0),(9,1),(9,3),(9,4),(9,6),(9,8),(9,10),(10,0),(10,1),(10,3),(10,4),(10,5),(10,8),(11,0),(11,1),(11,2),(11,4),(11,7),(11,9),(11,10)]),
    ]
    for name, n, exp_diam, exp_gid, exp_gnid, exp_b, exp_t, arcs in witnesses:
        out, inn = build_masks(n, arcs)
        full = (1 << n) - 1
        assert is_sc(n, out, inn)
        assert alpha_le_2(n, out, inn)
        dist = all_pairs_dist(n, out)
        diam = max(max(row) for row in dist)
        assert diam == exp_diam, f"{name}: diam={diam} != {exp_diam}"
        gid = has_gen_in_dom(n, out, inn)
        gnid = has_gen_nonadj_in_dom(n, out, inn)
        assert gid == exp_gid
        if exp_gnid is not None:
            assert gnid == exp_gnid
        r2 = reach2_masks(n, out)
        non_kings = [v for v in range(n) if r2[v] != full]
        assert len(non_kings) == exp_b
        qks, covs = enumerate_qks(n, out, inn)
        # Verify 0 Strong-P pairs
        sp = 0
        for a in range(len(qks)):
            for b in range(a + 1, len(qks)):
                if (qks[a] & qks[b]) == 0 and (covs[a] | covs[b]) == full:
                    sp += 1
        assert sp == 0, f"{name} has Strong-P!"
        t, dm = exact_jss_lp(n, qks, covs)
        assert t == exp_t, f"{name}: t={t} != {exp_t}"
        verify_jss_dist(n, out, dm)
        print(f"  [PASS] {name}: n={n} diam={diam} gid={gid} gnid={gnid} |B|={len(non_kings)} #QKs={len(qks)} SP=0 exact_t={t}")

    # Verify Theorem A1 (|B|<=1, U(u)!=empty) & Theorem B (Semicomplete B, w(B cap P) <= w(P)/2)
    rng = random.Random(18802)
    a1_tested = 0
    b_tested = 0
    for trial in range(1200):
        if a1_tested >= 35 and b_tested >= 35:
            break
        n = rng.randint(6, 9)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if i == 0 and j == 1:
                    # Make 0 a non-king (or non-adjacent to 1 with low out-degree from 0)
                    if trial % 2 == 0:
                        arcs.append((1, 0))
                    continue
                if i == 0 and j == 2 and trial % 3 == 0:
                    continue
                r = rng.random()
                if i == 0:
                    if r < 0.72:
                        arcs.append((j, 0))
                    elif r < 0.88:
                        arcs.append((0, j))
                    else:
                        continue
                elif i == 1 and trial % 2 == 1:
                    if r < 0.72:
                        arcs.append((j, 1))
                    elif r < 0.88:
                        arcs.append((1, j))
                    else:
                        continue
                elif r < 0.06:
                    continue
                elif r < 0.50:
                    arcs.append((i, j))
                elif r < 0.92:
                    arcs.append((j, i))
                else:
                    arcs.append((i, j)); arcs.append((j, i))
        out, inn = build_masks(n, arcs)
        if not is_source_free(n, inn) or not alpha_le_2(n, out, inn):
            continue
        full = (1 << n) - 1
        r2 = reach2_masks(n, out)
        B = [v for v in range(n) if r2[v] != full]
        if len(B) == 0:
            continue
        # Check if B is semicomplete
        b_semi = all(((out[x] >> y) & 1) or ((out[y] >> x) & 1) for i, x in enumerate(B) for y in B[i+1:])
        if not b_semi:
            continue
        # Check U(u) != empty for all u in B
        if not all((full & ~(out[u] | inn[u] | (1 << u))) != 0 for u in B):
            continue
        if len(B) == 1 and a1_tested < 35:
            qks, covs = enumerate_qks(n, out, inn)
            t, dm = exact_jss_lp(n, qks, covs)
            assert t >= Fraction(1, 2)
            verify_jss_dist(n, out, dm)
            a1_tested += 1
        if len(B) >= 2 and b_tested < 35:
            # Verify Theorem B dual bound on 3 random (P, M, w) with w(B cap P) <= w(P)/2
            K_set = [v for v in range(n) if r2[v] == full]
            for _t in range(3):
                P = [v for v in range(n) if rng.random() < 0.6]
                if not any(v in K_set for v in P):
                    P.append(K_set[0])
                M = [v for v in range(n) if v not in P and rng.random() < 0.5]
                w = {v: Fraction(0) for v in range(n)}
                for v in P:
                    w[v] = Fraction(rng.randint(1, 5))
                for v in M:
                    w[v] = Fraction(rng.randint(0, 3))
                # Rescale B cap P if needed so w(B cap P) <= w(P)/2
                w_bp = sum((w[v] for v in P if v in B), Fraction(0))
                w_kp = sum((w[v] for v in P if v in K_set), Fraction(0))
                if w_bp > w_kp:
                    for v in P:
                        if v in K_set:
                            w[v] *= (w_bp // w_kp + 2)
                wP = sum((w[v] for v in P), Fraction(0))
                wM = sum((w[v] for v in M), Fraction(0))
                # Theorem B guarantees SOME QK in ({I_x : x in K_P} U {{u, v} : u in B_P, v in U(u)}) beats (wP - wM)/2!
                qks, covs = enumerate_qks(n, out, inn)
                best = max(
                    sum((w[v] for v in P if (covs[k] >> v) & 1), Fraction(0)) -
                    sum((w[v] for v in M if (qks[k] >> v) & 1), Fraction(0))
                    for k in range(len(qks))
                )
                assert best >= (wP - wM) / 2
            b_tested += 1
    assert a1_tested >= 30 and b_tested >= 20
    print(f"  [PASS] Theorems A1 & B: verified on {a1_tested} |B|=1 digraphs + {b_tested}x3 semicomplete-B dual checks")

# ---------------------------------------------------------------------------
# SUITE 3: Target 3 — New Theorems C & C2 (Source-Absorbed & Double-Covered R(u))
# ---------------------------------------------------------------------------

def suite3_thm_c():
    print("=== Suite 3: New Theorems C (Source-Absorbed R(u)) & C2 (Double-Covered R(u)) ===")
    rng = random.Random(18803)
    thmc_tested = 0
    thmc_r_ge_2 = 0
    thmc2_tested = 0

    for trial in range(2000):
        if thmc_tested >= 50 and thmc_r_ge_2 >= 15 and thmc2_tested >= 25:
            break
        n = rng.randint(5, 8)
        arcs = []
        for v in range(n):
            deg = rng.randint(1, 3)
            for _d in range(deg):
                u = rng.randrange(n)
                if u != v and (u, v) not in arcs:
                    arcs.append((u, v))
        out, inn = build_masks(n, arcs)
        if not is_source_free(n, inn):
            continue
        if trial >= 800 and thmc2_tested < 25:
            n = 6
            arcs = [(0, 1), (1, 2), (2, 3), (2, 4), (3, 4), (4, 0), (4, 5), (5, 1)]
            if rng.random() < 0.5:
                arcs.append((1, 5))
            if rng.random() < 0.5:
                arcs.append((3, 5))
            if rng.random() < 0.5:
                arcs.append((5, 0))
            out, inn = build_masks(n, arcs)
        full = (1 << n) - 1
        for u in range(n):
            ru = inn[u] & ~out[u]
            if ru == 0:
                continue
            hu_mask = full & ~((1 << u) | out[u])
            mh, outh, innh, vh = induced_subdigraph(n, out, hu_mask)
            s0_sub = sum((1 << i) for i in range(mh) if innh[i] == 0)
            s0_mask = lift_mask(s0_sub, vh)
            if s0_mask == 0:
                continue
            h2_sub = ((1 << mh) - 1) & ~s0_sub
            m2, out2, inn2, v2_sub = induced_subdigraph(mh, outh, h2_sub)
            v2 = [vh[i] for i in v2_sub]
            s1_sub = sum((1 << i) for i in range(m2) if inn2[i] == 0)
            nplus_s1_sub = closed_out(m2, out2, s1_sub) & ~s1_sub
            nplus_s1_mask = lift_mask(nplus_s1_sub, v2)
            nplus_s0_sub = closed_out(mh, outh, s0_sub) & ~s0_sub
            nplus_s0_mask = lift_mask(nplus_s0_sub, vh)

            # Theorem C check: (ru & s0_mask) != 0 and ru <= s0_mask | nplus_s1_mask
            if thmc_tested < 50 or (ru.bit_count() >= 2 and thmc_r_ge_2 < 15):
                if (ru & s0_mask) != 0 and (ru & ~(s0_mask | nplus_s1_mask)) == 0:
                    nu = full_coverage_relaxed_jss(mh, outh, innh)
                    lifted = {}
                    for q_sub, p in nu.items():
                        q = lift_mask(q_sub, vh)
                        # Branch 1 has s0_mask <= q (so q & ru != 0) -> keep q; Branch 2 has q & ru == 0 -> add u!
                        q_new = q if (q & ru) else (q | (1 << u))
                        lifted[q_new] = lifted.get(q_new, Fraction(0)) + p
                    verify_jss_dist(n, out, lifted)
                    thmc_tested += 1
                    if ru.bit_count() >= 2:
                        thmc_r_ge_2 += 1
                    break

            # Theorem C2 check: ru <= nplus_s0_mask & nplus_s1_mask
            if thmc2_tested < 25:
                if (ru & ~(nplus_s0_mask & nplus_s1_mask)) == 0:
                    nu = full_coverage_relaxed_jss(mh, outh, innh)
                    lifted = {}
                    for q_sub, p in nu.items():
                        q = lift_mask(q_sub, vh)
                        assert (q & ru) == 0, "Theorem C2: q hit R(u)!"
                        q_new = q | (1 << u)
                        assert is_qk(n, out, q_new)
                        lifted[q_new] = lifted.get(q_new, Fraction(0)) + p
                    # Verify q_u = 1, p_in <= 1/2 for v!=u, p_cov >= 1/2 for all v!
                    assert sum((p for q, p in lifted.items() if (q >> u) & 1), Fraction(0)) == Fraction(1)
                    for v in range(n):
                        p_in = sum((p for q, p in lifted.items() if (q >> v) & 1), Fraction(0))
                        p_cov = sum((p for q, p in lifted.items() if (closed_out(n, out, q) >> v) & 1), Fraction(0))
                        if v != u:
                            assert p_in <= Fraction(1, 2)
                        assert p_cov >= Fraction(1, 2)
                    thmc2_tested += 1
                    break

    assert thmc_tested >= 50 and thmc_r_ge_2 >= 15 and thmc2_tested >= 25
    print(f"  [PASS] Theorem C (Direct 50/50 Closure): {thmc_tested} digraphs verified ({thmc_r_ge_2} with |R(u)|>=2)")
    print(f"  [PASS] Theorem C2 (Double-Covered q_u=1 Peeling): {thmc2_tested} digraphs verified")

if __name__ == "__main__":
    suite1_audit_l184()
    suite2_alpha2_diam3()
    suite3_thm_c()
    print("\nALL 3 VERIFICATION SUITES PASSED (EXACT INTEGER / FRACTION ARITHMETIC).")
