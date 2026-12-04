def ok_acyclic(n, adj, S):
    S = set(S)
    indeg = {u: 0 for u in S}
    for u in S:
        for v in adj[u]:
            if v in S:
                indeg[v] += 1
    rem = set(S)
    K = set()
    while rem:
        srcs = sorted([u for u in rem if indeg[u] == 0])
        if not srcs:
            return None
        u = srcs[0]
        K.add(u)
        to_del = {u} | (adj[u] & rem)
        for w in to_del:
            rem.remove(w)
            for z in adj[w]:
                if z in rem:
                    indeg[z] -= 1
    return K

def two_set_2okp(n, adj, V, A1, A2):
    V = set(V)
    A1 = set(A1) & V
    A2 = set(A2) & V
    def Np(S):
        res = set()
        for u in S:
            res |= (adj[u] & V)
        return res
    X = A2 - Np(A1)
    tA1 = A1 | X
    tA2 = A2 - X
    U = tA1 - Np(tA2)
    KU = ok_acyclic(n, adj, U)
    Wp = tA2 - Np(KU)
    KWp = ok_acyclic(n, adj, Wp)
    Q1 = KU | KWp
    B1 = tA1 - KU
    Y = tA2 - KWp
    Y0 = Y - Np(B1)
    KY0 = ok_acyclic(n, adj, Y0)
    B1p = B1 - Np(KY0)
    KB1p = ok_acyclic(n, adj, B1p)
    Q2 = KY0 | KB1p
    return Q1, Q2

def is_qk(n, adj, Q):
    for u in Q:
        for v in Q:
            if v in adj[u]:
                return False
    r1 = set(Q)
    for u in Q:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    return len(r2) == n

def peel_sf(n, adj, V):
    rem = set(V)
    I, S_iso = set(), set()
    while rem:
        in_d = {u: 0 for u in rem}
        for u in rem:
            for v in adj[u]:
                if v in rem:
                    in_d[v] += 1
        srcs = sorted([u for u in rem if in_d[u] == 0])
        if not srcs:
            break
        act = [u for u in srcs if (adj[u] & rem)]
        if act:
            u = act[0]
            I.add(u)
            rem -= ({u} | (adj[u] & rem))
        else:
            u = srcs[0]
            S_iso.add(u)
            rem.remove(u)
    return I, S_iso, rem

def iter_k3_peel(n, adj, A1, A2, A3):
    V = set(range(n))
    K3 = ok_acyclic(n, adj, A3)
    assert K3 is not None
    NpK3 = set().union(*(adj[u] for u in K3)) if K3 else set()
    R = V - (K3 | NpK3)
    Q1, Q2 = two_set_2okp(n, adj, R, A1, A2)
    best = 999
    res = []
    for Q in (Q1, Q2):
        K = set(K3)
        Qcur = set(Q)
        for _ in range(len(K3) + 2):
            NpQ = set().union(*(adj[u] for u in Qcur)) if Qcur else set()
            bad = K & NpQ
            if bad:
                K -= bad
            else:
                r1 = (K | Qcur) | (set().union(*(adj[u] for u in (K | Qcur))) if (K | Qcur) else set())
                r2 = r1 | (set().union(*(adj[u] for u in r1)) if r1 else set())
                uncov = V - r2
                if not uncov:
                    break
                add_set = ok_acyclic(n, adj, uncov)
                if add_set is None:
                    break
                Qcur |= add_set
        Qtot = K | Qcur
        assert is_qk(n, adj, Qtot), f"Invalid QK! len={len(Qtot)}"
        res.append(len(Qtot))
        best = min(best, len(Qtot))
    return best, res

def build_F3_sf_exact(m):
    """Sink-free 3-colorable family on n = 12 + 3m vertices:
    All 3 cyclic perms of Iterative K3-Peeling return 2m + 3 (m>=6: 2m+3 > floor((12+3m)/2))
    or with 1 extra surviving vertex, 2m + 4 (m>=5: 14 > 13).
    Let's check exact [2m+4, 2m+4, 2m+4] at n = 12 + 3m!
    """
    n = 12 + 3 * m
    adj = [set() for _ in range(n)]
    A = [set() for _ in range(3)]
    for c in range(3):
        h, g, p, q = 4*c, 4*c+1, 4*c+2, 4*c+3
        L = list(range(12 + c*m, 12 + (c+1)*m))
        A[c] = {h, g, p, q} | set(L)
    for c in range(3):
        hc, gc, pc, qc = 4*c, 4*c+1, 4*c+2, 4*c+3
        hp, gp, pp, qp = 4*((c+1)%3), 4*((c+1)%3)+1, 4*((c+1)%3)+2, 4*((c+1)%3)+3
        hm, gm, pm, qm = 4*((c+2)%3), 4*((c+2)%3)+1, 4*((c+2)%3)+2, 4*((c+2)%3)+3
        Lc = list(range(12 + c*m, 12 + (c+1)*m))
        for u in Lc:
            adj[hp].add(u)
            adj[u].add(hp)
        adj[pc].add(hp)
        adj[qc].add(hm)
        adj[qc].add(pp)
        adj[gc].add(pp)
        adj[pc].add(gm)
        adj[gc].add(qm)
        adj[pc].add(qp)
    return n, adj, A

def build_F3_ori_sf_exact(m):
    """Strictly oriented (0 digons), sink-free, 3-acyclic family on n = 15 + 3m vertices.
    In R = (A_0 u A_1) \\ N^+[A_2], we need a source-free oriented cycle so Q1, Q2 both hit q_2
    without making g_0 a source of R!
    With 5 core vertices per color (h, g, p, q, t):
    Make g_0 -> p_1 -> t_1 -> g_0 a 3-cycle in R?
    Check symmetry:
      g_c -> p_{c+1}  (g_0 -> p_1 in R; g_2 -> p_0 deletes p_0)
      p_c -> t_c      (intra-color! p_1 -> t_1 in R; acyclic since L_c -> t_c, p_c -> t_c!)
      t_c -> g_{c-1}  (t_1 -> g_0 in R! t_2 -> g_1 deletes g_1!)
    CHECK! Under A_2:
      - p_2 -> h_0 (deletes h_0)
      - q_2 -> h_1 (deletes h_1)
      - q_2 -> t_0 (deletes t_0 so L_0 is m isolated sources of R!)
      - g_2 -> p_0 (deletes p_0)
      - t_2 -> g_1 (deletes g_1)
      - g_2 -> q_1 (deletes q_1)
      - p_2 -> q_0 (deletes q_0)
      Note: t_2 is NOT in K3 = OK(A_2) because p_2 -> t_2 (and L_2 -> t_2)!
      So instead of t_2 -> g_1, use h_2 -> g_1 (h_2 IS in K3!) to delete g_1!
      Surviving in R: {g_0, p_1, t_1} forming the oriented 3-cycle g_0 -> p_1 -> t_1 -> g_0, PLUS L_0 (m isolated sources)!
      In R, Q1 = {g_0} u L_0 (or {t_1} u L_0), Q2 = {p_1} (or {t_1})!
      Put g_0 -> q_2 (g_c -> q_{c-1}), p_1 -> q_2 (p_c -> q_{c+1}), t_1 -> q_2 (t_c -> q_{c+1})!
      Then EVERY vertex of the 3-cycle {g_0, p_1, t_1} hits q_2, so BOTH Q1 and Q2 drop q_2!
      Check 0 digons:
        h_{c+1} -> L_c -> t_c -> h_{c+1} (3-cycle, 0 digons!)
        g_c -> p_{c+1}, p_c -> t_c, t_c -> g_{c-1} (no pair reverses!)
        h_c -> g_{c-1}, g_c -> q_{c-1}, p_c -> q_{c+1}, t_c -> q_{c+1}, p_c -> h_{c+1}, q_c -> h_{c-1}, q_c -> t_{c+1}
        Check if any arc reverses:
        (p_c, h_{c+1}) vs (h_{c+1}, p_c)? No!
        (q_c, h_{c-1}) vs (h_{c-1}, q_c)? No!
        (q_c, t_{c+1}) vs (t_{c+1}, q_c): t_{c+1} -> q_{c+2} != q_c! (0 digons!)
        (h_c, g_{c-1}) vs (g_{c-1}, h_c)? No!
        (t_c, g_{c-1}) vs (g_{c-1}, t_c)? No!
    """
    n = 15 + 3 * m
    adj = [set() for _ in range(n)]
    A = [set() for _ in range(3)]
    for c in range(3):
        h, g, p, q, t = 5*c, 5*c+1, 5*c+2, 5*c+3, 5*c+4
        L = list(range(15 + c*m, 15 + (c+1)*m))
        A[c] = {h, g, p, q, t} | set(L)
    for c in range(3):
        hc, gc, pc, qc, tc = 5*c, 5*c+1, 5*c+2, 5*c+3, 5*c+4
        hp, gp, pp, qp, tp = 5*((c+1)%3), 5*((c+1)%3)+1, 5*((c+1)%3)+2, 5*((c+1)%3)+3, 5*((c+1)%3)+4
        hm, gm, pm, qm, tm = 5*((c+2)%3), 5*((c+2)%3)+1, 5*((c+2)%3)+2, 5*((c+2)%3)+3, 5*((c+2)%3)+4
        Lc = list(range(15 + c*m, 15 + (c+1)*m))
        for u in Lc:
            adj[hp].add(u)
            adj[u].add(tc)
        adj[tc].add(hp)
        adj[pc].add(hp)
        adj[qc].add(hm)
        adj[qc].add(tp)
        adj[gc].add(pp)
        adj[pc].add(tc)
        adj[tc].add(gm)
        adj[hc].add(gm)
        adj[gc].add(qm)
        adj[pc].add(qp)
        adj[tc].add(qp)
    return n, adj, A

def half_comp_3acyc(n, adj, A):
    """Beyond-K3-Peeling: 3-perm 2-OKP Half-Completion (peel H = A1 u A2, complete uncovered in A3)."""
    V = set(range(n))
    best = 999
    per_perm = []
    for i in range(3):
        A1, A2, A3 = A[i], A[(i+1)%3], A[(i+2)%3]
        H = A1 | A2
        Ih, Sh, Rsh = peel_sf(n, adj, H)
        r1I = Ih | (set().union(*(adj[u] for u in Ih)) & H if Ih else set())
        r2I = r1I | (set().union(*(adj[u] for u in r1I)) & H if r1I else set())
        S0 = Sh - r2I
        pbest = 999
        for p1, p2 in [(A1, A2), (A2, A1)]:
            Q1, Q2 = two_set_2okp(n, adj, Rsh, p1, p2)
            for Q in (Q1, Q2):
                B = Ih | Q
                # Find vertices of A3 not 2-reached by B
                r1 = B | (set().union(*(adj[u] for u in B)) if B else set())
                r2 = r1 | (set().union(*(adj[u] for u in r1)) if r1 else set())
                U3 = A3 - r2
                # Complete with OK(U3), dropping conflicting B, then adding uncovered S0
                K3u = ok_acyclic(n, adj, U3)
                if K3u is None:
                    continue
                NpK = set().union(*(adj[u] for u in K3u)) if K3u else set()
                NmK = {u for u in V if (adj[u] & K3u)}
                B2 = B - NpK - NmK
                cand = B2 | K3u
                # Add any uncovered S0 (independent of cand if no arcs)
                r1c = cand | (set().union(*(adj[u] for u in cand)) if cand else set())
                r2c = r1c | (set().union(*(adj[u] for u in r1c)) if r1c else set())
                rem_unc = V - r2c
                if rem_unc:
                    # Greedy independent extension from rem_unc
                    add_ok = ok_acyclic(n, adj, rem_unc)
                    if add_ok is not None:
                        cand = cand | add_ok
                if is_qk(n, adj, cand):
                    pbest = min(pbest, len(cand))
        per_perm.append(pbest)
        best = min(best, pbest)
    return best, per_perm

def check_hereditary_kills(name, n, adj):
    """Check Even-n Dominated-In-Twin, Theorem 2.1+ at all v, and Clean-Dom at all v."""
    half = n // 2
    e = 1 if n % 2 == 0 else 0
    # 1. Exact twins / Dominated-In-Twin
    in_n = [{u for u in range(n) if v in adj[u]} for v in range(n)]
    twins = 0
    for u in range(n):
        for v in range(n):
            if u != v and v not in adj[u] and u not in adj[v]:
                if in_n[u] <= in_n[v] and adj[v] <= adj[u]:
                    twins += 1
    # 2. Theorem 2.1+ at all v (using exact upper bound |U_v| <= |S_iso(v)|)
    thm21_fails = 0
    clean_dom_fails = 0
    for v in range(n):
        if not adj[v]:
            continue
        Rv = set(range(n)) - ({v} | adj[v])
        Iv, Sv, Rsv = peel_sf(n, adj, Rv)
        # surplus_v = |Rv| - |Rsv| - |Sv| - 2|Iv|
        surplus = len(Rv) - len(Rsv) - len(Sv) - 2 * len(Iv)
        # Necessary condition for Thm 2.1+: |Sv| >= d^+(v) + 2 + e + surplus
        if len(Sv) < len(adj[v]) + 2 + e + surplus:
            thm21_fails += 1
        # Clean-Dom: N^+(v) <= N^+(Sv)
        NpSv = set().union(*(adj[s] for s in Sv)) if Sv else set()
        if adj[v] <= NpSv:
            clean_dom_fails += 1
    print(f"  Hereditary min-CE kills on {name}: dom_in_twins={twins} (even_n_kill={e==1 and twins>0}), Thm21+_fails={thm21_fails}/{n}, CleanDom_fails={clean_dom_fails}/{n}")

print("=== F3_sf_exact(m) (3-colorable, sink-free, n=12+3m) ===")
for m in [6, 8]:
    n, adj, A = build_F3_sf_exact(m)
    for c in range(3):
        assert all(not (adj[u] & A[c]) for u in A[c])
    assert all(len(adj[u]) > 0 for u in range(n))
    assert all(any(v in adj[u] for u in range(n)) for v in range(n))
    k3p = [iter_k3_peel(n, adj, A[i], A[(i+1)%3], A[(i+2)%3])[0] for i in range(3)]
    hc, hcp = half_comp_3acyc(n, adj, A)
    # True QK of size 4: {h_0, h_1, h_2, g_0}? Check!
    # Wait: h_0, h_1, h_2 are independent; check {h_0, h_1, h_2, g_0, p_0, ...}
    Q_true = {0, 4, 8, 1, 5, 9} # h_0,h_1,h_2, g_0,g_1,g_2 (all 6 independent!)
    print(f"F3_sf(m={m}): n={n}, half={n//2}, 3perm_K3={k3p}, 3perm_HalfComp={hcp} (best={hc}), true_QK_6={is_qk(n, adj, Q_true)}")
    check_hereditary_kills(f"F3_sf({m})", n, adj)

print("\n=== F3_ori_sf_exact(m) (strictly oriented, 0 digons, sink-free, 3-acyclic, n=15+3m) ===")
for m in [8, 10]:
    n, adj, A = build_F3_ori_sf_exact(m)
    for c in range(3):
        assert ok_acyclic(n, adj, A[c]) is not None
    assert all(len(adj[u]) > 0 for u in range(n))
    assert all(any(v in adj[u] for u in range(n)) for v in range(n))
    digons = sum(1 for u in range(n) for v in adj[u] if u in adj[v] and u < v)
    assert digons == 0
    k3p = [iter_k3_peel(n, adj, A[i], A[(i+1)%3], A[(i+2)%3])[0] for i in range(3)]
    hc, hcp = half_comp_3acyc(n, adj, A)
    Q_true = {0, 5, 10, 1, 6, 11} # h_0,h_1,h_2, g_0,g_1,g_2
    print(f"F3_ori_sf(m={m}): n={n}, half={n//2}, digons={digons}, 3perm_K3={k3p}, 3perm_HalfComp={hcp} (best={hc}), true_QK_6={is_qk(n, adj, Q_true)}")
    check_hereditary_kills(f"F3_ori_sf({m})", n, adj)
