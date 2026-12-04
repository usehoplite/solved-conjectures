from probe_sf import ok_acyclic, two_set_2okp, is_qk, peel_sf

def iter_k3_peel(n, adj, A1, A2, A3):
    """Lane 152 Thm 2.2 / Lane 153 Iterative K3-Peeling + Two-Set 2-OKP Lifting."""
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
        # Monotone drop-add iteration
        for _ in range(len(K3) + 2):
            # Drop vertices of K that have an arc to Qcur or from Qcur
            # Wait: K has no arcs to Qcur since Qcur <= R = V - N^+[K3].
            # Only arcs from Qcur to K can exist!
            NpQ = set().union(*(adj[u] for u in Qcur)) if Qcur else set()
            bad = K & NpQ
            if not bad:
                # Check if any vertex of Src(R) is not 2-reached by K | Qcur
                r1 = (K | Qcur) | (set().union(*(adj[u] for u in (K | Qcur))) if (K | Qcur) else set())
                r2 = r1 | (set().union(*(adj[u] for u in r1)) if r1 else set())
                uncov = V - r2
                if not uncov:
                    break
                # Uncovered vertices must be in Src(R) \ Qcur (independent from K | Qcur!)
                # Add OK(uncov) (in fact uncov <= Src(R) is independent if no arcs inside)
                # Wait: add uncov cap Src(R)
                add_set = ok_acyclic(n, adj, uncov)
                if add_set is None:
                    break
                Qcur |= add_set
            else:
                K -= bad
        Qtot = K | Qcur
        assert is_qk(n, adj, Qtot), f"Invalid QK! len={len(Qtot)}"
        res.append(len(Qtot))
        best = min(best, len(Qtot))
    return best, res

def build_F3_sf(m):
    # 3-fold symmetric sink-free 3-colorable digraph on n = 12 + 3m vertices!
    # For each c in {0, 1, 2}:
    #   h_c = 4*c + 0, g_c = 4*c + 1, p_c = 4*c + 2, q_c = 4*c + 3
    #   L_c = [12 + c*m .. 12 + (c+1)*m - 1]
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
        # h_{c+1} <-> L_c (digons!)
        for u in Lc:
            adj[hp].add(u)
            adj[u].add(hp)
        # When A_2 is K3:
        #   - p_2 -> h_0 deletes h_0 (so L_2 is NEVER dropped from K3!)
        #   - q_2 -> h_1 deletes h_1 (so L_0 becomes m isolated sources of R!)
        #   - And to make BOTH Q1(R) and Q2(R) add L_0:
        #     q_2 (in K3) MUST be dropped by Q2(R)!
        #     So g_0 -> q_2 and g_1 -> q_2, where g_0 in Q1 or g_1 in Q2!
        #   - Let g_c <-> g_{c+1} (or g_c -> p_{c+1} etc.) so in R, Q2 hits N^-(q_2)!
        adj[pc].add(hp)   # p_2 -> h_0 (deletes h_0)
        adj[qc].add(hm)   # q_2 -> h_1 (deletes h_1)
        # Make h_c, p_c, q_c, g_c source-free & sink-free and 3-colorable:
        adj[gc].add(pm)   # g_0 -> p_2? Wait: if g_0 -> p_2, then p_2 is dropped, not needed!
        adj[gc].add(qm)   # g_0 -> q_2, g_1 -> q_0, g_2 -> q_1
        adj[gc].add(qp)   # g_1 -> q_2, g_2 -> q_0, g_0 -> q_1
        # Need g_c to be in R (not deleted by A_2!) and source-free in R!
        # Put g_c -> g_{c+1} (3-cycle g_0 -> g_1 -> g_2 -> g_0? No, in R={A_0 u A_1}, g_0 <-> g_1 digon!)
        adj[gc].add(gp)
        adj[gc].add(gm)
        # Make p_c, q_c source-free (already have in-neighbors from g) and keep p_c, q_c NOT deleting g!
        adj[hc].add(pp)   # h_c -> p_{c+1}
    return n, adj, A

def build_F3_ori_sf(m):
    # Strictly oriented (0 digons), sink-free, 3-acyclic on n = 15 + 3m vertices!
    # For each c in {0, 1, 2}:
    #   h_c, g_c, p_c, q_c, t_c (5 core vertices) + L_c (m vertices)
    #   L_c -> t_c (inside A_c, acyclic!) and t_c -> h_{c+1} (so h_{c+1} -> L_c -> t_c -> h_{c+1} is a 3-cycle, 0 digons!)
    #   Wait: if L_c -> t_c inside A_c, then in K3 = OK(A_2), L_2 is picked BEFORE t_2 (so L_2 <= K3, size m)!
    #   And in R, if q_2 -> t_0 deletes t_0 too, then L_0 has ONLY out-neighbor t_0 (deleted!) and ONLY in-neighbor h_1 (deleted!),
    #   so L_0 is STILL m isolated sources of R!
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
            adj[hp].add(u)  # h_{c+1} -> L_c
            adj[u].add(tc)  # L_c -> t_c (intra-color, acyclic!)
        adj[tc].add(hp)     # t_c -> h_{c+1}
        adj[pc].add(hp)     # p_2 -> h_0 (deletes h_0)
        adj[qc].add(hm)     # q_2 -> h_1 (deletes h_1)
        adj[qc].add(tp)     # q_2 -> t_0 (deletes t_0 so L_0 is isolated in R!)
        # For g_0, g_1 in R without digons: use g_c -> p_{c+1} and t_c?
        # Wait: in R = A_0 u A_1 minus N^+[A_2], we need g_0, g_1 to be hit by BOTH Q1 and Q2,
        # AND no digons! Put g_0 -> q_2, g_1 -> q_2 (oriented!) and g_c -> q_{c-1}, g_c -> q_{c+1}.
        adj[gc].add(qm)
        adj[gc].add(qp)
        # Make g_c source-free without digons: p_c -> g_c (intra-color, acyclic! Since p_c not in L_c, p_c->g_c is acyclic!)
        # Wait: if p_2 -> g_2, then in K3 = OK(A_2), p_2 deletes g_2!
        # Better: h_c -> g_c (intra-color, acyclic! h_c has no in-neighbors in A_c!)
        # Wait: in R, h_0 and h_1 are DELETED by A_2, so g_0 and g_1 become sources of R!
        # If g_0 and g_1 are sources of R, then g_0 -> g_1? No, we want BOTH Q1 and Q2 to hit N^-(q_2)!
        # Put g_c -> g_{c+1} (a 3-cycle g_0 -> g_1 -> g_2 -> g_0, 0 digons!) AND p_c -> g_{c+2}?
        # Wait: in R, g_2 is deleted (in K3), so g_0 -> g_1 is a single arc (g_0 is source, g_1 is in Q2)!
        # Then Q1 contains g_0 (hits q_2!) and Q2 contains g_1 (hits q_2!)!!
        adj[gc].add(gp)     # g_0 -> g_1 -> g_2 -> g_0 (0 digons!)
        adj[hc].add(pp)     # h_c -> p_{c+1} (makes p_{c+1} source-free, 0 digons since p_{c+1}->h_{c+2})
    return n, adj, A

print("=== Testing F3_sf(m) (3-colorable, sink-free) ===")
for m in [5, 8]:
    n, adj, A = build_F3_sf(m)
    for c in range(3):
        for u in A[c]:
            assert not (adj[u] & A[c]), "not 3-colorable!"
    assert all(len(adj[u]) > 0 for u in range(n)), "has sink!"
    indeg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
    assert all(d > 0 for d in indeg), "has source!"
    perms = [iter_k3_peel(n, adj, A[0], A[1], A[2])[0],
             iter_k3_peel(n, adj, A[1], A[2], A[0])[0],
             iter_k3_peel(n, adj, A[2], A[0], A[1])[0]]
    # Check true QK of size 6: {h_0, h_1, h_2, g_0, ...}? Wait: h_0,h_1,h_2 are independent!
    # h_0->L_2,p_1; h_1->L_0,p_2; h_2->L_1,p_0; add q_0,q_1,q_2? Check!
    Q_true = {0, 4, 8, 1} # h_0, h_1, h_2, g_0 -> wait: g_0 -> g_1, g_2, q_1, q_2! Check!
    print(f"F3_sf(m={m}): n={n}, half={n//2}, 3-perm={perms}, is_qk({sorted(Q_true)})={is_qk(n, adj, Q_true)}")

print("\n=== Testing F3_ori_sf(m) (strictly oriented, sink-free, 3-acyclic) ===")
for m in [8, 10]:
    n, adj, A = build_F3_ori_sf(m)
    for c in range(3):
        assert ok_acyclic(n, adj, A[c]) is not None, f"A[{c}] not acyclic!"
    assert all(len(adj[u]) > 0 for u in range(n)), "has sink!"
    indeg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
    assert all(d > 0 for d in indeg), "has source!"
    digons = sum(1 for u in range(n) for v in adj[u] if u in adj[v] and u < v)
    assert digons == 0, f"has {digons} digons!"
    perms = [iter_k3_peel(n, adj, A[0], A[1], A[2])[0],
             iter_k3_peel(n, adj, A[1], A[2], A[0])[0],
             iter_k3_peel(n, adj, A[2], A[0], A[1])[0]]
    Q_true = {0, 5, 10, 1} # h_0, h_1, h_2, g_0
    print(f"F3_ori_sf(m={m}): n={n}, half={n//2}, digons={digons}, 3-perm={perms}, is_qk({sorted(Q_true)})={is_qk(n, adj, Q_true)}")
