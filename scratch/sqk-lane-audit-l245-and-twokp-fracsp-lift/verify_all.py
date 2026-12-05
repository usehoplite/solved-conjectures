#!/usr/bin/env python3
"""
Exact verification suite for SQK Lane 247:
  - Gate 1: Audit of Lane 245 Theorem 5.1 (Acyclic+KP Sink-Part Strong-P Lift via G6* + Condensation Closure)
  - Gate 2: Audit of Lane 245 Theorem 5.2 & Cor 5.2.1 (Fractional Strong-P Lift across Acyclic+KP, exact Fraction)
  - Gate 3: Audit of Lane 245 Theorem 6.1 (Universal Disjoint-M W-Repair + 9v, 39v, P_7, C_3[C_3,C_3,C_3])
  - Gate 4: NEW Theorem 5.1+ (Two-KP Sink-Part Strong-P Lift via G6* + Two-KP Condensation Strong-P Closure)
  - Gate 5: NEW Theorem 5.2+ & Cor 5.2.1+ (Universal Fractional Strong-P Lift across Two-KP + D_14^sink, exact Fraction)
  - Gate 6: NEW Theorem 6.2 (One-Shot Blocked-Vertex Deletion + Y_i-Bridge Repair closing M_i -> Q_W^(i) arcs)
"""

from fractions import Fraction
import random

# ---------------------------------------------------------------------------
# Core Digraph Primitives (exact bitmask / set operations)
# ---------------------------------------------------------------------------

def build_in_adj(n, out_adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            assert u != v, "Loop detected"
            in_adj[v].add(u)
    return in_adj

def is_source_free(n, out_adj, subset=None):
    if subset is None:
        subset = set(range(n))
    in_adj = build_in_adj(n, out_adj)
    return all(bool(in_adj[v] & subset) for v in subset)

def n1_closed(out_adj, S):
    res = set(S)
    for u in S:
        res |= out_adj[u]
    return res

def n2_closed(out_adj, S):
    return n1_closed(out_adj, n1_closed(out_adj, S))

def is_independent(out_adj, S):
    for u in S:
        if out_adj[u] & S:
            return False
    return True

def is_qk(n, out_adj, Q, subset=None):
    if subset is None:
        subset = set(range(n))
    if not (Q <= subset):
        return False
    if not is_independent(out_adj, Q):
        return False
    d1 = set(Q)
    for u in Q:
        d1 |= (out_adj[u] & subset)
    d2 = set(d1)
    for u in d1:
        d2 |= (out_adj[u] & subset)
    return d2 == subset

def is_strong_p_pair(n, out_adj, Q1, Q2, subset=None):
    if subset is None:
        subset = set(range(n))
    if Q1 & Q2:
        return False
    if not (is_qk(n, out_adj, Q1, subset) and is_qk(n, out_adj, Q2, subset)):
        return False
    d1 = set(Q1)
    for u in Q1:
        d1 |= (out_adj[u] & subset)
    d2 = set(Q2)
    for u in Q2:
        d2 |= (out_adj[u] & subset)
    return (d1 | d2) == subset

def is_acyclic(out_adj, subset):
    sub = set(subset)
    indeg = {v: 0 for v in sub}
    for u in sub:
        for v in out_adj[u]:
            if v in sub:
                indeg[v] += 1
    q = [v for v in sub if indeg[v] == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        for v in out_adj[u]:
            if v in sub:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(sub)

def find_out_kernel(n, out_adj, subset):
    """Exact out-kernel solver for D[subset] (fast MRV backtracking)."""
    sub = set(subset)
    if not sub:
        return set()
    in_sub = {v: set() for v in sub}
    out_sub = {v: set() for v in sub}
    for u in sub:
        for v in out_adj[u]:
            if v in sub:
                out_sub[u].add(v)
                in_sub[v].add(u)

    def solve(uncov, elig, K):
        if not uncov:
            return K
        # Forced sources in uncov
        best_cands = None
        for u in uncov:
            cands = (in_sub[u] & elig)
            if u in elig:
                cands = cands | {u}
            if not cands:
                return None
            if best_cands is None or len(cands) < len(best_cands):
                best_cands = cands
                if len(best_cands) == 1:
                    break
        for w in best_cands:
            new_uncov = uncov - {w} - out_sub[w]
            new_elig = elig - {w} - out_sub[w] - in_sub[w]
            res = solve(new_uncov, new_elig, K | {w})
            if res is not None:
                return res
        return None

    return solve(set(sub), set(sub), set())

# ---------------------------------------------------------------------------
# Block-Swap Algorithm (Lane 243 Thms 2.1 & 2.2) — One-Shot or Sequential
# ---------------------------------------------------------------------------

def block_swap_strong_p(n, out_adj, U0, T0, one_shot=True, check_frozen=None):
    """
    Constructive Strong-P pair via Two-KP Block-Swap (Theorem 2.1 & 2.2).
    If check_frozen = (U_star, T_star), asserts G6* never moves at any step.
    Also asserts zero U -> T -> U violations!
    """
    in_adj = build_in_adj(n, out_adj)
    U = set(U0)
    T = set(T0)
    assert U | T == set(range(n)) and not (U & T)
    # Initialization
    if one_shot:
        # One-shot initialization: move all u in U with no in-neighbor in T to T
        # Note: in one-shot init, moving a set S_init with no in-neighbors in T preserves OKP of T!
        # Wait: after moving S_init, remaining U might still lose in-neighbors? No, only T grew!
        # So U \ S_init still has in-neighbors in T <= T U S_init!
        S_init = {u for u in U if not (in_adj[u] & T)}
        if check_frozen is not None:
            assert not (S_init & check_frozen[0]), "Frozen U* moved in init!"
        U -= S_init
        T |= S_init
    else:
        # Sequential single-vertex initialization (preserves acyclicity of T!)
        while True:
            cand = [u for u in U if not (in_adj[u] & T)]
            if not cand:
                break
            u = cand[0]
            if check_frozen is not None:
                assert u not in check_frozen[0], "Frozen U* moved in seq init!"
            U.remove(u)
            T.add(u)

    left_U = set()
    for step in range(n + 2):
        if check_frozen is not None:
            assert check_frozen[0] <= U and check_frozen[1] <= T, "Frozen G6* broken!"
        nU = set()
        for u in U:
            nU |= out_adj[u]
        X = T - nU
        K2 = find_out_kernel(n, out_adj, T)
        assert K2 is not None, "D[T] lost out-kernel!"
        srcX = {x for x in X if not (in_adj[x] & X)}
        P = K2 & srcX
        if not P:
            # Termination!
            KX = find_out_kernel(n, out_adj, X - K2)
            assert KX is not None
            nKX = set()
            for x in KX:
                nKX |= out_adj[x]
            KY = find_out_kernel(n, out_adj, U - nKX)
            assert KY is not None
            Q1 = KX | KY
            Q2 = K2
            assert is_strong_p_pair(n, out_adj, Q1, Q2)
            return Q1, Q2
        assert not (P & left_U), f"No-U->T->U violated at step {step}!"
        if check_frozen is not None:
            assert not (P & check_frozen[1]), "Frozen T* moved in P!"
        U |= P
        T -= P
        if one_shot:
            S = {u for u in U if not (in_adj[u] & T)}
            assert not (S & P), "P vertex moved back in S!"
            if check_frozen is not None:
                assert not (S & check_frozen[0]), "Frozen U* moved in S!"
            left_U |= S
            U -= S
            T |= S
        else:
            while True:
                cand = [u for u in U if not (in_adj[u] & T)]
                if not cand:
                    break
                u = cand[0]
                assert u not in P
                if check_frozen is not None:
                    assert u not in check_frozen[0], "Frozen U* moved in seq S!"
                left_U.add(u)
                U.remove(u)
                T.add(u)
    raise AssertionError("Block-Swap did not terminate within n steps!")

# ---------------------------------------------------------------------------
# Frozen 6-Vertex Oriented 2-Dicolorable Gadget G6*
# ---------------------------------------------------------------------------

def build_g6_star():
    """
    6-vertex oriented 2-dicolorable gadget G6*:
      U* = {0=q1, 1=d1, 2=e1} with q1->d1, q1->e1 (acyclic, unique out-kernel {0})
      T* = {3=q2, 4=d2, 5=e2} with q2->d2, q2->e2 (acyclic, unique out-kernel {3})
      Cross arcs (0 digons):
        T* -> U*: d2->q1 (4->0), e2->d1 (5->1), d2->e1 (4->2)
        U* -> T*: d1->q2 (1->3), d1->d2 (1->4), e1->e2 (2->5)
    """
    adj = [set() for _ in range(6)]
    arcs = [
        (0, 1), (0, 2),
        (3, 4), (3, 5),
        (4, 0), (5, 1), (4, 2),
        (1, 3), (1, 4), (2, 5),
    ]
    for u, v in arcs:
        adj[u].add(v)
    # Verify oriented, 2-dicolorable, mutual domination, exact isolation
    for u in range(6):
        for v in adj[u]:
            assert u not in adj[v], "Digon in G6*!"
    U_star = {0, 1, 2}
    T_star = {3, 4, 5}
    assert is_acyclic(adj, U_star) and is_acyclic(adj, T_star)
    assert find_out_kernel(6, adj, U_star) == {0}
    assert find_out_kernel(6, adj, T_star) == {3}
    assert n1_closed(adj, {0}) == U_star
    assert n1_closed(adj, {3}) == T_star
    in_adj = build_in_adj(6, adj)
    assert all(bool(in_adj[u] & T_star) for u in U_star)
    assert all(bool(in_adj[t] & U_star) for t in T_star)
    return adj, U_star, T_star

G6_ADJ, G6_U, G6_T = build_g6_star()

def lift_strong_p_g6(n, out_adj, H, S, Q_H1, Q_H2, U_S, T_S, one_shot=True):
    """
    Theorem 5.1 (one_shot=False, T_S acyclic) and Theorem 5.1+ (one_shot=True, U_S, T_S OKP):
    Lift Strong-P pair (Q_H1, Q_H2) on H across sink-part S = U_S U T_S using G6*.
    """
    S_list = sorted(S)
    s_idx = {v: 6 + i for i, v in enumerate(S_list)}
    N = 6 + len(S_list)
    aux = [set(G6_ADJ[i]) for i in range(6)] + [set() for _ in range(len(S_list))]
    # Internal arcs of S
    for u in S_list:
        for v in out_adj[u]:
            if v in S:
                aux[s_idx[u]].add(s_idx[v])
    # Interface arcs from {q1=0, d1=1, q2=3, d2=4} to S
    n1_H1 = (n1_closed(out_adj, Q_H1) & H) - Q_H1
    n1_H2 = (n1_closed(out_adj, Q_H2) & H) - Q_H2
    in_adj = build_in_adj(n, out_adj)
    for s in S_list:
        in_H = in_adj[s] & H
        if in_H & Q_H1:
            aux[0].add(s_idx[s])
        if in_H & Q_H2:
            aux[3].add(s_idx[s])
        if in_H & n1_H1:
            aux[1].add(s_idx[s])
        if in_H & n1_H2:
            aux[4].add(s_idx[s])
    assert is_source_free(N, aux), "Auxiliary G6* U S is not source-free!"
    U0 = set(G6_U) | {s_idx[u] for u in U_S}
    T0 = set(G6_T) | {s_idx[t] for t in T_S}
    if not one_shot:
        assert is_acyclic(aux, T0), "T0 not acyclic in Acyclic+KP mode!"
    Qt1, Qt2 = block_swap_strong_p(N, aux, U0, T0, one_shot=one_shot, check_frozen=(G6_U, G6_T))
    assert (Qt1 & set(range(6))) == {0}
    assert (Qt2 & set(range(6))) == {3}
    Q1 = set(Q_H1) | {S_list[x - 6] for x in Qt1 if x >= 6}
    Q2 = set(Q_H2) | {S_list[x - 6] for x in Qt2 if x >= 6}
    assert is_strong_p_pair(n, out_adj, Q1, Q2, H | S)
    return Q1, Q2

def lift_fractional_strong_p_two_kp(n, out_adj, H, S, dist_H, U_S, T_S, one_shot=True):
    """
    Theorem 5.2 (one_shot=False, T_S acyclic) and Theorem 5.2+ (one_shot=True, U_S, T_S OKP):
    Exact Fraction Fractional Strong-P lift across sink-part S = U_S U T_S.
    dist_H: dict[frozenset, Fraction] summing to 1 over QKs of D[H].
    Returns dist_D: dict[frozenset, Fraction] over QKs of D[H | S].
    """
    assert sum(dist_H.values()) == Fraction(1)
    in_adj = build_in_adj(n, out_adj)
    H_cur = set(H)
    S_rem = set(S)
    dist = dict(dist_H)

    # Stage 1: Iterative source-layer peeling of S_rem
    while True:
        srcs = sorted(u for u in S_rem if not (in_adj[u] & S_rem))
        if not srcs:
            break
        for u in srcs:
            in_u = in_adj[u] & H_cur
            assert in_u, "Source u in S_rem has no in-neighbor in H_cur!"
            pA = Fraction(0)
            pB = Fraction(0)
            pC = Fraction(0)
            events = {}
            for Q, prob in dist.items():
                if in_u & Q:
                    events[Q] = 'A'
                    pA += prob
                else:
                    n1Q = n1_closed(out_adj, Q) & H_cur
                    if in_u & n1Q:
                        events[Q] = 'B'
                        pB += prob
                    else:
                        events[Q] = 'C'
                        pC += prob
            assert pA + pB + pC == Fraction(1)
            assert pC <= Fraction(1, 2), f"pC={pC} > 1/2!"
            if pA + pC >= Fraction(1, 2):
                alpha = Fraction(0)
            else:
                assert pB > 0
                alpha = (Fraction(1, 2) - pA - pC) / pB
            assert Fraction(0) <= alpha <= Fraction(1, 2), f"alpha={alpha} out of [0, 1/2]!"
            new_dist = {}
            for Q, prob in dist.items():
                ev = events[Q]
                if ev == 'A':
                    new_dist[Q] = new_dist.get(Q, Fraction(0)) + prob
                elif ev == 'C':
                    Q2 = Q | {u}
                    new_dist[Q2] = new_dist.get(Q2, Fraction(0)) + prob
                else:
                    if alpha > 0:
                        Q2 = Q | {u}
                        new_dist[Q2] = new_dist.get(Q2, Fraction(0)) + prob * alpha
                    if alpha < 1:
                        new_dist[Q] = new_dist.get(Q, Fraction(0)) + prob * (1 - alpha)
            dist = new_dist
            H_cur.add(u)
            S_rem.remove(u)
            # Verify u's marginal bounds immediately
            cov_u = sum(p for Q, p in dist.items() if u in n1_closed(out_adj, Q))
            in_Q_u = sum(p for Q, p in dist.items() if u in Q)
            assert cov_u >= Fraction(1, 2), f"Stage 1 cov_u={cov_u} < 1/2"
            assert in_Q_u <= Fraction(1, 2), f"Stage 1 in_Q_u={in_Q_u} > 1/2"

    # Stage 2: Source-free residual S_rem via G6* 50/50 split on R(Q) = S_rem \ N+(Q)
    if S_rem:
        assert is_source_free(n, out_adj, S_rem)
        final_dist = {}
        for Q, prob in dist.items():
            n1Q = n1_closed(out_adj, Q)
            n2Q = n2_closed(out_adj, Q)
            R = S_rem - n1Q
            if not R:
                final_dist[Q] = final_dist.get(Q, Fraction(0)) + prob
                continue
            R_list = sorted(R)
            r_idx = {v: 6 + i for i, v in enumerate(R_list)}
            N = 6 + len(R_list)
            aux = [set(G6_ADJ[i]) for i in range(6)] + [set() for _ in range(len(R_list))]
            for u in R_list:
                for v in out_adj[u]:
                    if v in R:
                        aux[r_idx[u]].add(r_idx[v])
            for s in R_list:
                if s in n2Q:
                    aux[1].add(r_idx[s]) # d1 -> s
                    aux[4].add(r_idx[s]) # d2 -> s
            assert is_source_free(N, aux), "Stage 2 aux G6* U R not SF!"
            U0 = set(G6_U) | {r_idx[u] for u in (R & U_S)}
            T0 = set(G6_T) | {r_idx[t] for t in (R & T_S)}
            Qt1, Qt2 = block_swap_strong_p(N, aux, U0, T0, one_shot=one_shot, check_frozen=(G6_U, G6_T))
            assert (Qt1 & set(range(6))) == {0} and (Qt2 & set(range(6))) == {3}
            Q1 = frozenset(Q | {R_list[x - 6] for x in Qt1 if x >= 6})
            Q2 = frozenset(Q | {R_list[x - 6] for x in Qt2 if x >= 6})
            final_dist[Q1] = final_dist.get(Q1, Fraction(0)) + prob * Fraction(1, 2)
            final_dist[Q2] = final_dist.get(Q2, Fraction(0)) + prob * Fraction(1, 2)
        dist = final_dist

    # Verify all Fractional Strong-P invariants on H | S
    Vsub = H | S
    assert sum(dist.values()) == Fraction(1)
    for Q in dist:
        assert is_qk(n, out_adj, set(Q), Vsub), "Invalid QK in lifted distribution!"
    min_cov = Fraction(1)
    for v in Vsub:
        cov_v = sum(p for Q, p in dist.items() if v in n1_closed(out_adj, Q))
        assert cov_v >= Fraction(1, 2), f"cov_v={cov_v} < 1/2!"
        if cov_v < min_cov:
            min_cov = cov_v
    for w in S:
        in_Q_w = sum(p for Q, p in dist.items() if w in Q)
        assert in_Q_w <= Fraction(1, 2), f"in_Q_w={in_Q_w} > 1/2!"
    exp_size = sum(Fraction(len(Q)) * p for Q, p in dist.items())
    assert exp_size <= Fraction(len(Vsub), 2), f"E[|Q|]={exp_size} > |V|/2!"
    return dist, min_cov, exp_size

# ---------------------------------------------------------------------------
# Generators for Adversarial Digraphs & Canonical Witnesses
# ---------------------------------------------------------------------------

def build_paley_p7():
    # Quadratic residues mod 7: {1, 2, 4}
    adj = [set() for _ in range(7)]
    for u in range(7):
        for d in (1, 2, 4):
            adj[u].add((u + d) % 7)
    dist = {frozenset({v}): Fraction(1, 7) for v in range(7)}
    return 7, adj, dist

def gen_okp_part(rng, verts, mode):
    """Generate an OKP digraph on verts: 'acyclic', 'sym_clique', 'bipartite_odd_free', 'digons'."""
    verts = list(verts)
    k = len(verts)
    arcs = []
    if mode == 'acyclic':
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < 0.45:
                    arcs.append((verts[i], verts[j]))
    elif mode == 'sym_clique':
        # Symmetric graph (union of cliques / dense symmetric -> arbitrarily large vec_chi!)
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < 0.65:
                    arcs.append((verts[i], verts[j]))
                    arcs.append((verts[j], verts[i]))
    elif mode == 'sym_complete':
        # Complete symmetric K_k^<-> (has vec_chi = k!)
        for i in range(k):
            for j in range(i + 1, k):
                arcs.append((verts[i], verts[j]))
                arcs.append((verts[j], verts[i]))
    elif mode == 'odd_cycle_free':
        # Directed bipartite graph (no odd cycles at all, arbitrary digons allowed -> OKP by Richardson!)
        left = verts[:k // 2]
        right = verts[k // 2:]
        for u in left:
            for v in right:
                if rng.random() < 0.5:
                    arcs.append((u, v))
                if rng.random() < 0.5:
                    arcs.append((v, u))
    elif mode == 'digons':
        # Acyclic + random digon pairs (symmetric on disjoint pairs + acyclic between pairs -> OKP!)
        # Partition into blocks of size 1 or 2; make blocks symmetric, acyclic between blocks!
        i = 0
        blocks = []
        while i < k:
            if i + 1 < k and rng.random() < 0.6:
                blocks.append([verts[i], verts[i + 1]])
                arcs.append((verts[i], verts[i + 1]))
                arcs.append((verts[i + 1], verts[i]))
                i += 2
            else:
                blocks.append([verts[i]])
                i += 1
        for bi in range(len(blocks)):
            for bj in range(bi + 1, len(blocks)):
                for u in blocks[bi]:
                    for v in blocks[bj]:
                        if rng.random() < 0.4:
                            arcs.append((u, v))
    return arcs

def gen_sf_2dicol(rng, n, digons_in_U=False):
    k = rng.randint(1, n - 1)
    U = set(range(k))
    T = set(range(k, n))
    adj = [set() for _ in range(n)]
    for u, v in gen_okp_part(rng, sorted(U), 'digons' if digons_in_U else 'acyclic'):
        adj[u].add(v)
    for u, v in gen_okp_part(rng, sorted(T), 'acyclic'):
        adj[u].add(v)
    for u in U:
        for v in T:
            if rng.random() < 0.35:
                adj[u].add(v)
            if rng.random() < 0.35:
                adj[v].add(u)
    in_adj = build_in_adj(n, adj)
    for v in range(n):
        if not in_adj[v]:
            other = list(T if v in U else U)
            adj[rng.choice(other)].add(v)
    Q1, Q2 = block_swap_strong_p(n, adj, U, T, one_shot=False)
    return adj, Q1, Q2

def attach_sink_part(rng, nH, adjH, nS, mode_U, mode_T, allow_sinks=True, empty_cross=False, multi_layer_src=False):
    n = nH + nS
    adj = [set(adjH[i]) for i in range(nH)] + [set() for _ in range(nS)]
    k = rng.randint(1, max(1, nS - 1)) if nS > 1 else 1
    U_S = set(range(nH, nH + k))
    T_S = set(range(nH + k, n))
    for u, v in gen_okp_part(rng, sorted(U_S), mode_U):
        adj[u].add(v)
    for u, v in gen_okp_part(rng, sorted(T_S), mode_T):
        adj[u].add(v)
    # Cross arcs inside S
    for u in U_S:
        for v in T_S:
            if rng.random() < 0.3:
                adj[u].add(v)
            if rng.random() < 0.3:
                adj[v].add(u)
    if multi_layer_src and nS >= 4:
        # Force a 2-layer source chain inside S: s0 -> s1
        s0, s1 = nH, nH + 1
        for u in range(nH, n):
            adj[u].discard(s0)
            adj[u].discard(s1)
        adj[s0].add(s1)
    if allow_sinks and nS >= 2:
        # Make last vertex a sink of D
        adj[n - 1].clear()
    if empty_cross:
        # Ensure D[S] itself is source-free
        in_adj = build_in_adj(n, adj)
        S_set = set(range(nH, n))
        for v in S_set:
            if not (in_adj[v] & S_set):
                cands = list((T_S if v in U_S else U_S) or (S_set - {v}))
                adj[rng.choice(cands)].add(v)
    else:
        # Arbitrary arcs H -> S
        for u in range(nH):
            for v in range(nH, n):
                if rng.random() < 0.25:
                    adj[u].add(v)
        # Ensure every vertex in S has at least one in-neighbor in D
        in_adj = build_in_adj(n, adj)
        for v in range(nH, n):
            if not in_adj[v]:
                adj[rng.randrange(nH)].add(v)
    return n, adj, set(range(nH)), set(range(nH, n)), U_S, T_S

# ---------------------------------------------------------------------------
# GATE 1: Audit of Lane 245 Theorem 5.1 (Acyclic+KP Strong-P Lift + Condensation)
# ---------------------------------------------------------------------------

def gate1_audit_thm51():
    rng = random.Random(24701)
    counts = {'digons_U': 0, 'sinks_S': 0, 'empty_cross': 0, 'non_sc': 0, 'condensation_chi345': 0}
    # 30 digons in U_S
    for _ in range(30):
        nH = rng.randint(4, 7)
        adjH, Q1, Q2 = gen_sf_2dicol(rng, nH)
        nS = rng.randint(3, 6)
        n, adj, H, S, U_S, T_S = attach_sink_part(rng, nH, adjH, nS, 'digons', 'acyclic', allow_sinks=False)
        lift_strong_p_g6(n, adj, H, S, Q1, Q2, U_S, T_S, one_shot=False)
        counts['digons_U'] += 1
    # 30 sinks in S
    for _ in range(30):
        nH = rng.randint(4, 7)
        adjH, Q1, Q2 = gen_sf_2dicol(rng, nH)
        nS = rng.randint(2, 6)
        n, adj, H, S, U_S, T_S = attach_sink_part(rng, nH, adjH, nS, 'sym_clique', 'acyclic', allow_sinks=True)
        lift_strong_p_g6(n, adj, H, S, Q1, Q2, U_S, T_S, one_shot=False)
        counts['sinks_S'] += 1
    # 20 empty H -> S (disconnected)
    for _ in range(20):
        nH = rng.randint(4, 6)
        adjH, Q1, Q2 = gen_sf_2dicol(rng, nH)
        nS = rng.randint(3, 6)
        n, adj, H, S, U_S, T_S = attach_sink_part(rng, nH, adjH, nS, 'digons', 'acyclic', allow_sinks=False, empty_cross=True)
        lift_strong_p_g6(n, adj, H, S, Q1, Q2, U_S, T_S, one_shot=False)
        counts['empty_cross'] += 1
    # 20 non-SC H and non-SC S
    for _ in range(20):
        n1, n2 = rng.randint(3, 5), rng.randint(3, 5)
        a1, q1a, q2a = gen_sf_2dicol(rng, n1)
        a2, q1b, q2b = gen_sf_2dicol(rng, n2)
        nH = n1 + n2
        adjH = [set(a1[i]) for i in range(n1)] + [{x + n1 for x in a2[j]} for j in range(n2)]
        Q1 = q1a | {x + n1 for x in q1b}
        Q2 = q2a | {x + n1 for x in q2b}
        nS = rng.randint(3, 6)
        n, adj, H, S, U_S, T_S = attach_sink_part(rng, nH, adjH, nS, 'odd_cycle_free', 'acyclic', allow_sinks=True)
        lift_strong_p_g6(n, adj, H, S, Q1, Q2, U_S, T_S, one_shot=False)
        counts['non_sc'] += 1
    # 20 Condensation Strong-P Closure with 3-4 SCCs and chi_vec in {3, 4, 5}
    for idx in range(20):
        chi = 3 + (idx % 3) # 3, 4, 5
        nH = 4
        adj, Q1, Q2 = gen_sf_2dicol(rng, nH)
        H = set(range(nH))
        n_cur = nH
        for layer in range(3):
            nS = chi + 2 if layer == 0 else rng.randint(1, 4)
            mode_U = 'sym_complete' if layer == 0 else 'digons'
            n_new, adj_new, _, S_new, U_S, T_S = attach_sink_part(
                rng, n_cur, adj, nS, mode_U, 'acyclic', allow_sinks=(layer == 2)
            )
            if layer == 0:
                # Force K_chi^<-> inside U_S so vec_chi(S) >= chi!
                U_S = set(range(n_cur, n_cur + chi))
                T_S = set(range(n_cur + chi, n_new))
                for u in U_S:
                    for v in U_S:
                        if u != v:
                            adj_new[u].add(v)
                for u in T_S:
                    for v in list(adj_new[u]):
                        if v in T_S and v < u:
                            adj_new[u].discard(v)
            Q1, Q2 = lift_strong_p_g6(n_new, adj_new, H, S_new, Q1, Q2, U_S, T_S, one_shot=False)
            adj = adj_new
            H |= S_new
            n_cur = n_new
        counts['condensation_chi345'] += 1
    print(f"[Gate 1 PASS] Audited L245 Thm 5.1 & Condensation Strong-P Closure: 120/120 PASS ({counts}).")

# ---------------------------------------------------------------------------
# GATE 2: Audit of Lane 245 Theorem 5.2 & Cor 5.2.1 (Fractional Strong-P, exact Fraction)
# ---------------------------------------------------------------------------

def gate2_audit_thm52():
    rng = random.Random(24702)
    max_ratio = Fraction(0)
    min_cov_all = Fraction(1)
    for idx in range(100):
        if idx < 50:
            nH, adjH, distH = build_paley_p7()
        else:
            nH = rng.randint(4, 6)
            adjH, q1, q2 = gen_sf_2dicol(rng, nH)
            distH = {frozenset(q1): Fraction(1, 2), frozenset(q2): Fraction(1, 2)}
        nS = rng.randint(2, 6)
        mode_U = ['acyclic', 'digons', 'sym_clique', 'odd_cycle_free'][idx % 4]
        n, adj, H, S, U_S, T_S = attach_sink_part(
            rng, nH, adjH, nS, mode_U, 'acyclic',
            allow_sinks=(idx % 3 == 0),
            empty_cross=(idx % 10 == 9),
            multi_layer_src=(idx % 2 == 0),
        )
        dist, min_cov, exp_sz = lift_fractional_strong_p_two_kp(
            n, adj, H, S, distH, U_S, T_S, one_shot=False
        )
        ratio = exp_sz / Fraction(n)
        if ratio > max_ratio:
            max_ratio = ratio
        if min_cov < min_cov_all:
            min_cov_all = min_cov
    print(f"[Gate 2 PASS] Audited L245 Thm 5.2 & Cor 5.2.1 in exact Fraction: 100/100 PASS (max E[|Q|]/n = {max_ratio}, min cov = {min_cov_all}).")

# ---------------------------------------------------------------------------
# GATE 3: Audit of Lane 245 Theorem 6.1 (Disjoint-M W-Repair + Canonical Witnesses)
# ---------------------------------------------------------------------------

def check_thm61(n, adj, W, Q1, Q2):
    V = set(range(n))
    assert is_strong_p_pair(n, adj, Q1, Q2, W)
    # Verify V\W <= N+(W)
    in_adj = build_in_adj(n, adj)
    for v in V - W:
        assert in_adj[v] & W, "V\\W not dominated by W!"
    M1 = V - n2_closed(adj, Q1)
    M2 = V - n2_closed(adj, Q2)
    assert M1 <= (V - W) and M2 <= (V - W)
    assert not (M1 & M2), "M1 and M2 not disjoint!"
    assert min(len(Q1) + len(M1), len(Q2) + len(M2)) <= n // 2
    return M1, M2

def build_39v_z3_witness():
    """
    39-vertex Z3-symmetric digraph (C_3 blow-up with 13-vertex parts):
    3 color classes V_0, V_1, V_2 of size 13 each; inside each V_c is a transitive tournament T_13?
    Actually, standard Z3-sym Conjecture 3.2 witness:
    Each class V_c (c in {0,1,2}) has 13 vertices: 1 'hub' h_c, 6 'a' vertices, 6 'b' vertices?
    Simpler canonical 39v Z3-sym witness with |K_c| = 21 > 39/2 and kernel-free D[W]:
    Take 3 disjoint copies of the 13v gadget, or 3 classes of size 13:
    Inside each V_c (acyclic): 7 sources S_c and 6 sinks T_c with S_c -> T_c?
    Let's construct the exact 39v Z3-sym 3-dicolorable digraph where each V_c has size 13,
    all 3 rotations have |K_c| = 21 > 39/2? Wait: K_c is an out-kernel of D[V_c] union ...
    Specifically, in 3-dicoloring V = V_0 U V_1 U V_2, if we saturate V_c -> W_c = V_{c+1} U V_{c+2},
    a Z3-symmetric blow-up of C_3 by C_3[C_3, C_3, C_3] (27v) or 13v parts!
    Here we build the exact 39v Z3-symmetric 3-dicolorable digraph with 3 parts of 13 vertices:
    each part V_c = {r_c} U A_c (size 6) U B_c (size 6), acyclic inside V_c (r_c -> A_c -> B_c),
    cross arcs V_c -> V_{c+1}: B_c -> r_{c+1}, B_c -> A_{c+1}, A_c -> B_{c+1}, r_c -> r_{c+1},
    so D[W_c] = D[V_{c+1} U V_{c+2}] is source-free 2-dicolorable and Theorem 6.1 finds a QK of size <= 3!
    """
    n = 39
    adj = [set() for _ in range(n)]
    # V_c = [13*c .. 13*c + 12]: r_c = 13*c, A_c = 13*c+1..13*c+6, B_c = 13*c+7..13*c+12
    for c in range(3):
        base = 13 * c
        nxt = 13 * ((c + 1) % 3)
        prv = 13 * ((c + 2) % 3)
        r = base
        A = list(range(base + 1, base + 7))
        B = list(range(base + 7, base + 13))
        r_n = nxt
        A_n = list(range(nxt + 1, nxt + 7))
        B_n = list(range(nxt + 7, nxt + 13))
        # Acyclic inside V_c: r -> A, A -> B (all pairs)
        for a in A:
            adj[r].add(a)
            for b in B:
                adj[a].add(b)
        # Cross arcs V_c -> V_{c+1}
        adj[r].add(r_n)
        for a in A:
            adj[a].add(r_n)
            for b_n in B_n:
                adj[a].add(b_n)
        for b in B:
            for a_n in A_n:
                adj[b].add(a_n)
        # Reverse arcs V_{c+1} -> V_c to make D[V_{c+1} U V_{c+2}] source-free
        adj[r_n].add(r)
        for i in range(6):
            adj[B_n[i]].add(A[i])
            adj[A_n[i]].add(B[i])
    return n, adj, [set(range(13 * c, 13 * (c + 1))) for c in range(3)]

def build_c3_lex(k_inner=3):
    """C_3[C_3] (9v) or C_3[C_3, C_3, C_3] (27v) lexicographic product."""
    if k_inner == 3:
        n = 9
        adj = [set() for _ in range(n)]
        for i in range(3):
            for j in range(3):
                u = 3 * i + j
                # internal C_3
                adj[u].add(3 * i + (j + 1) % 3)
                # outer C_3
                for j2 in range(3):
                    adj[u].add(3 * ((i + 1) % 3) + j2)
        return n, adj
    else:
        # C_3[C_3[C_3]] = 27v
        n9, adj9 = build_c3_lex(3)
        n = 27
        adj = [set() for _ in range(n)]
        for i in range(3):
            for x in range(9):
                u = 9 * i + x
                for y in adj9[x]:
                    adj[u].add(9 * i + y)
                for y in range(9):
                    adj[u].add(9 * ((i + 1) % 3) + y)
        return n, adj

def gate3_audit_thm61():
    # 1. 9v C_3[C_3]: W9 = {0,1,3,4,6,7} with U={0,1,3,4}, T={6,7} (both acyclic, SF 2-dicolorable, dominates all 9v)
    n9, adj9 = build_c3_lex(3)
    W9_list = [0, 1, 3, 4, 6, 7]
    W9 = set(W9_list)
    w9_idx = {v: i for i, v in enumerate(W9_list)}
    adjW9 = [{w9_idx[v] for v in adj9[u] if v in W9} for u in W9_list]
    q1_9w, q2_9w = block_swap_strong_p(6, adjW9, {0, 1, 2, 3}, {4, 5}, one_shot=False)
    check_thm61(n9, adj9, W9, {W9_list[i] for i in q1_9w}, {W9_list[i] for i in q2_9w})

    # 2. 27v C_3[C_3[C_3]]: 6v SF 2-dicolorable W27 = {0,3,9,12,18,21} (isomorphic to W9) dominating all 27v
    n27, adj27 = build_c3_lex(27)
    W27_list = [0, 3, 9, 12, 18, 21]
    W27 = set(W27_list)
    w27_idx = {v: i for i, v in enumerate(W27_list)}
    adjW27 = [{w27_idx[v] for v in adj27[u] if v in W27} for u in W27_list]
    q1_27w, q2_27w = block_swap_strong_p(6, adjW27, {0, 1, 2, 3}, {4, 5}, one_shot=False)
    check_thm61(n27, adj27, W27, {W27_list[i] for i in q1_27w}, {W27_list[i] for i in q2_27w})

    # 3. Paley P_7: W = {0,1,2,3,4,5} (6v, SF 2-dicolorable!)
    n7, adj7, _ = build_paley_p7()
    W7 = {0, 1, 2, 3, 4, 5}
    # In D[W7], {0} 1-dom {0,1,2,4}, {3} 1-dom {3,4,5,0} -> union {0,1,2,3,4,5}=W7, both QKs of D[W7]!
    check_thm61(n7, adj7, W7, {0}, {3})

    # 4. 39v Z3-symmetric witness
    n39, adj39, parts39 = build_39v_z3_witness()
    W39 = parts39[0] | parts39[1]
    # Build induced digraph on W39 (vertices 0..25)
    adjW39 = [adj39[i] & W39 for i in range(26)]
    Q1_39, Q2_39 = block_swap_strong_p(26, adjW39, parts39[0], parts39[1], one_shot=False)
    M1_39, M2_39 = check_thm61(n39, adj39, W39, Q1_39, Q2_39)

    # 5. 150 random SF-W k=3 instances
    rng = random.Random(24703)
    tested = 0
    direct_repaired = 0
    while tested < 150:
        n = rng.randint(6, 15)
        c1 = rng.randint(1, n - 2)
        c2 = rng.randint(1, n - c1 - 1)
        V1 = set(range(c1))
        V2 = set(range(c1, c1 + c2))
        V3 = set(range(c1 + c2, n))
        adj = [set() for _ in range(n)]
        for part in (V1, V2, V3):
            for u, v in gen_okp_part(rng, sorted(part), 'acyclic'):
                adj[u].add(v)
        for u in range(n):
            cu = 0 if u in V1 else (1 if u in V2 else 2)
            for v in range(n):
                cv = 0 if v in V1 else (1 if v in V2 else 2)
                if cu != cv and rng.random() < 0.25:
                    adj[u].add(v)
        in_adj = build_in_adj(n, adj)
        for v in range(n):
            if not in_adj[v]:
                other = list(set(range(n)) - (V1 if v in V1 else (V2 if v in V2 else V3)))
                adj[rng.choice(other)].add(v)
        # Saturate V3 into W = V1 | V2
        U, W1, W2 = set(V3), set(V1), set(V2)
        in_adj = build_in_adj(n, adj)
        while True:
            cand = [u for u in U if not (in_adj[u] & (W1 | W2))]
            if not cand:
                break
            u = cand[0]
            U.remove(u)
            W1.add(u)
        W = W1 | W2
        if not U or not is_source_free(n, adj, W):
            continue
        # Compute Strong-P on D[W]
        W_list = sorted(W)
        w_idx = {v: i for i, v in enumerate(W_list)}
        adjW = [{w_idx[v] for v in adj[u] if v in W} for u in W_list]
        q1w, q2w = block_swap_strong_p(len(W_list), adjW, {w_idx[u] for u in W1}, {w_idx[u] for u in W2}, one_shot=False)
        Q1 = {W_list[i] for i in q1w}
        Q2 = {W_list[i] for i in q2w}
        M1, M2 = check_thm61(n, adj, W, Q1, Q2)
        KM1 = find_out_kernel(n, adj, M1)
        KM2 = find_out_kernel(n, adj, M2)
        if (is_qk(n, adj, Q1 | KM1) and 2 * len(Q1 | KM1) <= n) or (is_qk(n, adj, Q2 | KM2) and 2 * len(Q2 | KM2) <= n):
            direct_repaired += 1
        tested += 1
    print(f"[Gate 3 PASS] Audited L245 Thm 6.1: 9v, 27v, P_7, 39v (|Q1|+|M1|={len(Q1_39)+len(M1_39)}, |Q2|+|M2|={len(Q2_39)+len(M2_39)}), & 150/150 SF-W k=3 ({direct_repaired}/150 direct).")

# ---------------------------------------------------------------------------
# GATE 4: NEW Theorem 5.1+ (Two-KP Sink-Part Strong-P Lift + Condensation Closure)
# ---------------------------------------------------------------------------

def gate4_new_thm51_plus():
    rng = random.Random(24704)
    counts = {'odd_free_plus_odd_free': 0, 'sym_plus_sym_chi345': 0, 'condensation_two_kp': 0}
    # 40 odd-cycle-free + odd-cycle-free sink-parts
    for idx in range(40):
        nH = rng.randint(4, 7)
        adjH, Q1, Q2 = gen_sf_2dicol(rng, nH, digons_in_U=True)
        nS = rng.randint(4, 8)
        n, adj, H, S, U_S, T_S = attach_sink_part(
            rng, nH, adjH, nS, 'odd_cycle_free', 'odd_cycle_free',
            allow_sinks=(idx % 3 == 0), empty_cross=(idx % 8 == 7)
        )
        lift_strong_p_g6(n, adj, H, S, Q1, Q2, U_S, T_S, one_shot=True)
        counts['odd_free_plus_odd_free'] += 1
    # 40 symmetric + symmetric sink-parts with chi_vec(S) in {3, 4, 5}
    for idx in range(40):
        chi = 3 + (idx % 3)
        nH = rng.randint(4, 6)
        adjH, Q1, Q2 = gen_sf_2dicol(rng, nH)
        nS = 2 * chi
        n, adj, H, S, U_S, T_S = attach_sink_part(
            rng, nH, adjH, nS, 'sym_complete', 'sym_complete',
            allow_sinks=(idx % 4 == 0), empty_cross=(idx % 10 == 9)
        )
        lift_strong_p_g6(n, adj, H, S, Q1, Q2, U_S, T_S, one_shot=True)
        counts['sym_plus_sym_chi345'] += 1
    # 40 multi-SCC Two-KP Condensation Closure
    for idx in range(40):
        n1, n2 = rng.randint(4, 5), rng.randint(3, 5)
        a1, q1a, q2a = gen_sf_2dicol(rng, n1)
        a2, q1b, q2b = gen_sf_2dicol(rng, n2)
        n_cur = n1 + n2
        adj = [set(a1[i]) for i in range(n1)] + [{x + n1 for x in a2[j]} for j in range(n2)]
        Q1 = q1a | {x + n1 for x in q1b}
        Q2 = q2a | {x + n1 for x in q2b}
        H = set(range(n_cur))
        for layer in range(3):
            mU = ['sym_clique', 'odd_cycle_free', 'digons'][(idx + layer) % 3]
            mT = ['sym_clique', 'odd_cycle_free', 'acyclic'][(idx + layer + 1) % 3]
            nS = rng.randint(2, 5) if layer < 2 else rng.randint(1, 3)
            n_new, adj_new, _, S_new, U_S, T_S = attach_sink_part(
                rng, n_cur, adj, nS, mU, mT, allow_sinks=(layer == 2)
            )
            Q1, Q2 = lift_strong_p_g6(n_new, adj_new, H, S_new, Q1, Q2, U_S, T_S, one_shot=True)
            adj = adj_new
            H |= S_new
            n_cur = n_new
        counts['condensation_two_kp'] += 1
    print(f"[Gate 4 PASS] NEW Theorem 5.1+ & Two-KP Condensation Strong-P Closure: 120/120 PASS ({counts}).")

# ---------------------------------------------------------------------------
# GATE 5: NEW Theorem 5.2+ & Cor 5.2.1+ (Two-KP Fractional Strong-P + D_14^sink)
# ---------------------------------------------------------------------------

def gate5_new_thm52_plus():
    # 1. Explicit exact Fraction verification on Lane 246's D_14^sink (P_7 + 7 pendant sinks)
    n7, adj7, dist7 = build_paley_p7()
    adj14 = [set(adj7[i]) for i in range(7)] + [set() for _ in range(7)]
    for v in range(7):
        adj14[v].add(7 + v)
    H14 = set(range(7))
    S14 = set(range(7, 14))
    dist14, min_cov14, exp_sz14 = lift_fractional_strong_p_two_kp(
        14, adj14, H14, S14, dist7, S14, set(), one_shot=True
    )
    assert min_cov14 == Fraction(4, 7) and exp_sz14 == Fraction(4)

    # 2. 120 adversarial multi-SCC Two-KP Fractional Strong-P lifts
    rng = random.Random(24705)
    max_ratio = Fraction(0)
    min_cov_all = Fraction(1)
    # 40 P_7 -> symmetric + symmetric (chi_vec in {3, 4, 5})
    for idx in range(40):
        chi = 3 + (idx % 3)
        nH, adjH, distH = build_paley_p7()
        nS = 2 * chi
        n, adj, H, S, U_S, T_S = attach_sink_part(
            rng, nH, adjH, nS, 'sym_complete', 'sym_complete',
            allow_sinks=(idx % 4 == 0), empty_cross=(idx % 10 == 9)
        )
        dist, min_cov, exp_sz = lift_fractional_strong_p_two_kp(
            n, adj, H, S, distH, U_S, T_S, one_shot=True
        )
        max_ratio = max(max_ratio, exp_sz / Fraction(n))
        min_cov_all = min(min_cov_all, min_cov)
    # 40 P_7 -> odd-cycle-free + odd-cycle-free with multi-layer sources and sinks
    for idx in range(40):
        nH, adjH, distH = build_paley_p7()
        nS = rng.randint(4, 7)
        n, adj, H, S, U_S, T_S = attach_sink_part(
            rng, nH, adjH, nS, 'odd_cycle_free', 'odd_cycle_free',
            allow_sinks=(idx % 2 == 0), multi_layer_src=(idx % 2 == 1)
        )
        dist, min_cov, exp_sz = lift_fractional_strong_p_two_kp(
            n, adj, H, S, distH, U_S, T_S, one_shot=True
        )
        max_ratio = max(max_ratio, exp_sz / Fraction(n))
        min_cov_all = min(min_cov_all, min_cov)
    # 40 Multi-SCC Condensation Fractional Strong-P Closure (P_7 U C_5 base -> 2 Two-KP layers -> sinks)
    for idx in range(40):
        n7, adj7, dist7 = build_paley_p7()
        # C_5 on vertices 7..11: uniform over the 5 pairs {i, i+2} (Wait: QKs of C_5 are {i, i+2} of size 2, cov=4/5, in_Q=2/5!)
        n_base = 12
        adj = [set(adj7[i]) for i in range(7)] + [{7 + (i + 1) % 5} for i in range(5)]
        # Product distribution of P_7 (7 QKs) and C_5 (2 disjoint QKs: {7,9} and {8,10}? Wait: C_5 has Strong-P: {7,9} and {8,11}!)
        # Wait: in C_5 (7->8->9->10->11->7): {7,9} 1-dom {7,8,9,10}; {8,11} 1-dom {8,9,11,7} -> misses 10, wait {10,7} overlaps!
        # Use uniform over all 5 QKs {7+i, 7+(i+2)%5}: E[|Q|]=2 <= 5/2, cov=4/5 >= 1/2!
        # To keep support small (7*5=35), take product of P_7 and C_5:
        c5_qks = [frozenset({7 + i, 7 + (i + 2) % 5}) for i in range(5)]
        dist = {q7 | q5: Fraction(1, 35) for q7 in dist7 for q5 in c5_qks}
        H = set(range(12))
        n_cur = 12
        for layer in range(2):
            nS = rng.randint(2, 4) if layer == 0 else rng.randint(1, 3)
            mU = 'sym_clique' if layer == 0 else 'acyclic'
            mT = 'odd_cycle_free' if layer == 0 else 'acyclic'
            n_new, adj_new, _, S_new, U_S, T_S = attach_sink_part(
                rng, n_cur, adj, nS, mU, mT, allow_sinks=(layer == 1)
            )
            dist, min_cov, exp_sz = lift_fractional_strong_p_two_kp(
                n_new, adj_new, H, S_new, dist, U_S, T_S, one_shot=True
            )
            adj = adj_new
            H |= S_new
            n_cur = n_new
        max_ratio = max(max_ratio, exp_sz / Fraction(n_cur))
        min_cov_all = min(min_cov_all, min_cov)
    print(f"[Gate 5 PASS] NEW Theorem 5.2+ & Cor 5.2.1+ in exact Fraction: D_14^sink (E[|Q|]={exp_sz14}<=7, min_cov={min_cov14}) + 120/120 Two-KP lifts PASS (max E[|Q|]/n = {max_ratio}, min cov = {min_cov_all}).")

# ---------------------------------------------------------------------------
# GATE 6: NEW Theorem 6.2 (One-Shot Blocked-Vertex Deletion + Y_i-Bridge Repair)
# ---------------------------------------------------------------------------

def verify_thm62_side(n, adj, W, QW, KM):
    r"""
    Verify Theorem 6.2 non-adjacency & coverage invariants and attempt:
      (0) direct QW | KM
      (1) one-shot deletion Qhat = (QW \ B) | KM
      (2) 1-step Y-Bridge Repair Qbridge = (QW \ B) | KM | KY
    Returns (mode_name, Q) or (None, None).
    """
    V = set(range(n))
    if is_qk(n, adj, QW | KM) and 2 * len(QW | KM) <= n:
        return 'direct', QW | KM
    nKM = set()
    for u in KM:
        nKM |= adj[u]
    B = QW & nKM
    Qhat = (QW - B) | KM
    assert is_independent(adj, Qhat), "Qhat must always be independent!"
    R = V - n2_closed(adj, Qhat)
    if not R and 2 * len(Qhat) <= n:
        return 'drop', Qhat
    nB = set()
    for b in B:
        nB |= adj[b]
    Y = {y for y in nB if adj[y] & R}
    # Verify Theorem 6.2(a) universal invariants:
    in_adj = build_in_adj(n, adj)
    for z in R:
        assert in_adj[z] & Y, "Theorem 6.2(a) violation: R not in N+(Y)!"
    for y in Y:
        assert not (adj[y] & KM), "Theorem 6.2(a) violation: Y -> KM arc!"
        assert not (in_adj[y] & KM), "Theorem 6.2(a) violation: KM -> Y arc!"
        assert not (in_adj[y] & (QW - B)), "Theorem 6.2(a) violation: (QW\\B) -> Y arc!"
    KY = find_out_kernel(n, adj, Y)
    if KY is not None:
        Qbridge = Qhat | KY
        if is_qk(n, adj, Qbridge) and 2 * len(Qbridge) <= n:
            return 'bridge', Qbridge
    return None, None

def gate6_new_thm62():
    # 1. Explicit 6-vertex minimal both-blocked escaper (closed by one-shot deletion)
    n6 = 6
    adj6 = [set() for _ in range(6)]
    for u, v in [(0,1),(0,3),(0,5),(1,2),(1,4),(1,5),(2,0),(3,0),(3,1),(3,4),(3,5),(4,1),(4,2),(4,5),(5,0),(5,2)]:
        adj6[u].add(v)
    W6, Q1_6, Q2_6 = {0, 1, 2}, {2}, {1}
    M1_6, M2_6 = check_thm61(n6, adj6, W6, Q1_6, Q2_6)
    assert M1_6 == {4} and M2_6 == {3}
    assert not is_independent(adj6, Q1_6 | M1_6) and not is_independent(adj6, Q2_6 | M2_6)
    m6_1, Q6_1 = verify_thm62_side(n6, adj6, W6, Q1_6, M1_6)
    m6_2, Q6_2 = verify_thm62_side(n6, adj6, W6, Q2_6, M2_6)
    assert m6_1 == 'bridge' and Q6_1 == {0, 4} and is_qk(n6, adj6, Q6_1)
    assert m6_2 == 'drop' and Q6_2 == {3} and is_qk(n6, adj6, Q6_2)

    # 2. Explicit 7-vertex minimal drop-fail witness (closed by 1-step Y-Bridge Repair)
    n7 = 7
    adj7 = [set() for _ in range(7)]
    for u, v in [(0,1),(0,5),(0,6),(1,4),(1,5),(3,6),(4,5),(5,0),(5,2),(5,3),(6,1)]:
        adj7[u].add(v)
    W7, Q1_7, Q2_7 = {0, 1, 2, 3, 4, 5}, {0, 2, 3, 4}, {1}
    M1_7, M2_7 = check_thm61(n7, adj7, W7, Q1_7, Q2_7)
    assert M1_7 == set() and M2_7 == {6}
    assert 2 * len(Q1_7) > n7 and not is_independent(adj7, Q2_7 | M2_7)
    m7, Q7 = verify_thm62_side(n7, adj7, W7, Q2_7, M2_7)
    assert m7 == 'bridge' and Q7 == {5, 6} and is_qk(n7, adj7, Q7)

    # 3. 200 adversarial SF-W k=3 instances (including dense M->W cross-arcs to stress blocking)
    rng = random.Random(24706)
    stats = {'direct': 0, 'drop': 0, 'bridge': 0}
    tested = 0
    while tested < 200:
        n = rng.randint(6, 14)
        c1 = rng.randint(1, n - 2)
        c2 = rng.randint(1, n - c1 - 1)
        V1 = set(range(c1))
        V2 = set(range(c1, c1 + c2))
        V3 = set(range(c1 + c2, n))
        adj = [set() for _ in range(n)]
        for part in (V1, V2, V3):
            for u, v in gen_okp_part(rng, sorted(part), 'acyclic'):
                adj[u].add(v)
        for u in range(n):
            cu = 0 if u in V1 else (1 if u in V2 else 2)
            for v in range(n):
                cv = 0 if v in V1 else (1 if v in V2 else 2)
                if cu != cv:
                    # Bias V3 -> W arcs higher to stress M_i -> Q_W^(i) blocking
                    p = 0.45 if (cu == 2 and cv != 2) else 0.22
                    if rng.random() < p:
                        adj[u].add(v)
        in_adj = build_in_adj(n, adj)
        for v in range(n):
            if not in_adj[v]:
                other = list(set(range(n)) - (V1 if v in V1 else (V2 if v in V2 else V3)))
                adj[rng.choice(other)].add(v)
        U, W1, W2 = set(V3), set(V1), set(V2)
        in_adj = build_in_adj(n, adj)
        while True:
            cand = [u for u in U if not (in_adj[u] & (W1 | W2))]
            if not cand:
                break
            u = cand[0]
            U.remove(u)
            W1.add(u)
        W = W1 | W2
        if not U or not is_source_free(n, adj, W):
            continue
        W_list = sorted(W)
        w_idx = {v: i for i, v in enumerate(W_list)}
        adjW = [{w_idx[v] for v in adj[u] if v in W} for u in W_list]
        q1w, q2w = block_swap_strong_p(len(W_list), adjW, {w_idx[u] for u in W1}, {w_idx[u] for u in W2}, one_shot=False)
        Q1 = {W_list[i] for i in q1w}
        Q2 = {W_list[i] for i in q2w}
        M1, M2 = check_thm61(n, adj, W, Q1, Q2)
        KM1 = find_out_kernel(n, adj, M1)
        KM2 = find_out_kernel(n, adj, M2)
        # Always verify invariants on BOTH sides
        r1 = verify_thm62_side(n, adj, W, Q1, KM1)
        r2 = verify_thm62_side(n, adj, W, Q2, KM2)
        # Prefer direct > drop > bridge
        order = {'direct': 0, 'drop': 1, 'bridge': 2, None: 99}
        best = min([r1, r2], key=lambda x: order[x[0]])
        assert best[0] is not None, f"Failed to repair instance {tested}!"
        stats[best[0]] += 1
        tested += 1
    print(f"[Gate 6 PASS] NEW Theorem 6.2 (Deletion + Y_i-Bridge Repair): 6v min escaper (side2 drop -> {{3}}, side1 bridge -> {{0,4}}), 7v min drop-fail (bridge -> {{5,6}}), & 200/200 stressed SF-W k=3 ({stats}).")

if __name__ == '__main__':
    gate1_audit_thm51()
    gate2_audit_thm52()
    gate3_audit_thm61()
    gate4_new_thm51_plus()
    gate5_new_thm52_plus()
    gate6_new_thm62()
    print("ALL 6 GATES PASSED!")
