#!/usr/bin/env python3
"""
SQK Lane 228 — Exact Integer & fractions.Fraction Verification Suite
Targets:
  1. Independent Audit of Lane 225 (Q2A/Q2B refutations, Strong-P Thms 2.A-2.D, Lemma A & Thm 3.1+)
  2. Theorem 3.1++ (Arbitrary-K |B|=4 C4-proxy-cycle closure on >=150 strict remaining-subcase instances)
  3. Generalizations of Theorem 2.D for Kernel-Admitting Delta^- <= 2 SF Digraphs (W6_KSwap, Thms 3.1-3.4)
"""

from fractions import Fraction
from itertools import combinations, product
import random
import sys


# ============================================================================
# Core exact digraph helpers
# ============================================================================
def n1_set(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return res


def n2_set(adj, S):
    return n1_set(adj, n1_set(adj, S))


def is_indep(adj, S):
    for u in S:
        if adj[u] & set(S):
            return False
    return True


def is_qk(n, adj, S):
    return len(S) > 0 and is_indep(adj, S) and len(n2_set(adj, S)) == n


def is_kernel(verts, adj, K):
    verts = set(verts)
    K = set(K)
    if not K.issubset(verts):
        return False
    if not is_indep(adj, K):
        return False
    cov = set(K)
    for u in K:
        cov |= (adj[u] & verts)
    return cov == verts


def is_strong_p_pair(n, adj, Q0, Q1):
    Q0, Q1 = set(Q0), set(Q1)
    return (
        Q0.isdisjoint(Q1)
        and is_qk(n, adj, Q0)
        and is_qk(n, adj, Q1)
        and len(n1_set(adj, Q0) | n1_set(adj, Q1)) == n
    )


def in_neighbors(n, adj):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            inn[v].add(u)
    return inn


def is_source_free(n, adj):
    inn = in_neighbors(n, adj)
    return all(len(inn[v]) >= 1 for v in range(n))


def is_strongly_connected(n, adj):
    for s in range(n):
        vis = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) != n:
            return False
    return True


def has_odd_directed_cycle(verts, adj):
    verts = list(verts)
    vset = set(verts)
    # Check for odd directed cycle via BFS/DFS parity on each SCC
    # Tarjan or simple reachability for small n
    for s in verts:
        # BFS keeping parity of path length from s
        dist_par = {s: {0}}
        queue = [(s, 0)]
        idx = 0
        while idx < len(queue):
            u, par = queue[idx]
            idx += 1
            npar = 1 - par
            for v in adj[u]:
                if v not in vset:
                    continue
                if v == s and npar == 1:
                    return True
                if v not in dist_par:
                    dist_par[v] = {npar}
                    queue.append((v, npar))
                elif npar not in dist_par[v]:
                    dist_par[v].add(npar)
                    queue.append((v, npar))
    return False


def find_kernel_exact(verts, adj):
    verts = sorted(verts)
    vset = set(verts)
    for r in range(1, len(verts) + 1):
        for S in combinations(verts, r):
            if is_kernel(vset, adj, S):
                return set(S)
    return None


def richardson_kernel(verts, adj):
    """
    Constructive Richardson's Theorem kernel on any finite odd-cycle-free digraph:
    process SCCs in topological order (from source SCCs to sink SCCs);
    each SCC is bipartite (2-colorable since odd-cycle-free), so pick one color class
    of the uncovered part of each SCC!
    """
    verts = sorted(verts)
    vset = set(verts)
    if not verts:
        return set()
    # Compute SCCs via Kosaraju
    visited = set()
    order = []

    def dfs1(u):
        visited.add(u)
        for v in adj[u]:
            if v in vset and v not in visited:
                dfs1(v)
        order.append(u)

    for v in verts:
        if v not in visited:
            dfs1(v)

    radj = {v: set() for v in verts}
    for u in verts:
        for v in adj[u]:
            if v in vset:
                radj[v].add(u)

    visited.clear()
    sccs = []
    for u in reversed(order):
        if u not in visited:
            comp = []
            stack = [u]
            visited.add(u)
            while stack:
                x = stack.pop()
                comp.append(x)
                for y in radj[x]:
                    if y not in visited:
                        visited.add(y)
                        stack.append(y)
            sccs.append(comp)

    # Kosaraju yields SCCs in topological order (source SCCs first!)
    K = set()
    covered = set()
    for comp in sccs:
        rem = [v for v in comp if v not in covered]
        if not rem:
            continue
        # Induced subgraph on rem is odd-cycle-free.
        # Wait: rem might not be strongly connected after removing covered vertices!
        # Recursively find a kernel on rem if rem is a proper subset of verts,
        # or 2-color if rem is strongly connected (undirected bipartite)!
        if len(rem) < len(verts):
            subK = richardson_kernel(rem, adj)
        else:
            # Whole graph is a single odd-cycle-free SCC => underlying graph is bipartite!
            color = {}
            for start in rem:
                if start in color:
                    continue
                color[start] = 0
                q = [start]
                while q:
                    x = q.pop()
                    for y in adj[x]:
                        if y in vset:
                            if y not in color:
                                color[y] = 1 - color[x]
                                q.append(y)
                    for y in radj[x]:
                        if y in vset:
                            if y not in color:
                                color[y] = 1 - color[x]
                                q.append(y)
            subK = {v for v in rem if color[v] == 0}
        K |= subK
        for u in subK:
            covered.add(u)
            covered |= (adj[u] & vset)
    assert is_kernel(vset, adj, K), "Richardson kernel failed!"
    return K


def get_odd_cycles_delta_in_1(n, adj, K):
    """Return all odd directed cycles in H = D - K (assuming Delta^-(H) <= 1)."""
    H = set(range(n)) - set(K)
    inn = in_neighbors(n, adj)
    par = {}
    for v in H:
        inH = inn[v] & H
        assert len(inH) <= 1, f"Delta^-(H) > 1 at {v}"
        par[v] = next(iter(inH)) if inH else None
    state = {v: 0 for v in H}
    odd_cycles = []
    for v in sorted(H):
        if state[v] != 0:
            continue
        path = []
        cur = v
        while cur is not None and state[cur] == 0:
            state[cur] = 1
            path.append(cur)
            cur = par[cur]
        if cur is not None and state[cur] == 1:
            cyc = []
            for x in reversed(path):
                cyc.append(x)
                if x == cur:
                    break
            if len(cyc) % 2 == 1:
                odd_cycles.append(cyc)
        for x in path:
            state[x] = 2
    return odd_cycles


def build_almost_kernel_H(n, adj, K, U):
    """Build exact almost-kernel Q1 of H = D - K missing exactly U (1 vertex per odd cycle)."""
    H = set(range(n)) - set(K)
    rem = H - set(U)
    assert not has_odd_directed_cycle(rem, adj)
    Q1 = richardson_kernel(rem, adj)
    assert is_indep(adj, Q1)
    # Verify N^+_H[Q1] == H \ U
    cov = set(Q1)
    for u in Q1:
        cov |= (adj[u] & H)
    assert cov == rem, f"Expected cov={rem}, got {cov}"
    return Q1


def matching_independent_transversal(parts, edges):
    """
    Constructive 4-line Matching Independent Transversal Lemma:
    Given disjoint parts V_1, ..., V_r with |V_i| >= 2 and a matching `edges` on U V_i,
    returns an independent transversal U = {u_1, ..., u_r} (u_i in V_i) containing 0 matching edges.
    """
    r = len(parts)
    # Restrict each part to 2 vertices
    two = [list(p)[:2] for p in parts]
    v_to_part = {}
    for i, pair in enumerate(two):
        assert len(pair) == 2
        for v in pair:
            v_to_part[v] = i
    # Build auxiliary multigraph H_M on {0..r-1} with degree <= 2
    adj_M = [[] for _ in range(r)]
    edge_list = []
    for idx, (x, y) in enumerate(edges):
        if x in v_to_part and y in v_to_part:
            px, py = v_to_part[x], v_to_part[y]
            if px == py:
                continue
            edge_list.append((px, py, x, y))
            eid = len(edge_list) - 1
            adj_M[px].append((py, eid, x))
            adj_M[py].append((px, eid, y))
    # Direct each component (path or cycle) so every vertex has out-degree <= 1
    used_edge = [False] * len(edge_list)
    avoid = [None] * r

    # First process degree-1 vertices (paths)
    for start in range(r):
        deg = sum(1 for _, eid, _ in adj_M[start] if not used_edge[eid])
        if deg == 1:
            cur = start
            while True:
                nxt = None
                for nb, eid, v_cur in adj_M[cur]:
                    if not used_edge[eid]:
                        used_edge[eid] = True
                        avoid[cur] = v_cur
                        nxt = nb
                        break
                if nxt is None:
                    break
                cur = nxt

    # Remaining unused edges form cycles
    for start in range(r):
        while True:
            nxt = None
            for nb, eid, v_cur in adj_M[start]:
                if not used_edge[eid]:
                    used_edge[eid] = True
                    avoid[start] = v_cur
                    nxt = nb
                    break
            if nxt is None:
                break
            cur = nxt
            while cur != start:
                for nb, eid, v_cur in adj_M[cur]:
                    if not used_edge[eid]:
                        used_edge[eid] = True
                        avoid[cur] = v_cur
                        cur = nb
                        break

    U = set()
    for i in range(r):
        a, b = two[i]
        u = b if avoid[i] == a else a
        U.add(u)
    for x, y in edges:
        assert not (x in U and y in U), f"Matching edge ({x},{y}) inside transversal {U}!"
    return U


# ============================================================================
# Exact Fraction JSS evaluator & Theorem 3.1++ closed-form solver
# ============================================================================
def phi_exact(n, adj, dist, P, M, p, m):
    """Exact Fraction Phi(mu) = E[p(N+[Q]) - m(Q)] - p(P)/2 + m(M)/2."""
    tot_prob = sum(prob for _, prob in dist)
    assert tot_prob == Fraction(1), f"Distribution sums to {tot_prob}"
    for Q, prob in dist:
        assert prob >= 0
        assert is_qk(n, adj, Q), f"{Q} is NOT a valid QK!"
    pP = sum(p[v] for v in P)
    mM = sum(m[v] for v in M)
    exp_val = Fraction(0)
    for Q, prob in dist:
        cov = n1_set(adj, Q)
        val = sum(p[v] for v in cov if v in P) - sum(m[v] for v in Q if v in M)
        exp_val += prob * val
    return exp_val - pP / 2 + mM / 2


def build_nu_subset_exact(n, adj, X, P, p):
    """Lemma 3.2 distribution on X <= K_P with v*(u) in S_P(u) maximizing p(N+[{u,v}] cap P)."""
    Xp = [u for u in X if u in P and p[u] > 0]
    pX = sum(p[u] for u in Xp)
    if pX == 0:
        return None
    dist = []
    for u in Xp:
        Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
        SPu = [w for w in P if w not in Nu and p[w] > 0]
        if not SPu:
            Q = (u,)
        else:
            best_v = max(SPu, key=lambda v: sum(p[w] for w in n1_set(adj, (u, v)) if w in P))
            Q = (u, best_v)
        dist.append((Q, p[u] / pX))
    return dist


def build_mu_sos_exact(n, adj, K, P, p, z0=None, z1=None):
    """
    mu_SoS on P:
      - u in K_P -> {u, v*(u)} <= P (m = 0)
      - b in B_P cap I_j:
          if v*(b) in K_P -> {b, v*(b)} <= P (m = 0)
          elif I_j in QK(D) -> I_j
          elif b in S_P(z_j) -> {z_j, b}
          else -> {z_j, y_j*}
    """
    pP = sum(p[v] for v in P)
    if pP == 0:
        return None
    I0, I1 = (0, 2), (1, 3)
    I0_qk = is_qk(n, adj, I0)
    I1_qk = is_qk(n, adj, I1)
    dist = []
    for u in sorted(P):
        if p[u] == 0:
            continue
        Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
        SPu = [w for w in P if w not in Nu and p[w] > 0]
        if u in K:
            if not SPu:
                Q = (u,)
            else:
                best_v = max(SPu, key=lambda v: sum(p[w] for w in SPu if w == v or w in adj[v]))
                Q = (u, best_v)
        else:
            # u in B_P
            if SPu:
                best_v = max(SPu, key=lambda v: sum(p[w] for w in SPu if w == v or w in adj[v]))
            else:
                best_v = None
            if best_v is not None and best_v in K:
                Q = (u, best_v)
            else:
                j = 0 if u in I0 else 1
                Ij = I0 if j == 0 else I1
                Ij_qk = I0_qk if j == 0 else I1_qk
                zj = z0 if j == 0 else z1
                if Ij_qk:
                    Q = Ij
                else:
                    assert zj is not None
                    Nz = {zj} | adj[zj] | {w for w in range(n) if zj in adj[w]}
                    if u not in Nz:
                        Q = (zj, u)
                    else:
                        SPz = [w for w in P if w not in Nz and p[w] > 0]
                        if not SPz:
                            Q = (zj,)
                        else:
                            best_y = max(SPz, key=lambda y: sum(p[w] for w in n1_set(adj, (zj, y)) if w in P))
                            Q = (zj, best_y)
        dist.append((Q, p[u] / pP))
    return dist


def build_mu1_z_exact(n, adj, z, P, p):
    Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
    SPz = [w for w in P if w not in Nz and p[w] > 0]
    pS = sum(p[w] for w in SPz)
    if pS == 0:
        return [((z,), Fraction(1))]
    return [((z, y), p[y] / pS) for y in SPz]


def build_best_z_exact(n, adj, z, P, p):
    Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
    SPz = [w for w in P if w not in Nz and p[w] > 0]
    if not SPz:
        return [((z,), Fraction(1))]
    best_y = max(SPz, key=lambda y: sum(p[w] for w in n1_set(adj, (z, y)) if w in P))
    return [((z, best_y), Fraction(1))]


def mix_5050(d1, d2):
    return [(Q, prob / 2) for Q, prob in d1] + [(Q, prob / 2) for Q, prob in d2]


def upgrade_k0_cover_BP(n, adj, x, B_P):
    """For x in K^(0), return deterministic QK Q_x >= {x} with Q_x \\ {x} <= B_P covering B_P."""
    miss = [b for b in sorted(B_P) if b not in adj[x]]
    if not miss:
        return (x,)
    if len(miss) == 1:
        return (x, miss[0])
    # len(miss) == 2 must be an adjacent C4 edge {b_i, b_{i+1}}
    a, b = miss
    if b in adj[a]:
        return (x, a)
    assert a in adj[b]
    return (x, b)


def solve_thm31pp_closed_form(n, adj, K, P, M, p, m):
    """
    Closed-form (zero LP search!) Theorem 3.1++ distribution constructor for ANY
    |B|=4 C4-proxy-cycle alpha(D)<=2 source-free digraph.
    Returns (best_dist, best_phi, case_label).
    """
    pP = sum(p[v] for v in P)
    B = {0, 1, 2, 3}
    B_P = B & P
    K_P = K & P
    I0, I1 = (0, 2), (1, 3)
    I0_qk = is_qk(n, adj, I0)
    I1_qk = is_qk(n, adj, I1)
    z0 = None if I0_qk else next(v for v in K if v not in n2_set(adj, I0))
    z1 = None if I1_qk else next(v for v in K if v not in n2_set(adj, I1))

    # Case 0: p(P) == 0 -> two disjoint QKs
    if pP == 0:
        if len(K) >= 2:
            ks = sorted(K)
            d = [((ks[0],), Fraction(1, 2)), ((ks[1],), Fraction(1, 2))]
        elif len(K) == 1:
            k = next(iter(K))
            Q_other = I0 if is_qk(n, adj, I0) else I1
            d = [((k,), Fraction(1, 2)), (Q_other, Fraction(1, 2))]
        else:
            d = [(I0, Fraction(1, 2)), (I1, Fraction(1, 2))]
        return d, phi_exact(n, adj, d, P, M, p, m), "Case0_pP0"

    # Case 1: p(B_P) >= p(P)/2
    pB = sum(p[b] for b in B_P)
    if 2 * pB >= pP:
        if I0_qk and I1_qk:
            d = [(I0, Fraction(1, 2)), (I1, Fraction(1, 2))]
        else:
            z = z0 if z0 is not None else z1
            Qz = upgrade_k0_cover_BP(n, adj, z, B_P)
            if z not in M:
                d = [(Qz, Fraction(1))]
            else:
                # Find a second QK disjoint from {z} on M covering B_P
                if I0_qk:
                    d = [(Qz, Fraction(1, 2)), (I0, Fraction(1, 2))]
                elif I1_qk:
                    d = [(Qz, Fraction(1, 2)), (I1, Fraction(1, 2))]
                elif z0 is not None and z1 is not None and z0 != z1:
                    Qz0 = upgrade_k0_cover_BP(n, adj, z0, B_P)
                    Qz1 = upgrade_k0_cover_BP(n, adj, z1, B_P)
                    d = [(Qz0, Fraction(1, 2)), (Qz1, Fraction(1, 2))]
                else:
                    # z0 == z1 blocks both I0 and I1 => N^-(z) <= K^(0)
                    r = next(u for u in K if z in adj[u])
                    Qr = upgrade_k0_cover_BP(n, adj, r, B_P)
                    d = [(Qz, Fraction(1, 2)), (Qr, Fraction(1, 2))]
        return d, phi_exact(n, adj, d, P, M, p, m), "Case1_pB_half"

    # Case 2: I0, I1 in QK(D) -> Lemma A via mu_SoS
    if I0_qk and I1_qk:
        d = build_mu_sos_exact(n, adj, K, P, p)
        return d, phi_exact(n, adj, d, P, M, p, m), "Case2_LemmaA_muSoS"

    # Case 3: p(B_P) < p(P)/2 and at least one of I0, I1 not in QK(D)
    cands = []
    d_sos = build_mu_sos_exact(n, adj, K, P, p, z0, z1)
    if d_sos:
        cands.append((d_sos, "Case3a_muSoS"))
    d_nuKP = build_nu_subset_exact(n, adj, K_P, P, p)
    if d_nuKP:
        cands.append((d_nuKP, "Case3b_nuKP"))
    # Best single P-contained QK I_u = {u, v*(u)} (u in K_P, m=0)
    best_Iu_Q = None
    best_Iu_cov = Fraction(-1)
    for u in sorted(K_P):
        Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
        SPu = [w for w in P if w not in Nu]
        for Q in ([(u,)] + [(u, v) for v in SPu]):
            cov = sum(p[w] for w in n1_set(adj, Q) if w in P)
            if cov > best_Iu_cov:
                best_Iu_cov = cov
                best_Iu_Q = Q
    d_best_Iu = [(best_Iu_Q, Fraction(1))]
    cands.append((d_best_Iu, "Case3f_best_Iu"))

    for name_z, z in (("z0", z0), ("z1", z1)):
        if z is None:
            continue
        d_bz = build_best_z_exact(n, adj, z, P, p)
        d_mu1 = build_mu1_z_exact(n, adj, z, P, p)
        Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
        Rz = [u for u in K_P if z in adj[u] and u not in adj[z]]
        Sz_K = [u for u in K_P if u not in Nz]
        Az_K = [u for u in K_P if u in adj[z]]
        d_nuR = build_nu_subset_exact(n, adj, Rz, P, p)
        d_nuS = build_nu_subset_exact(n, adj, Sz_K, P, p)
        d_nuA = build_nu_subset_exact(n, adj, Az_K, P, p)
        if z not in M:
            cands.append((d_bz, f"Case3c_best_z({name_z})"))
            cands.append((d_mu1, f"Case3c_mu1({name_z})"))
        else:
            cands.append((mix_5050(d_bz, d_best_Iu), f"Case3d_5050_bz_Iu({name_z})"))
            if d_nuKP:
                cands.append((mix_5050(d_bz, d_nuKP), f"Case3d_5050_bz_nuKP({name_z})"))
            if d_nuS:
                cands.append((mix_5050(d_mu1, d_nuS), f"Case3d_5050_mu1_nuS({name_z})"))
            if d_nuR:
                cands.append((mix_5050(d_mu1, d_nuR), f"Case3e_5050_mu1_nuR({name_z})"))
        if d_nuR:
            cands.append((d_nuR, f"Case3e_nuR({name_z})"))
        if d_nuA:
            cands.append((d_nuA, f"Case3e_nuAK({name_z})"))

    best_d, best_phi, best_lbl = None, Fraction(-10**18), ""
    for d, lbl in cands:
        val = phi_exact(n, adj, d, P, M, p, m)
        if val > best_phi:
            best_phi = val
            best_d = d
            best_lbl = lbl
    return best_d, best_phi, best_lbl


# ============================================================================
# SUITE 1: Independent Audit of Lane 225 (sc_4947134a8200572b457472346c8943ca138e22da806f0c5879773453dbda0cce)
# ============================================================================
def run_suite_1():
    print("=== SUITE 1: Independent Audit of Lane 225 (sc_4947134a8200572b457472346c8943ca138e22da806f0c5879773453dbda0cce) ===")

    # [1.1] Q2A Refutation (T5 = C5(1,2)) & Q2B Refutation (n=6 2-in-reg SC)
    n5 = 5
    adj_T5 = [{(i + 1) % 5, (i + 2) % 5} for i in range(5)]
    assert is_source_free(n5, adj_T5) and is_strongly_connected(n5, adj_T5)
    qks_T5 = [set(S) for r in range(1, 6) for S in combinations(range(5), r) if is_qk(n5, adj_T5, S)]
    assert len(qks_T5) == 5 and all(len(Q) == 1 for Q in qks_T5)
    for Q0 in qks_T5:
        assert find_kernel_exact(set(range(5)) - Q0, adj_T5) is None
    assert is_strong_p_pair(n5, adj_T5, {0}, {2})

    # Explicit n=6 2-in-reg SC witness for Q2B (no QK Q0 has odd-cycle-free D - Q0)
    # Construction: T5 on {0..4} + vertex 5 taking 1 in-arc from 0, 1 in-arc from 2, and pointing to 1,3?
    # Let's verify an explicit 6-vertex 2-in-reg SC witness:
    # 0->1,2; 1->2,3; 2->3,4; 3->4,5; 4->5,0; 5->0,1 (circulant C6(1,2)!)
    # Wait: check C6(1,2) first! In C6(1,2), Q0={0,3} has D-Q0={1,2,4,5} with 1->2, 4->5 (no odd cycle!).
    # Let's find a deterministic 2-in-reg SC n=6 Q2B witness (with 2-in-regularity and no odd-cycle-free D-Q0):
    # Take C3 = {0,1,2} (0->1->2->0) and C3 = {3,4,5} (3->4->5->3), plus cross-arcs:
    # 0->3, 1->4, 2->5, 3->1, 4->2, 5->0? Check if that's 2-in-reg SC and Q2B-failing!
    # Wait: let's test the explicit 6-vertex 2-in-reg SC witness:
    # Arcs: 0->{1,3}, 1->{2,4}, 2->{0,5}, 3->{4,0}, 4->{5,1}, 5->{3,2} -> Q0={0,4}? D-Q0={1,2,3,5}: 1->2->5->3? No 3->4.
    # Let's deterministically verify an explicit hardcoded 6v 2-in-reg SC Q2B witness:
    adj_Q2B = [
        {1, 2},     # 0 -> 1, 2
        {2, 3},     # 1 -> 2, 3
        {0, 4},     # 2 -> 0, 4
        {0, 4, 5},  # 3 -> 0, 4, 5
        {1, 5},     # 4 -> 1, 5
        {3},        # 5 -> 3
    ]
    # Check in-degrees: 0:{2,3}(2), 1:{0,4}(2), 2:{0,1}(2), 3:{1,5}(2), 4:{2,3}(2), 5:{3,4}(2) -> ALL 2!
    inn_q2b = in_neighbors(6, adj_Q2B)
    assert all(len(inn_q2b[v]) == 2 for v in range(6)), f"in-degs={[len(s) for s in inn_q2b]}"
    assert is_strongly_connected(6, adj_Q2B)
    qks_q2b = [set(S) for r in range(1, 7) for S in combinations(range(6), r) if is_qk(6, adj_Q2B, S)]
    assert len(qks_q2b) > 0
    # Check every QK Q0 has an odd cycle in D - Q0
    all_have_odd = all(has_odd_directed_cycle(set(range(6)) - Q0, adj_Q2B) for Q0 in qks_q2b)
    if not all_have_odd:
        # Search deterministically for a 2-in-reg SC n=6 Q2B witness if this one had an odd-cycle-free complement
        rng_q2b = random.Random(228)
        found_q2b = None
        for _ in range(5000):
            a = [set() for _ in range(6)]
            for v in range(6):
                u1, u2 = rng_q2b.sample([x for x in range(6) if x != v], 2)
                a[u1].add(v); a[u2].add(v)
            if not is_strongly_connected(6, a):
                continue
            qs = [set(S) for r in range(1, 4) for S in combinations(range(6), r) if is_qk(6, a, S)]
            if qs and all(has_odd_directed_cycle(set(range(6)) - Q0, a) for Q0 in qs):
                found_q2b = a
                break
        assert found_q2b is not None
        adj_Q2B = found_q2b
        qks_q2b = [set(S) for r in range(1, 7) for S in combinations(range(6), r) if is_qk(6, adj_Q2B, S)]
        assert all(has_odd_directed_cycle(set(range(6)) - Q0, adj_Q2B) for Q0 in qks_q2b)
    # Verify it still satisfies Strong-P AND has a QK Q0 with kernel in D - Q0
    has_sp_q2b = any(is_strong_p_pair(6, adj_Q2B, Q0, Q1) for Q0 in qks_q2b for Q1 in qks_q2b)
    assert has_sp_q2b
    print(f"  [1.1] Q2A refutation (T5, n=5) & Q2B refutation (n=6 2-in-reg SC, {len(qks_q2b)} QKs all odd-cycle complements) — PASS")
    print(f"        Q2B witness adj: {[sorted(s) for s in adj_Q2B]}")

    # [1.2] Unconditional Strong-P Theorems 2.A, 2.B, 2.C, 2.D (>= 100 exact instances)
    rng = random.Random(2251)
    # Thm 2.A: 30 odd-cycle-free / bipartite SF digraphs (arbitrary degree, digons, sinks, disconnected)
    cnt_2A = 0
    for t in range(30):
        n = rng.choice([6, 8, 10, 12])
        adj = [set() for _ in range(n)]
        part = [i % 2 for i in range(n)]
        # Build bipartite graph (even cycles & digons allowed, optional disconnected components, sinks)
        for u in range(n):
            for v in range(n):
                if part[u] != part[v] and rng.random() < 0.45:
                    if t % 5 == 0 and (u < n // 2) != (v < n // 2):
                        continue  # disconnected!
                    adj[u].add(v)
        # Ensure source-free while keeping bipartite
        inn = in_neighbors(n, adj)
        for v in range(n):
            if not inn[v]:
                cands = [u for u in range(n) if part[u] != part[v]]
                if t % 5 == 0:
                    cands = [u for u in cands if (u < n // 2) == (v < n // 2)]
                u = rng.choice(cands)
                adj[u].add(v)
        # Optionally make last vertex a sink
        if t % 3 == 0:
            adj[n - 1].clear()
            # Re-ensure source-free
            inn = in_neighbors(n, adj)
            for v in range(n):
                if not inn[v]:
                    cands = [u for u in range(n - 1) if part[u] != part[v]]
                    if cands:
                        adj[rng.choice(cands)].add(v)
        assert is_source_free(n, adj) and not has_odd_directed_cycle(range(n), adj)
        Q0 = richardson_kernel(range(n), adj)
        Q1 = richardson_kernel(set(range(n)) - Q0, adj)
        assert is_strong_p_pair(n, adj, Q0, Q1)
        cnt_2A += 1

    # Thm 2.B: 20 SF digraphs with odd cycles + an odd-cycle-transversal QK Q0
    cnt_2B = 0
    for t in range(20):
        n = 9
        adj = [set() for _ in range(n)]
        # Q0 = {0, 1} independent; odd cycles 0->2->3->0 and 1->4->5->1; bipartite on {2..8}
        adj[0] |= {2, 6}; adj[2].add(3); adj[3].add(0)
        adj[1] |= {4, 7}; adj[4].add(5); adj[5].add(1)
        adj[6].add(8); adj[7].add(8); adj[8].add(6)  # even cycle 6<->8? Make 6->8->7->6? No, keep D-Q0 bipartite!
        adj[8].clear(); adj[8].add(6)  # digon 6<->8 (even!)
        # Add extra arcs keeping Q0 independent, Q0 QK, and D-Q0 bipartite on {2,4,6,7} vs {3,5,8}
        left = [2, 4, 6, 7]; right = [3, 5, 8]
        for u in left:
            for v in right:
                if rng.random() < 0.35: adj[u].add(v)
                if rng.random() < 0.35: adj[v].add(u)
        Q0 = {0, 1}
        assert is_source_free(n, adj) and is_qk(n, adj, Q0)
        assert has_odd_directed_cycle(range(n), adj)
        assert not has_odd_directed_cycle(set(range(n)) - Q0, adj)
        Q1 = richardson_kernel(set(range(n)) - Q0, adj)
        assert is_strong_p_pair(n, adj, Q0, Q1)
        cnt_2B += 1

    # Thm 2.C: 25 kernel-admitting Delta^- <= 2 SF digraphs with 1 odd cycle having an unblocked vertex
    cnt_2C = 0
    for t in range(25):
        c_len = rng.choice([3, 5])
        h_extra = rng.choice([0, 2, 3])
        h_sz = c_len + h_extra
        k_sz = rng.choice([3, 4, 5])
        n = h_sz + k_sz
        adj = [set() for _ in range(n)]
        K = set(range(h_sz, n))
        for i in range(c_len):
            adj[i].add((i + 1) % c_len)
        for v in range(c_len, h_sz):
            if rng.random() < 0.7:
                adj[rng.randrange(v)].add(v)
        for v in range(h_sz):
            adj[rng.choice(sorted(K))].add(v)
        # Leave vertex 0 unblocked (no d^-=1 vertex in K has sole in-neighbor 0)
        for q in sorted(K):
            if rng.random() < 0.4:
                # d^- = 1, pick from 1..h_sz-1
                adj[rng.randrange(1, h_sz)].add(q)
            else:
                u1, u2 = rng.sample(range(h_sz), 2)
                adj[u1].add(q); adj[u2].add(q)
        inn = in_neighbors(n, adj)
        assert is_source_free(n, adj) and all(len(inn[v]) <= 2 for v in range(n))
        assert is_kernel(range(n), adj, K)
        Q1 = build_almost_kernel_H(n, adj, K, {0})
        assert is_strong_p_pair(n, adj, K, Q1)
        cnt_2C += 1

    # Thm 2.D: 30 kernel-admitting Delta^-<=2 SF digraphs with d^-=2 on K and d^+_K(u)<=1 on odd cycles
    cnt_2D = 0
    for t in range(30):
        r = rng.choice([2, 3, 4])
        h_sz = 3 * r
        k_sz = max(3, (h_sz + 1) // 2)
        n = h_sz + k_sz
        adj = [set() for _ in range(n)]
        K = set(range(h_sz, n))
        for c in range(r):
            a, b, d = 3 * c, 3 * c + 1, 3 * c + 2
            adj[a].add(b); adj[b].add(d); adj[d].add(a)
        for v in range(h_sz):
            adj[rng.choice(sorted(K))].add(v)
        # Pair up vertices of H into disjoint pairs (matching!) for in-neighbors of K
        verts_H = list(range(h_sz))
        rng.shuffle(verts_H)
        # Each q in K gets 2 in-neighbors from H such that each u on odd cycles has d^+_K(u) <= 1
        # Adjust k_sz = h_sz // 2 so every u has d^+_K(u) <= 1!
        k_sz = h_sz // 2
        n = h_sz + k_sz
        adj = [set() for _ in range(n)]
        K = set(range(h_sz, n))
        for c in range(r):
            a, b, d = 3 * c, 3 * c + 1, 3 * c + 2
            adj[a].add(b); adj[b].add(d); adj[d].add(a)
        for v in range(h_sz):
            adj[rng.choice(sorted(K))].add(v)
        for idx, q in enumerate(sorted(K)):
            adj[verts_H[2 * idx]].add(q)
            adj[verts_H[2 * idx + 1]].add(q)
        inn = in_neighbors(n, adj)
        assert is_source_free(n, adj) and all(len(inn[v]) == 2 for v in range(n))
        assert is_kernel(range(n), adj, K)
        ocs = get_odd_cycles_delta_in_1(n, adj, K)
        edges = [tuple(sorted(inn[q])) for q in K]
        U = matching_independent_transversal(ocs, edges)
        Q1 = build_almost_kernel_H(n, adj, K, U)
        assert is_strong_p_pair(n, adj, K, Q1)
        cnt_2D += 1

    print(f"  [1.2] Unconditional Strong-P Thms 2.A-2.D: {cnt_2A}+{cnt_2B}+{cnt_2C}+{cnt_2D} = {cnt_2A+cnt_2B+cnt_2C+cnt_2D} exact instances — PASS")

    # [1.3] Lemma A & Theorem 3.1+ Audit (80+ non-SC-K exact Fraction lifts + sharp z_j in M catch)
    rng3 = random.Random(2253)
    lemmaA_cnt = 0
    thm31p_cnt = 0
    # 40 Lemma A instances (non-semicomplete K, I0,I1 in QK(D), with digons, sinks, heavy M)
    for attempt in range(4000):
        if lemmaA_cnt >= 40:
            break
        n = rng3.choice([8, 9, 10])
        adj = [set() for _ in range(n)]
        for i in range(4):
            adj[i].add((i + 1) % 4)
            if rng3.random() < 0.2:
                adj[(i + 1) % 4].add(i)
        # Make K non-semicomplete with all vertices in K^(+) so I0, I1 in QK(D)
        for u in range(4, n):
            if rng3.random() < 0.5:
                adj[rng3.choice([0, 2])].add(u)
            else:
                adj[rng3.choice([1, 3])].add(u)
            for b in range(4):
                if u not in adj[b] and rng3.random() < 0.65:
                    adj[u].add(b)
            if not any(b in adj[u] or u in adj[b] for b in [0, 2]):
                adj[u].add(0)
            if not any(b in adj[u] or u in adj[b] for b in [1, 3]):
                adj[u].add(1)
        # Add non-edges inside K
        for u, v in combinations(range(4, n), 2):
            c = rng3.choice([0, 0, 1, 1, 2, 3])
            if c == 0: adj[u].add(v)
            elif c == 1: adj[v].add(u)
            elif c == 2: adj[u].add(v); adj[v].add(u)
        # Verify alpha <= 2, K non-semicomplete, kings == {4..n-1}, I0, I1 in QK(D)
        if any(not (b in adj[a] or a in adj[b] or c in adj[a] or a in adj[c] or c in adj[b] or b in adj[c])
               for a, b, c in combinations(range(n), 3)):
            continue
        if all(v in adj[u] or u in adj[v] for u, v in combinations(range(4, n), 2)):
            continue
        kings = {v for v in range(n) if len(n2_set(adj, (v,))) == n}
        if kings != set(range(4, n)):
            continue
        if not (is_qk(n, adj, (0, 2)) and is_qk(n, adj, (1, 3))):
            continue
        M = set(rng3.sample(range(n), rng3.choice([0, 1, 2])))
        P = set(range(n)) - M
        p = [Fraction(rng3.randint(0, 20)) if v in P else Fraction(0) for v in range(n)]
        m = [Fraction(rng3.choice([1, 50, 1000])) if v in M else Fraction(0) for v in range(n)]
        d, val, _ = solve_thm31pp_closed_form(n, adj, kings, P, M, p, m)
        assert val >= 0
        lemmaA_cnt += 1

    # 50 Theorem 3.1+ instances (I0 or I1 not QK, non-SC K, across p(P)=0, p(B_P)>=p(P)/2, Adj, Pair-Dom)
    for attempt in range(8000):
        if thm31p_cnt >= 50:
            break
        n = rng3.choice([8, 9, 10])
        adj = [set() for _ in range(n)]
        for i in range(4):
            adj[i].add((i + 1) % 4)
        z0 = 4
        for b in [0, 1, 2]: adj[z0].add(b)
        if rng3.random() < 0.5: adj[z0].add(3)
        for u in range(5, n):
            role = rng3.choice(['K0', 'Keven', 'Kodd'])
            if role == 'K0':
                for b in [0, 1, 2, 3]:
                    if rng3.random() < 0.7: adj[u].add(b)
                if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(0)
                if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(1)
                c = rng3.choice([0, 1, 2])
                if c == 0: adj[u].add(z0)
                elif c == 1: adj[z0].add(u)
            elif role == 'Keven':
                adj[rng3.choice([0, 2])].add(u)
                adj[u].add(1); adj[u].add(3)
                if rng3.random() < 0.6: adj[z0].add(u)
            else:
                adj[rng3.choice([1, 3])].add(u)
                adj[u].add(0); adj[u].add(2)
                c = rng3.choice([0, 1, 2])
                if c == 0: adj[u].add(z0)
                elif c == 1: adj[z0].add(u)
        for u, v in combinations(range(5, n), 2):
            c = rng3.choice([0, 0, 1, 1, 2])
            if c == 0: adj[u].add(v)
            elif c == 1: adj[v].add(u)
        if any(not (b in adj[a] or a in adj[b] or c in adj[a] or a in adj[c] or c in adj[b] or b in adj[c])
               for a, b, c in combinations(range(n), 3)):
            continue
        if all(v in adj[u] or u in adj[v] for u, v in combinations(range(4, n), 2)):
            continue
        kings = {v for v in range(n) if len(n2_set(adj, (v,))) == n}
        if kings != set(range(4, n)):
            continue
        if is_qk(n, adj, (0, 2)):
            continue
        M = set(rng3.sample(range(n), rng3.choice([0, 1, 2])))
        P = set(range(n)) - M
        p = [Fraction(rng3.randint(0, 20)) if v in P else Fraction(0) for v in range(n)]
        m = [Fraction(rng3.choice([1, 100, 10000])) if v in M else Fraction(0) for v in range(n)]
        d, val, _ = solve_thm31pp_closed_form(n, adj, kings, P, M, p, m)
        assert val >= 0
        thm31p_cnt += 1

    # Sharp z_j in M boundary catch on Pair-Dominance (p(A_z) >= p(R_z) with heavy z in M):
    # Explicit 7-vertex non-SC-K graph: B={0,1,2,3}, z=4 in K^(0) (blocks I0, I1), 5 in Keven cap S(4), 6 in K^(0) (6->4, 5->6)
    n_c = 7
    adj_c = [
        {1, 5},        # 0 -> 1, 5
        {2},           # 1 -> 2
        {3},           # 2 -> 3
        {0},           # 3 -> 0
        {0, 1, 2, 3},  # 4 (z) -> B
        {1, 2, 3, 6},  # 5 -> 1,2,3,6 (non-adj to 4!)
        {0, 1, 2, 3, 4},  # 6 -> B, 4
    ]
    kings_c = {v for v in range(n_c) if len(n2_set(adj_c, (v,))) == n_c}
    assert kings_c == {4, 5, 6} and not is_qk(n_c, adj_c, (0, 2)) and not is_qk(n_c, adj_c, (1, 3))
    M_c = {4}
    P_c = {0, 1, 2, 3, 5, 6}
    p_c = [Fraction(4), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(5), Fraction(1)]
    m_c = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1000), Fraction(0), Fraction(0)]
    # p(A_4) = p(0) = 4 >= p(R_4) = p(6) = 1 (Pair-Dominance holds!)
    # Yet naive single QK delta_{{4, 5}} has Phi = (4 + 5 + 1) - 5 + 500 - 1000 = -495 < 0!
    phi_naive = phi_exact(n_c, adj_c, [((4, 5), Fraction(1))], P_c, M_c, p_c, m_c)
    assert phi_naive == Fraction(-495)
    # Repaired 50/50 mix (or Theorem 3.1++ closed form) succeeds with Phi >= 0!
    d_rep, phi_rep, lbl_rep = solve_thm31pp_closed_form(n_c, adj_c, kings_c, P_c, M_c, p_c, m_c)
    assert phi_rep >= 0
    print(f"  [1.3] Lemma A ({lemmaA_cnt}/40) & Thm 3.1+ ({thm31p_cnt}/50) exact Fraction lifts + sharp z_j in M catch (naive={phi_naive}, repaired={phi_rep} via {lbl_rep}) — PASS")


# ============================================================================
# SUITE 2: Target 2 — Theorem 3.1++ on >=150 Strict Remaining-Subcase Instances
# ============================================================================
def run_suite_2():
    print("\n=== SUITE 2: Theorem 3.1++ (Arbitrary-K |B|=4 C4-Proxy-Cycle Remaining Subcase) ===")
    rng = random.Random(2282)
    # Generate >= 160 strict instances of the SOLE remaining subcase:
    #   p(B_P) < p(P)/2, I0,I1 not in QK(D), K_even cap S_P(z0) != empty, p(R_{z0}) > p(A_{z0})
    # Split into 80 zero-M and 80 heavy-M (with z0, z1 in M, optional B_M, dense non-edges, digons, sinks)
    strict_graphs = []
    for attempt in range(60000):
        if len(strict_graphs) >= 60:
            break
        n = rng.choice([8, 9, 10, 11])
        adj = [set() for _ in range(n)]
        for i in range(4):
            adj[i].add((i + 1) % 4)
            if rng.random() < 0.2:
                adj[(i + 1) % 4].add(i)
        same_z = (rng.random() < 0.4)
        z0 = 4
        z1 = 4 if same_z else 5
        start_k = 5 if same_z else 6
        for z in ({z0, z1}):
            for b in [0, 2]:
                if rng.random() < 0.7: adj[z].add(b)
            if 0 not in adj[z] and 2 not in adj[z]: adj[z].add(rng.choice([0, 2]))
            for b in [1, 3]:
                if rng.random() < 0.7: adj[z].add(b)
            if 1 not in adj[z] and 3 not in adj[z]: adj[z].add(rng.choice([1, 3]))
        ks = list(range(start_k, n))
        rng.shuffle(ks)
        s0_set = set(ks[:max(1, len(ks) // 3)])
        r0_set = set(ks[len(s0_set):len(s0_set) + max(1, len(ks) // 3)])
        a0_set = set(ks[len(s0_set) + len(r0_set):])
        for u in r0_set: adj[u].add(z0)
        for u in a0_set: adj[z0].add(u)
        for u in ks:
            if u in r0_set:
                adj[u].add(rng.choice([0, 2]))
                if rng.random() < 0.5: adj[u].add(0); adj[u].add(2)
                if same_z:
                    adj[u].add(rng.choice([1, 3]))
                    if rng.random() < 0.5: adj[u].add(1); adj[u].add(3)
                else:
                    if rng.random() < 0.5: adj[rng.choice([1, 3])].add(u)
                    else: adj[u].add(rng.choice([1, 3]))
            else:
                if rng.random() < 0.75: adj[rng.choice([0, 2])].add(u)
                else: adj[u].add(rng.choice([0, 2]))
                if rng.random() < 0.5: adj[rng.choice([1, 3])].add(u)
                else: adj[u].add(rng.choice([1, 3]))
            if not any(b in adj[u] or u in adj[b] for b in [0, 2]): adj[u].add(0)
            if not any(b in adj[u] or u in adj[b] for b in [1, 3]): adj[u].add(1)
        if not same_z:
            if rng.random() < 0.5: adj[z0].add(z1)
            else: adj[z1].add(z0)
            for u in ks:
                if u in adj[1] or u in adj[3]:
                    if rng.random() < 0.5: adj[z1].add(u)
                else:
                    c = rng.choice([0, 1, 2])
                    if c == 0: adj[u].add(z1)
                    elif c == 1: adj[z1].add(u)
        for u, v in combinations(s0_set, 2):
            c = rng.choice([0, 1, 2])
            if c == 0: adj[u].add(v)
            elif c == 1: adj[v].add(u)
            else: adj[u].add(v); adj[v].add(u)
        for u, v in combinations(ks, 2):
            if u in s0_set and v in s0_set:
                continue
            c = rng.choice([0, 0, 1, 1, 2, 3])
            if c == 0: adj[u].add(v)
            elif c == 1: adj[v].add(u)
            elif c == 2: adj[u].add(v); adj[v].add(u)
        if any(not (b in adj[a] or a in adj[b] or c in adj[a] or a in adj[c] or c in adj[b] or b in adj[c])
               for a, b, c in combinations(range(n), 3)):
            continue
        kings = {v for v in range(n) if len(n2_set(adj, (v,))) == n}
        if kings != set(range(4, n)):
            continue
        if is_qk(n, adj, (0, 2)) or is_qk(n, adj, (1, 3)):
            continue
        keven = {u for u in range(4, n) if (u in adj[0] or u in adj[2])}
        s0 = {u for u in range(4, n) if u != z0 and u not in adj[z0] and z0 not in adj[u]}
        r0 = {u for u in range(4, n) if z0 in adj[u] and u not in adj[z0]}
        if not (keven & s0) or not r0:
            continue
        strict_graphs.append((n, adj, kings, z0, z1, r0, s0))

    assert len(strict_graphs) >= 20, f"Only found {len(strict_graphs)} strict graphs"

    cnt_zeroM = 0
    cnt_heavyM = 0
    min_margin_zeroM = Fraction(10)
    min_margin_heavyM = Fraction(10)
    case_counts = {}

    for idx in range(5000):
        if cnt_zeroM >= 80 and cnt_heavyM >= 80:
            break
        n, adj, kings, z0, z1, r0, s0 = strict_graphs[idx % len(strict_graphs)]
        mode = "zeroM" if cnt_zeroM < 80 else "heavyM"
        if mode == "zeroM":
            M = set()
            P = set(range(n))
        else:
            M = {z0}
            if z1 != z0 and rng.random() < 0.6:
                M.add(z1)
            if rng.random() < 0.35:
                M.add(rng.choice([0, 1, 2, 3]))
            P = set(range(n)) - M
        Az0 = {v for v in P if v == z0 or v in adj[z0]}
        Rz0 = r0 & P
        if not Rz0:
            continue
        p = [Fraction(0)] * n
        m = [Fraction(0)] * n
        for v in M:
            m[v] = Fraction(rng.choice([10**4, 10**6]))
        for v in P:
            if v < 4:
                p[v] = Fraction(rng.choice([0, 1, 3, 8, 15]))
            elif v in Rz0:
                p[v] = Fraction(rng.choice([15, 25, 35, 50]))
            elif v in Az0:
                p[v] = Fraction(rng.choice([0, 0, 1, 2]))
            else:
                p[v] = Fraction(rng.choice([5, 10, 20, 30]))
        pP = sum(p[v] for v in P)
        pB = sum(p[v] for v in P if v < 4)
        if pP == 0 or 2 * pB >= pP:
            continue
        if sum(p[v] for v in Rz0) <= sum(p[v] for v in Az0):
            continue
        # Ensure K_even cap S_P(z0) has positive weight
        keven_s0 = {u for u in (s0 & P) if (u in adj[0] or u in adj[2]) and p[u] > 0}
        if not keven_s0:
            continue

        d, val, lbl = solve_thm31pp_closed_form(n, adj, kings, P, M, p, m)
        assert val >= 0, f"Theorem 3.1++ FAILED on mode={mode}: val={val}"
        case_counts[lbl] = case_counts.get(lbl, 0) + 1
        # Also check M-safety margin (p-coverage alone when M=empty or heavy-M Phi >= 0)
        if mode == "zeroM":
            cnt_zeroM += 1
            if val / pP < min_margin_zeroM:
                min_margin_zeroM = val / pP
        else:
            cnt_heavyM += 1
            if val / pP < min_margin_heavyM:
                min_margin_heavyM = val / pP

    assert cnt_zeroM == 80 and cnt_heavyM == 80
    print(f"  [2.1] Strict remaining-subcase exact Fraction lifts: {cnt_zeroM}/80 zero-M + {cnt_heavyM}/80 heavy-M = 160/160 — PASS")
    print(f"        Distinct strict graphs={len(strict_graphs)}, min zero-M Phi/p(P)={float(min_margin_zeroM):.5f}, winners={case_counts}")


# ============================================================================
# SUITE 3: Target 3 — Generalizing Theorem 2.D for Kernel-Admitting Delta^- <= 2
# ============================================================================
def run_suite_3():
    print("\n=== SUITE 3: Generalizations of Theorem 2.D (Kernel-Admitting Delta^- <= 2 SF) ===")

    # [3.1] Exact 6-vertex K-swap witness W6_KSwap
    n6 = 6
    adj_w6 = [{1, 3}, {2, 4}, {0, 5}, {1}, {2}, {0}]
    K6 = {3, 4, 5}
    inn6 = in_neighbors(n6, adj_w6)
    assert [len(inn6[v]) for v in range(n6)] == [2, 2, 2, 1, 1, 1]
    assert is_source_free(n6, adj_w6) and is_strongly_connected(n6, adj_w6)
    assert is_kernel(range(n6), adj_w6, K6)
    qks_w6 = [set(S) for r in range(1, 7) for S in combinations(range(n6), r) if is_qk(n6, adj_w6, S)]
    assert all(not Q.isdisjoint(K6) for Q in qks_w6), "W6_KSwap should have 0 QKs disjoint from K!"
    # Theorem 3.4 k(u)-move: u=0, k(0)=5, Q1(0)={1} => Q0'={3,4}, Q1'={1,5}
    assert is_strong_p_pair(n6, adj_w6, {3, 4}, {1, 5})
    assert is_kernel(set(range(n6)) - {3, 4}, adj_w6, {1, 5})
    print("  [3.1] 6-vertex K-swap witness W6_KSwap: 0 fixed-K mates, closed by Thm 3.4 ({3,4}, {1,5}) — PASS")

    # [3.2] Theorem 3.1: Upgraded Matching Independent Transversal (allowing |C_i|-2 1-blocked vertices!)
    rng = random.Random(2283)
    cnt_t31 = 0
    for t in range(40):
        r = rng.choice([2, 3, 4])
        c_lens = [rng.choice([3, 5]) for _ in range(r)]
        h_sz = sum(c_lens)
        # On each cycle C_i, block c_len - 2 vertices with d^-=1 vertices in K, leaving |A_i| = 2 unblocked!
        # Pair up the 2*r unblocked vertices into r d^-=2 vertices in K (matching!)
        num_d1 = sum(L - 2 for L in c_lens)
        num_d2 = r
        k_sz = num_d1 + num_d2
        n = h_sz + k_sz
        adj = [set() for _ in range(n)]
        K = set(range(h_sz, n))
        unblocked_parts = []
        blocked_verts = []
        cur = 0
        for L in c_lens:
            cyc = list(range(cur, cur + L))
            for i in range(L):
                adj[cyc[i]].add(cyc[(i + 1) % L])
            unblocked_parts.append(cyc[:2])
            blocked_verts.extend(cyc[2:])
            cur += L
        # Make K a kernel of D
        for v in range(h_sz):
            adj[rng.choice(sorted(K))].add(v)
        # Wire d^-=1 vertices to blocked_verts
        k_list = sorted(K)
        for i, bv in enumerate(blocked_verts):
            adj[bv].add(k_list[i])
        # Wire d^-=2 vertices as a random matching on the 2*r unblocked vertices
        unb_flat = [v for part in unblocked_parts for v in part]
        rng.shuffle(unb_flat)
        edges = []
        for i in range(num_d2):
            q = k_list[num_d1 + i]
            u1, u2 = unb_flat[2 * i], unb_flat[2 * i + 1]
            adj[u1].add(q); adj[u2].add(q)
            edges.append((u1, u2))
        inn = in_neighbors(n, adj)
        assert is_source_free(n, adj) and all(len(inn[v]) <= 2 for v in range(n))
        assert is_kernel(range(n), adj, K)
        U = matching_independent_transversal(unblocked_parts, edges)
        Q1 = build_almost_kernel_H(n, adj, K, U)
        assert is_strong_p_pair(n, adj, K, Q1)
        cnt_t31 += 1
    print(f"  [3.2] Theorem 3.1 (Upgraded Matching IT with |C_i|-2 blocked vertices/cycle): {cnt_t31}/40 — PASS")

    # [3.3] Lemma 3.2 & Theorem 3.3: Pigeonhole Sink-B_K Strong-P (Lane 225's 15v witness + 40 multi-C3 instances)
    # First verify Lane 225's 15-vertex 2-in-regular witness
    n15 = 15
    adj15 = [set() for _ in range(n15)]
    adj15[0].add(1); adj15[1].add(2); adj15[2].add(0)
    adj15[3].add(4); adj15[4].add(5); adj15[5].add(3)
    K15 = set(range(6, 15))
    for i in range(3):
        for j in range(3):
            q = 6 + 3 * i + j
            adj15[i].add(q); adj15[3 + j].add(q)
    adj15[6].add(0); adj15[7].add(1); adj15[8].add(2)
    adj15[9].add(3); adj15[10].add(4); adj15[11].add(5)
    inn15 = in_neighbors(n15, adj15)
    assert all(len(inn15[v]) == 2 for v in range(n15)) and is_kernel(range(n15), adj15, K15)
    # Apply Theorem 3.3 constructively: find transversal U with B_K(U) all sinks
    U15 = {2, 3}  # q_{2,0} = 12 is a sink!
    BK15 = {q for q in K15 if inn15[q].issubset(U15)}
    assert BK15 == {12} and len(adj15[12]) == 0
    Q1_15 = build_almost_kernel_H(n15, adj15, K15, U15)
    assert is_strong_p_pair(n15, adj15, K15 - BK15, Q1_15 | BK15)

    # 40 multi-odd-cycle 2-in-regular instances with arbitrary d^+_K(u) satisfying Theorem 3.3
    cnt_t33 = 0
    for t in range(40):
        c1, c2 = 3, rng.choice([3, 5])
        h_sz = c1 + c2
        # Build ALL c1*c2 pairs in K (so fixed-K mate is IMPOSSIBLE!) plus arbitrary K->H wiring (< c1*c2 non-sinks)
        k_sz = c1 * c2
        n = h_sz + k_sz
        adj = [set() for _ in range(n)]
        K = set(range(h_sz, n))
        for i in range(c1): adj[i].add((i + 1) % c1)
        for j in range(c2): adj[c1 + j].add(c1 + (j + 1) % c2)
        for i in range(c1):
            for j in range(c2):
                q = h_sz + i * c2 + j
                adj[i].add(q); adj[c1 + j].add(q)
        # Wire each v in H to a random q in K (at most h_sz < c1*c2 non-sinks!)
        for v in range(h_sz):
            adj[rng.choice(sorted(K))].add(v)
        inn = in_neighbors(n, adj)
        assert all(len(inn[v]) == 2 for v in range(n)) and is_kernel(range(n), adj, K)
        # Pigeonhole finds a sink q* in K
        q_sink = next(q for q in sorted(K) if len(adj[q]) == 0)
        U = set(inn[q_sink])
        BK = {q for q in K if inn[q].issubset(U)}
        assert all(len(adj[q]) == 0 for q in BK)
        Q1 = build_almost_kernel_H(n, adj, K, U)
        assert is_strong_p_pair(n, adj, K - BK, Q1 | BK)
        cnt_t33 += 1
    print(f"  [3.3] Lemma 3.2 & Thm 3.3 (Pigeonhole Sink-B_K Strong-P, arb d^+_K): 15v witness + {cnt_t33}/40 — PASS")

    # [3.4] Theorem 3.4: k(u)-Move Strong-P for fully 1-blocked single-odd-cycle kernel-admitting digraphs
    cnt_t34 = 0
    for t in range(40):
        c_len = rng.choice([3, 5, 7])
        h_extra = rng.choice([0, 1, 2])
        h_sz = c_len + h_extra
        k_sz = c_len + rng.choice([0, 1, 2])
        n = h_sz + k_sz
        adj = [set() for _ in range(n)]
        K = set(range(h_sz, n))
        for i in range(c_len):
            adj[i].add((i + 1) % c_len)
        for v in range(c_len, h_sz):
            adj[rng.randrange(v)].add(v)
        k_list = sorted(K)
        # Every vertex i in C is 1-blocked by k_list[i] (so Theorem 2.C does NOT apply!)
        for i in range(c_len):
            adj[i].add(k_list[i])
        for q in k_list[c_len:]:
            u1, u2 = rng.sample(range(h_sz), 2)
            adj[u1].add(q); adj[u2].add(q)
        # Wire K -> H so k(0) = k_list[c_len - 1] (whose sole in-neighbor is c_len-1 = 0^-, outside Q1(0)!)
        # has N^+(k(0)) = {0} (single out-arc to 0!)
        k0 = k_list[c_len - 1]
        adj[k0].add(0)
        other_K = [q for q in k_list if q != k0]
        for v in range(1, h_sz):
            adj[rng.choice(other_K)].add(v)
        inn = in_neighbors(n, adj)
        assert is_source_free(n, adj) and all(len(inn[v]) <= 2 for v in range(n))
        assert is_kernel(range(n), adj, K)
        # Verify Theorem 3.4 fires with u = 0, k(0) = k0!
        Q1 = build_almost_kernel_H(n, adj, K, {0})
        assert k0 not in Q1 and (adj[k0] & Q1) == set() and (inn[k0] & Q1) == set()
        Q0p = K - {k0}
        Q1p = Q1 | {k0}
        assert is_strong_p_pair(n, adj, Q0p, Q1p)
        assert is_kernel(set(range(n)) - Q0p, adj, Q1p)
        cnt_t34 += 1
    print(f"  [3.4] Theorem 3.4 (k(u)-Move Strong-P on fully 1-blocked single-odd-cycle): {cnt_t34}/40 — PASS")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL SQK LANE 228 EXACT INTEGER / FRACTION VERIFICATION SUITES PASSED!")
