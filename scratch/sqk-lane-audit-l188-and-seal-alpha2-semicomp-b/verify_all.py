#!/usr/bin/env python3
r"""
SQK Lane 189 Exact Verification Suite (pure integer / fractions.Fraction arithmetic).

Verifies:
  Suite 1: Audit of Lane 188 Target 1.1 — H_6 naive 1/4<1/2 catch and constructive
           Full-Coverage S(H)-Relaxed JointStrongSim(H) 50/50 recursion (40 source-bearing digraphs).
  Suite 2: Audit of Lane 188 Target 1.2 & 1.3 — Theorem A1 / Cor A2 (30 |V\K|=1 instances),
           Theorem B exact boundary witnesses (W7_Ueq_noGNID, W8_vstar_in_U_proper,
           W10_vstar_not_in_U), and New Theorems 2.1/2.2 (acyclic-one-way semicomplete-B) &
           2.3 (non-adjacent |B|=2 with U(u1) cap U(u2) = empty).
  Suite 3: Audit of Lane 188 Target 1.4 & Target 3 — Constructive 50/50 pushforward of
           Theorem C (60 instances incl. |R(u)|>=2 and digons), Theorem C2 / U**_peel
           (30 instances), New Theorem C-Swap (30 instances), and exact exhaustive
           certification of ALL labeled SC digraphs on n=2,3,4 with Delta^-(D)<=3
           plus minimal escaping witnesses C_4 (n=4, delta^-=1) and C_5(1,2) (n=5, delta^-=2).
"""

from fractions import Fraction
from itertools import combinations
import random
import sys

# ---------------------------------------------------------------------------
# Basic digraph utilities
# ---------------------------------------------------------------------------

def in_neigh(n, adj):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            assert 0 <= w < n and w != u, "loopless check failed"
            inn[w].add(u)
    return inn

def is_sc(n, adj):
    for s in range(n):
        vis = {s}
        stack = [s]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in vis:
                    vis.add(y)
                    stack.append(y)
        if len(vis) < n:
            return False
    return True

def is_alpha2(n, adj):
    inn = in_neigh(n, adj)
    undir = [adj[v] | inn[v] for v in range(n)]
    for a, b, c in combinations(range(n), 3):
        if b not in undir[a] and c not in undir[a] and c not in undir[b]:
            return False
    return True

def sources_sub(verts, adj):
    vset = set(verts)
    indeg = {v: 0 for v in verts}
    for u in verts:
        for w in adj[u]:
            if w in vset:
                indeg[w] += 1
    return {v for v in verts if indeg[v] == 0}

def kings_and_U(n, adj):
    U = []
    K = set()
    for u in range(n):
        r2 = {u} | adj[u]
        for x in adj[u]:
            r2 |= adj[x]
        Uu = set(range(n)) - r2
        U.append(Uu)
        if not Uu:
            K.add(u)
    return K, U

def has_gid_or_gnid(n, adj):
    inn = in_neigh(n, adj)
    undir = [adj[v] | inn[v] for v in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            sf = all(len(inn[w] - {v}) >= 1 for w in range(n) if w != v)
            if not sf:
                continue
            if v in adj[u]:
                if (inn[u] - {v}) <= inn[v]:
                    return ("GID", u, v)
            elif u not in adj[v]:
                if inn[u] <= inn[v] and undir[v] <= undir[u]:
                    return ("GNID", u, v)
    return None

def is_independent(Q, adj):
    for u in Q:
        for v in Q:
            if u != v and v in adj[u]:
                return False
    return True

def reach2_in_sub(Q, verts, adj):
    vset = set(verts)
    r1 = set(Q) & vset
    for u in list(r1):
        r1 |= (adj[u] & vset)
    r2 = set(r1)
    for x in list(r1):
        r2 |= (adj[x] & vset)
    return r2

def enumerate_qks_sub(verts, adj, relaxed_S=None):
    """Enumerate all (possibly S-relaxed) QKs of induced subgraph on verts."""
    vlist = sorted(verts)
    vset = set(vlist)
    target = vset - (set(relaxed_S) if relaxed_S is not None else set())
    qks = []
    # Backtrack independent sets
    adj_sub = {v: (adj[v] & vset) for v in vlist}
    undir_sub = {v: set(adj_sub[v]) for v in vlist}
    for u in vlist:
        for w in adj_sub[u]:
            undir_sub[w].add(u)

    def bt(idx, cur):
        if cur or not target:
            if target <= reach2_in_sub(cur, vlist, adj):
                qks.append(frozenset(cur))
        for i in range(idx, len(vlist)):
            v = vlist[i]
            if all(v not in undir_sub[u] for u in cur):
                cur.append(v)
                bt(i + 1, cur)
                cur.pop()
    bt(0, [])
    return qks

# ---------------------------------------------------------------------------
# Exact Fraction Phase-I Simplex solver for JointStrongSim on small subgraphs
# ---------------------------------------------------------------------------

def exact_simplex_feasible(A, b):
    """
    Find exact Fraction x >= 0 satisfying A x = b, or return None if infeasible.
    Uses exact Fraction Phase-I Simplex with Bland's anti-cycling rule.
    """
    m = len(b)
    n = len(A[0])
    # Make b >= 0
    tab = []
    for i in range(m):
        row = [Fraction(x) for x in A[i]]
        rhs = Fraction(b[i])
        if rhs < 0:
            row = [-x for x in row]
            rhs = -rhs
        tab.append(row + [Fraction(1 if i == j else 0) for j in range(m)] + [rhs])
    # Objective: minimize sum of artificial vars => maximize -sum(art)
    # Reduced cost row: c_j - c_B^T B^-1 A_j. Initially c_B = [-1]*m, c_orig = 0, c_art = -1.
    # So obj row starts as sum of all constraint rows (with art cols = 0).
    obj = [Fraction(0)] * (n + m + 1)
    for i in range(m):
        for j in range(n):
            obj[j] += tab[i][j]
        obj[n + m] += tab[i][n + m]
    basis = [n + i for i in range(m)]

    def pivot(pr, pc):
        pv = tab[pr][pc]
        tab[pr] = [x / pv for x in tab[pr]]
        for i in range(m):
            if i != pr and tab[i][pc] != 0:
                f = tab[i][pc]
                tab[i] = [tab[i][j] - f * tab[pr][j] for j in range(n + m + 1)]
        if obj[pc] != 0:
            f = obj[pc]
            for j in range(n + m + 1):
                obj[j] -= f * tab[pr][j]
        basis[pr] = pc

    while True:
        # Bland's rule: first column with positive obj[j]
        pc = -1
        for j in range(n + m):
            if obj[j] > 0:
                pc = j
                break
        if pc == -1:
            break
        pr = -1
        best_ratio = None
        for i in range(m):
            if tab[i][pc] > 0:
                ratio = tab[i][n + m] / tab[i][pc]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pr]):
                    best_ratio = ratio
                    pr = i
        if pr == -1:
            return None
        pivot(pr, pc)

    if obj[n + m] != 0:
        return None
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][n + m]
    return x

def solve_jss_exact(verts, adj, relaxed_S=None):
    """
    Find an exact Fraction distribution mu = [(Q, p), ...] satisfying
    Full-Coverage (relaxed_S)-Relaxed JointStrongSim on induced subgraph verts.
    """
    vlist = sorted(verts)
    if not vlist:
        return [(frozenset(), Fraction(1))]
    qks = enumerate_qks_sub(vlist, adj, relaxed_S=relaxed_S)
    k = len(qks)
    nv = len(vlist)
    # Variables: p_0..p_{k-1}, s_in_0..s_in_{nv-1} (slack for <=1/2), s_cov_0..s_cov_{nv-1} (surplus for >=1/2)
    nvars = k + 2 * nv
    A = []
    b = []
    # 1. sum p_q = 1
    row = [Fraction(1)] * k + [Fraction(0)] * (2 * nv)
    A.append(row); b.append(Fraction(1))
    vset = set(vlist)
    # 2. Pr[v in Q] + s_in_v = 1/2
    for idx, v in enumerate(vlist):
        row = [Fraction(1 if v in qks[j] else 0) for j in range(k)] + [Fraction(0)] * (2 * nv)
        row[k + idx] = Fraction(1)
        A.append(row); b.append(Fraction(1, 2))
    # 3. Pr[v in N+[Q]] - s_cov_v = 1/2
    for idx, v in enumerate(vlist):
        row = [Fraction(0)] * nvars
        for j, Q in enumerate(qks):
            if v in Q or any(v in adj[q] for q in Q):
                row[j] = Fraction(1)
        row[k + nv + idx] = Fraction(-1)
        A.append(row); b.append(Fraction(1, 2))
    sol = exact_simplex_feasible(A, b)
    if sol is None:
        return None
    dist = [(qks[j], sol[j]) for j in range(k) if sol[j] > 0]
    verify_dist(vlist, adj, dist, relaxed_S=relaxed_S)
    return dist

def verify_dist(verts, adj, dist, relaxed_S=None):
    """Strictly verify an exact Fraction Full-Coverage (relaxed_S)-Relaxed JSS distribution."""
    vlist = sorted(verts)
    vset = set(vlist)
    target = vset - (set(relaxed_S) if relaxed_S is not None else set())
    total_p = Fraction(0)
    for Q, p in dist:
        assert isinstance(p, Fraction) and p > 0, f"bad prob {p}"
        total_p += p
        assert Q <= vset, "Q outside verts"
        assert is_independent(Q, adj), f"Q={Q} not independent"
        assert target <= reach2_in_sub(Q, vlist, adj), f"Q={Q} fails 2-reach on {target}"
    assert total_p == Fraction(1), f"probs sum to {total_p}"
    for v in vlist:
        pin = sum(p for Q, p in dist if v in Q)
        pcov = sum(p for Q, p in dist if v in Q or any(v in adj[q] for q in Q))
        assert pin <= Fraction(1, 2), f"Pr[{v} in Q] = {pin} > 1/2"
        assert pcov >= Fraction(1, 2), f"Pr[{v} in N+[Q]] = {pcov} < 1/2"

def recursive_fc_relaxed_jss(verts, adj):
    """
    Constructive recursive 50/50 implementation of Full-Coverage S(H)-Relaxed
    JointStrongSim(H) from Audit 1.1. Calls solve_jss_exact ONLY on source-free base cases.
    """
    vset = set(verts)
    if not vset:
        return [(frozenset(), Fraction(1))]
    S0 = sources_sub(vset, adj)
    if not S0:
        dist = solve_jss_exact(vset, adj, relaxed_S=None)
        assert dist is not None, "base case source-free JSS failed"
        return dist
    N_S0 = set(S0)
    for s in S0:
        N_S0 |= (adj[s] & vset)
    H1 = vset - N_S0
    H_no_S0 = vset - S0
    S1 = sources_sub(H_no_S0, adj)
    N_S1 = set(S1)
    for s in S1:
        N_S1 |= (adj[s] & H_no_S0)
    H2 = H_no_S0 - N_S1
    mu1 = recursive_fc_relaxed_jss(H1, adj)
    mu2 = recursive_fc_relaxed_jss(H2, adj)
    combined = {}
    for Q1, p1 in mu1:
        Q = frozenset(S0 | Q1)
        combined[Q] = combined.get(Q, Fraction(0)) + p1 * Fraction(1, 2)
    for Q2, p2 in mu2:
        Q = frozenset(S1 | Q2)
        combined[Q] = combined.get(Q, Fraction(0)) + p2 * Fraction(1, 2)
    dist = [(Q, p) for Q, p in combined.items() if p > 0]
    verify_dist(vset, adj, dist, relaxed_S=S0)
    return dist

# ---------------------------------------------------------------------------
# SUITE 1: Audit 1.1 — H_6 Catch & Full-Coverage S(H)-Relaxed JSS Recursion
# ---------------------------------------------------------------------------

def run_suite_1():
    print("=== SUITE 1: Full-Coverage S(H)-Relaxed JSS & H_6 Catch ===")
    # 1a. H_6 exact check
    adj6 = [{1}, {2}, {3}, {4}, {2, 5}, {4}]
    S0 = sources_sub(range(6), adj6)
    assert S0 == {0}
    H1 = {2, 3, 4, 5}
    assert sources_sub(H1, adj6) == set()
    H_no_S0 = {1, 2, 3, 4, 5}
    S1 = sources_sub(H_no_S0, adj6)
    assert S1 == {1}
    H2 = {3, 4, 5}
    assert sources_sub(H2, adj6) == {3}
    # Naive mixture (using {4}:1/2, {5}:1/2 on H2 without covering S(H2)={3})
    naive = [(frozenset({0, 4}), Fraction(1, 4)), (frozenset({0, 2, 5}), Fraction(1, 4)),
             (frozenset({1, 4}), Fraction(1, 4)), (frozenset({1, 5}), Fraction(1, 4))]
    cov3_naive = sum(p for Q, p in naive if 3 in Q or any(3 in adj6[q] for q in Q))
    assert cov3_naive == Fraction(1, 4), f"expected 1/4, got {cov3_naive}"
    # Full-Coverage recursive 50/50 mixture on H_6
    fc6 = recursive_fc_relaxed_jss(range(6), adj6)
    cov3_fc = sum(p for Q, p in fc6 if 3 in Q or any(3 in adj6[q] for q in Q))
    assert cov3_fc >= Fraction(1, 2)
    print(f"  [PASS] H_6 catch verified: naive Pr[3 in N+[Q]] = {cov3_naive} < 1/2; Full-Coverage = {cov3_fc} >= 1/2.")

    # 1b. 40 diverse source-bearing digraphs (digons, sinks, multi-source chains)
    rng = random.Random(1891)
    tested = 0
    digon_tested = 0
    sink_tested = 0
    while tested < 40:
        n = rng.choice([4, 5, 6, 7])
        adj = [set() for _ in range(n)]
        p_arc = rng.choice([0.25, 0.35, 0.45])
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p_arc:
                    adj[u].add(v)
        S = sources_sub(range(n), adj)
        if not S:
            continue
        recursive_fc_relaxed_jss(range(n), adj)
        tested += 1
        if any(u in adj[v] for u in range(n) for v in adj[u]):
            digon_tested += 1
        if any(len(adj[u]) == 0 for u in range(n)):
            sink_tested += 1
    print(f"  [PASS] Recursive Full-Coverage S(H)-Relaxed JSS verified on {tested} source-bearing digraphs "
          f"(incl. {digon_tested} with digons, {sink_tested} with sinks).")

# ---------------------------------------------------------------------------
# SUITE 2: Audit 1.2 & 1.3 (Thms A1/A2, B Catches) + New Theorems 2.1, 2.2, 2.3
# ---------------------------------------------------------------------------

def has_one_way_cycle(verts, adj):
    """Check if induced subdigraph on verts has a directed cycle of strictly one-way arcs."""
    vset = set(verts)
    ow = {u: {v for v in adj[u] if v in vset and u not in adj[v]} for u in vset}
    # Kahn's algorithm
    indeg = {u: 0 for u in vset}
    for u in vset:
        for v in ow[u]:
            indeg[v] += 1
    q = [u for u in vset if indeg[u] == 0]
    vis = 0
    while q:
        x = q.pop()
        vis += 1
        for y in ow[x]:
            indeg[y] -= 1
            if indeg[y] == 0:
                q.append(y)
    return vis < len(vset)

def gen_random_alpha2(rng, n):
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            r = rng.random()
            if r < 0.46: adj[i].add(j)
            elif r < 0.92: adj[j].add(i)
            else: adj[i].add(j); adj[j].add(i)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for i, j in pairs[:rng.randint(1, n + 2)]:
        oij, oji = j in adj[i], i in adj[j]
        adj[i].discard(j); adj[j].discard(i)
        if not is_alpha2(n, adj):
            if oij: adj[i].add(j)
            if oji: adj[j].add(i)
    return adj

def run_suite_2():
    print("=== SUITE 2: Thms A1/A2, Thm B Boundary Witnesses, & New Thms 2.1-2.3 ===")
    # 2a. Explicit Theorem B boundary witnesses
    W7_adj = [set(a) for a in [[3, 4, 6], [0, 2, 3, 4], [0, 5], [0, 5, 6], [3, 5], [0, 1], [1, 2, 4, 5]]]
    W8_adj = [set(a) for a in [[2, 3], [2, 5, 7], [6], [2, 4, 5, 6], [0, 3, 6, 7], [0, 2, 3, 7], [0, 1, 5], [0, 1, 4]]]
    W10_adj = [set(a) for a in [[3, 5, 7], [0, 2, 6, 8], [0, 4, 5, 6, 8], [1, 2, 4, 6, 9], [1, 6, 7, 8],
                                [1, 2, 3, 4, 9], [0, 1, 5, 7, 8, 9], [3, 5, 6, 9], [0, 2, 4, 7], [0, 1, 4, 5]]]
    for name, adj, u, vstar, expected_U in [
        ("W7_Ueq_noGNID", W7_adj, 4, 2, {2}),
        ("W8_vstar_in_U_proper", W8_adj, 0, 1, {1, 7}),
        ("W10_vstar_not_in_U", W10_adj, 0, 4, {8}),
    ]:
        n = len(adj)
        inn = in_neigh(n, adj)
        assert is_alpha2(n, adj), f"{name} not alpha<=2"
        assert min(len(inn[v]) for v in range(n)) >= 2, f"{name} delta^- < 2"
        assert is_sc(n, adj), f"{name} not SC"
        assert has_gid_or_gnid(n, adj) is None, f"{name} has GID/GNID"
        K, U = kings_and_U(n, adj)
        B = set(range(n)) - K
        assert u in B and vstar in K
        assert all((b2 in adj[b1] or b1 in adj[b2]) for b1, b2 in combinations(B, 2)), f"{name} B not semicomplete"
        undir = [adj[v] | inn[v] for v in range(n)]
        non_adj = set(range(n)) - undir[u] - {u}
        assert non_adj == {vstar}, f"{name} non_adj={non_adj} != {vstar}"
        assert U[u] == expected_U, f"{name} U[u]={U[u]} != {expected_U}"
        if name == "W7_Ueq_noGNID":
            assert inn[vstar] <= inn[u], "expected N^-(v*) <= N^-(u)"
            assert len(inn[vstar] - (inn[u] | {u})) == 0, "expected N^-(v*)\\N^-[u] empty"
            assert not (undir[u] <= undir[vstar]), "expected N(u) not <= N(v*)"
        # Also check exact JSS holds on W7 and W8
        if n <= 8:
            dist = solve_jss_exact(range(n), adj)
            assert dist is not None
    print("  [PASS] All 3 Theorem B boundary witnesses (W7_Ueq_noGNID, W8_vstar_in_U_proper, W10_vstar_not_in_U) verified.")

    # 2b. Verify Theorem A1 (|V\K|=1, alpha<=2, source-free) on 30 instances
    rng = random.Random(1892)
    a1_cnt = 0
    a1_all_z_to_u = 0
    while a1_cnt < 30:
        n = rng.choice([5, 6, 7])
        adj = gen_random_alpha2(rng, n)
        inn = in_neigh(n, adj)
        if min(len(inn[v]) for v in range(n)) < 1:
            continue
        K, U = kings_and_U(n, adj)
        B = set(range(n)) - K
        if len(B) != 1:
            continue
        u = next(iter(B))
        dist = solve_jss_exact(range(n), adj)
        assert dist is not None, "Thm A1 failed!"
        a1_cnt += 1
        if all(u in adj[z] for z in U[u]):
            a1_all_z_to_u += 1
    print(f"  [PASS] Theorem A1 verified in exact Fraction on {a1_cnt} |V\\K|=1 alpha<=2 instances "
          f"({a1_all_z_to_u} with all z in U(u) having z->u).")

    # 2c. Verify New Theorems 2.1/2.2 (semicomplete-B, acyclic one-way, incl. |B|=2) & 2.3 (non-adj |B|=2, U1 cap U2 = empty)
    t22_cnt = 0
    t23_cnt = 0
    while t22_cnt < 25 or t23_cnt < 25:
        n = rng.choice([6, 7, 8])
        adj = gen_random_alpha2(rng, n)
        inn = in_neigh(n, adj)
        if min(len(inn[v]) for v in range(n)) < 2:
            continue
        K, U = kings_and_U(n, adj)
        B = set(range(n)) - K
        if len(B) < 2:
            continue
        is_semi_B = all((b2 in adj[b1] or b1 in adj[b2]) for b1, b2 in combinations(B, 2))
        if is_semi_B and not has_one_way_cycle(B, adj) and t22_cnt < 25:
            dist = solve_jss_exact(range(n), adj)
            assert dist is not None
            t22_cnt += 1
        elif len(B) == 2 and not is_semi_B and t23_cnt < 25:
            u1, u2 = sorted(B)
            if len(U[u1] & U[u2]) == 0:
                dist = solve_jss_exact(range(n), adj)
                assert dist is not None
                t23_cnt += 1
    print(f"  [PASS] New Thm 2.1/2.2 verified on {t22_cnt} acyclic-one-way semicomplete-B instances; "
          f"New Thm 2.3 verified on {t23_cnt} non-adj |B|=2 (U1 cap U2 = empty) instances.")

# ---------------------------------------------------------------------------
# SUITE 3: Theorems C, C2, New Theorem C-Swap & Target 3 Exhaustive n<=4
# ---------------------------------------------------------------------------

def build_thmC_dist(n, adj, u):
    """Constructive 50/50 pushforward for Theorem C."""
    Hu = set(range(n)) - ({u} | adj[u])
    S0 = sources_sub(Hu, adj)
    N_S0 = set(S0)
    for s in S0:
        N_S0 |= (adj[s] & Hu)
    H1 = Hu - N_S0
    H_no_S0 = Hu - S0
    S1 = sources_sub(H_no_S0, adj)
    N_S1 = set(S1)
    for s in S1:
        N_S1 |= (adj[s] & H_no_S0)
    H2 = H_no_S0 - N_S1
    mu1 = recursive_fc_relaxed_jss(H1, adj)
    mu2 = recursive_fc_relaxed_jss(H2, adj)
    combined = {}
    for Q1, p1 in mu1:
        Q = frozenset(S0 | Q1)
        combined[Q] = combined.get(Q, Fraction(0)) + p1 * Fraction(1, 2)
    for Q2, p2 in mu2:
        Q = frozenset({u} | S1 | Q2)
        combined[Q] = combined.get(Q, Fraction(0)) + p2 * Fraction(1, 2)
    dist = [(Q, p) for Q, p in combined.items() if p > 0]
    verify_dist(range(n), adj, dist, relaxed_S=None)
    return dist

def build_thmC_swap_dist(n, adj, u):
    """Constructive 50/50 pushforward for New Theorem C-Swap."""
    Hu = set(range(n)) - ({u} | adj[u])
    S0 = sources_sub(Hu, adj)
    N_S0 = set(S0)
    for s in S0:
        N_S0 |= (adj[s] & Hu)
    H1 = Hu - N_S0
    H_no_S0 = Hu - S0
    S1 = sources_sub(H_no_S0, adj)
    N_S1 = set(S1)
    for s in S1:
        N_S1 |= (adj[s] & H_no_S0)
    H2 = H_no_S0 - N_S1
    mu1 = recursive_fc_relaxed_jss(H1, adj)
    mu2 = recursive_fc_relaxed_jss(H2, adj)
    combined = {}
    for Q1, p1 in mu1:
        Q = frozenset({u} | S0 | Q1)
        combined[Q] = combined.get(Q, Fraction(0)) + p1 * Fraction(1, 2)
    for Q2, p2 in mu2:
        Q = frozenset(S1 | Q2)
        combined[Q] = combined.get(Q, Fraction(0)) + p2 * Fraction(1, 2)
    dist = [(Q, p) for Q, p in combined.items() if p > 0]
    verify_dist(range(n), adj, dist, relaxed_S=None)
    return dist

def build_thmC2_lift(n, adj, u):
    """Constructive q_u = 1 lift for Theorem C2 (returns distribution over full QKs containing u)."""
    Hu = set(range(n)) - ({u} | adj[u])
    muH = recursive_fc_relaxed_jss(Hu, adj)
    lifted = []
    for QH, p in muH:
        Q = frozenset({u} | QH)
        assert is_independent(Q, adj), f"C2 lift Q={Q} not independent!"
        assert set(range(n)) <= reach2_in_sub(Q, range(n), adj), f"C2 lift Q={Q} not full QK!"
        lifted.append((Q, p))
    return lifted

def check_closures(n, adj):
    inn = in_neigh(n, adj)
    thmC = []
    thmC_swap = []
    u_ss = []
    for u in range(n):
        Hu = set(range(n)) - ({u} | adj[u])
        Ru = inn[u] - adj[u]
        if not Ru:
            u_ss.append(u)
            continue
        S0 = sources_sub(Hu, adj)
        N_S0 = set()
        for s in S0:
            N_S0 |= (adj[s] & Hu)
        H_no_S0 = Hu - S0
        S1 = sources_sub(H_no_S0, adj)
        N_S1 = set()
        for s in S1:
            N_S1 |= (adj[s] & H_no_S0)
        if (Ru & S0) and (Ru <= (S0 | N_S1)):
            thmC.append(u)
        if Ru <= (N_S0 & N_S1):
            u_ss.append(u)
        if (Ru <= N_S0) and (Ru & S1):
            r1 = set(S1)
            for s in S1:
                r1 |= adj[s]
            r2 = set(r1)
            for x in r1:
                r2 |= adj[x]
            if S0 <= r2:
                thmC_swap.append(u)
    u_ss_adj = next(((a, b) for a in u_ss for b in u_ss if a != b and b in adj[a]), None)
    return thmC, thmC_swap, u_ss, u_ss_adj

def run_suite_3():
    print("=== SUITE 3: Thms C, C2, New Thm C-Swap & Exhaustive n<=4 Delta^-<=3 ===")
    rng = random.Random(1893)
    c_cnt = 0; c_ru2 = 0; c_digon = 0
    c2_cnt = 0; c2_ru2 = 0
    cs_cnt = 0; cs_esc = 0
    while c_cnt < 60 or c2_cnt < 30 or cs_cnt < 30:
        n = rng.choice([6, 7, 8])
        adj = [set() for _ in range(n)]
        for v in range(n):
            d = rng.choice([1, 2, 2, 3])
            for x in rng.sample([i for i in range(n) if i != v], d):
                adj[x].add(v)
        inn = in_neigh(n, adj)
        thmC, thmC_swap, u_ss, u_ss_adj = check_closures(n, adj)
        has_dig = any(u in adj[v] for u in range(n) for v in adj[u])
        if thmC and c_cnt < 60:
            u = thmC[0]
            Ru = inn[u] - adj[u]
            # Ensure we collect plenty of |R(u)| >= 2
            if c_cnt < 40 or len(Ru) >= 2:
                build_thmC_dist(n, adj, u)
                c_cnt += 1
                if len(Ru) >= 2: c_ru2 += 1
                if has_dig: c_digon += 1
        if u_ss_adj is not None and c2_cnt < 30:
            a, b = u_ss_adj
            Ra = inn[a] - adj[a]
            Rb = inn[b] - adj[b]
            if (len(Ra) >= 1 or len(Rb) >= 1) and (c2_cnt < 25 or len(Ra) >= 2 or len(Rb) >= 2):
                mu_a = build_thmC2_lift(n, adj, a)
                mu_b = build_thmC2_lift(n, adj, b)
                comb = {}
                for Q, p in mu_a:
                    comb[Q] = comb.get(Q, Fraction(0)) + p * Fraction(1, 2)
                for Q, p in mu_b:
                    comb[Q] = comb.get(Q, Fraction(0)) + p * Fraction(1, 2)
                verify_dist(range(n), adj, list(comb.items()), relaxed_S=None)
                c2_cnt += 1
                if len(Ra) >= 2 or len(Rb) >= 2:
                    c2_ru2 += 1
        if thmC_swap and cs_cnt < 30:
            is_esc = (not thmC and u_ss_adj is None and has_gid_or_gnid(n, adj) is None)
            if cs_cnt < 15 or is_esc:
                u = thmC_swap[0]
                build_thmC_swap_dist(n, adj, u)
                cs_cnt += 1
                if is_esc:
                    cs_esc += 1
    print(f"  [PASS] Theorem C constructive 50/50 verified on {c_cnt} digraphs (|R(u)|>=2: {c_ru2}, digons: {c_digon}).")
    print(f"  [PASS] Theorem C2 / U**_peel 50/50 coupling verified on {c2_cnt} digraphs (|R(u)|>=2: {c2_ru2}).")
    print(f"  [PASS] New Theorem C-Swap constructive 50/50 verified on {cs_cnt} digraphs ({cs_esc} escaping GID/GNID/C/U**).")

    # Exhaustive n=2, 3, 4 ALL labeled SC digraphs with Delta^- <= 3
    expected_exh = {2: (1, 0, 0), 3: (18, 0, 0), 4: (1606, 42, 0)}
    for n in [2, 3, 4]:
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
        sc_cnt = 0; esc_l188 = 0; esc_dmin2 = 0
        for mask in range(1 << len(pairs)):
            adj = [set() for _ in range(n)]
            for bit, (u, v) in enumerate(pairs):
                if (mask >> bit) & 1:
                    adj[u].add(v)
            inn = in_neigh(n, adj)
            if max(len(inn[v]) for v in range(n)) > 3 or min(len(inn[v]) for v in range(n)) < 1:
                continue
            if not is_sc(n, adj):
                continue
            sc_cnt += 1
            if has_gid_or_gnid(n, adj) is not None:
                continue
            thmC, _, _, u_ss_adj = check_closures(n, adj)
            if not thmC and u_ss_adj is None:
                esc_l188 += 1
                if min(len(inn[v]) for v in range(n)) >= 2:
                    esc_dmin2 += 1
        assert (sc_cnt, esc_l188, esc_dmin2) == expected_exh[n], f"n={n} mismatch: {(sc_cnt, esc_l188, esc_dmin2)}"

    # Minimal escaping witnesses: C_4 (n=4, delta^-=1) and C_5(1,2) (n=5, delta^-=2)
    C4 = [{1}, {2}, {3}, {0}]
    assert is_sc(4, C4) and has_gid_or_gnid(4, C4) is None
    tC, tCs, _, u_adj = check_closures(4, C4)
    assert not tC and not tCs and u_adj is None

    C5_12 = [{(i + 1) % 5, (i + 2) % 5} for i in range(5)]
    assert is_sc(5, C5_12) and has_gid_or_gnid(5, C5_12) is None
    tC, tCs, _, u_adj = check_closures(5, C5_12)
    assert not tC and not tCs and u_adj is None
    print("  [PASS] Exhaustive n<=4 ALL SC (Delta^-<=3): n=2 (1 SC, 0 esc), n=3 (18 SC, 0 esc), "
          "n=4 (1606 SC, 42 esc, 0 with delta^->=2). Minimal witnesses C_4 (n=4) and C_5(1,2) (n=5) verified.")

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 SUITES PASSED (100% exact integer / Fraction arithmetic).")
