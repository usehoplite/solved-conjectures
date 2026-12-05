#!/usr/bin/env python3
"""
SQK Lane 266 — Exact Integer / fractions.Fraction Verification Suite

Gates:
  1. Audit of Lane 262 Theorem 2.9 (G_8^{noKR}) in exact rational arithmetic.
  2. Audit of Lane 262 Theorem 2.10 (Universal Chvatal-Lovasz Weight-Peeling &
     |supp(w)| <= 3 closure) across arbitrary-alpha, digon, and source-containing instances.
  3. Audit of Lane 262 Theorem 2.11 (King-Pair Psi-Identity & Delta(D_bar) <= 3
     |M^-_{0,0}| <= 2 bound) and Theorem 2.8 precision note (deg^-_B(m) = 0).
  4. Verification of NEW Theorem 2.12 (Universal Independent-Set Weight-Peeling) &
     NEW Theorem 2.13 (Acyclic-Remainder 100%-Coverage & Peeling Lemma).
  5. Verification of NEW Theorem 2.14 (Universal |supp(w)| <= 5 Closure for ALL
     Oriented Digraphs, arbitrary alpha(D)): exhaustive 729 (n=4) + 59,049 (n=5)
     support certification, 200 constructive lifts on n=6..12, and sharpness at |supp|=6.
  6. Verification of NEW Theorem 2.15 (Disjoint-Z_i Structure & Deg-0-Z_i
     Singleton-King Rescue at Delta(D_bar) <= 3) on 150+ adversarial instances.
  7. Exact Fraction verification of Weighted King-Pair Repair (repair_qw) across
     named hard witnesses (D6*, G_8^{noKR}, G_9^KR, Petersen, Grotzsch, Clebsch)
     and 200+ random oriented SC alpha(D) <= 2 digraphs.
"""

from fractions import Fraction
from itertools import combinations, product
import random


# ============================================================================
# Core Digraph Primitives (bitmask representation)
# ============================================================================

def is_loopless(adj):
    return all(((adj[u] >> u) & 1) == 0 for u in range(len(adj)))

def is_oriented(adj):
    n = len(adj)
    if not is_loopless(adj):
        return False
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                return False
    return True

def is_sc(adj):
    n = len(adj)
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                nxt ^= lb
        if vis != (1 << n) - 1:
            return False
    return True

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return [(full ^ (1 << u)) & ~(adj[u] | in_adj[u]) for u in range(n)]

def nplus_closed(adj, mask):
    cov = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        cov |= adj[u]
        m ^= lb
    return cov

def npp_closed(adj, mask):
    return nplus_closed(adj, nplus_closed(adj, mask))

def is_indep(adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return True

def is_qk(adj, mask):
    return is_indep(adj, mask) and npp_closed(adj, mask) == (1 << len(adj)) - 1

def indep_sets(adj):
    n = len(adj)
    return [m for m in range(1, 1 << n) if is_indep(adj, m)]

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [m for m in range(1, 1 << n) if is_indep(adj, m) and npp_closed(adj, m) == full]

def king_pairs(adj):
    n = len(adj)
    comp = complement_adj(adj)
    qks = set(all_qks(adj))
    kd = set()
    for x in range(n):
        if (1 << x) in qks:
            kd.add(1 << x)
        nx = comp[x]
        m = nx
        while m:
            lb = m & -m
            k = lb.bit_length() - 1
            c1 = (1 << k) | (adj[k] & nx)
            c2 = c1
            t = c1
            while t:
                lb2 = t & -t
                u = lb2.bit_length() - 1
                c2 |= (adj[u] & nx)
                t ^= lb2
            if c2 == nx:
                pair = (1 << x) | (1 << k)
                if pair in qks:
                    kd.add(pair)
            m ^= lb
    return sorted(kd)

def weight_of_mask(w, mask):
    s = Fraction(0)
    m = mask
    while m:
        lb = m & -m
        v = lb.bit_length() - 1
        s += w[v]
        m ^= lb
    return s

def is_acyclic(adj, mask):
    rem = mask
    while rem:
        found = 0
        m = rem
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if (adj[u] & rem) == 0:
                found |= lb
            m ^= lb
        if found == 0:
            return False
        rem ^= found
    return True

def chvatal_lovasz_any_qk(adj, submask):
    """Construct an independent QK of D[submask] via Chvatal-Lovasz (1974)."""
    if submask == 0:
        return 0
    # Pick lowest-index vertex x in submask
    lb = submask & -submask
    x = lb.bit_length() - 1
    nx_closed = ((1 << x) | adj[x]) & submask
    rem = submask ^ nx_closed
    q_rem = chvatal_lovasz_any_qk(adj, rem)
    # Check if any q in q_rem has an arc to x
    hits_x = False
    m = q_rem
    while m:
        qlb = m & -m
        u = qlb.bit_length() - 1
        if (adj[u] >> x) & 1:
            hits_x = True
            break
        m ^= qlb
    return q_rem if hits_x else (q_rem | (1 << x))

def exact_lp_minimax(n, cov_masks):
    """Exact Fraction Simplex solving min_{w>=0, sum w=1} max_j w(cov_j)."""
    m = len(cov_masks)
    tab = []
    for j, mask in enumerate(cov_masks):
        row = [Fraction(1 if (mask >> v) & 1 else 0) for v in range(n)]
        row += [Fraction(1 if i == j else 0) for i in range(m)]
        row.append(Fraction(1))
        tab.append(row)
    obj = [Fraction(-1) for _ in range(n)] + [Fraction(0) for _ in range(m)] + [Fraction(0)]
    tab.append(obj)
    basis = [n + j for j in range(m)]
    num_vars = n + m
    while True:
        enter = -1
        for c in range(num_vars):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][num_vars] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "LP unbounded"
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter
    val = tab[m][num_vars]
    w = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            w[basis[r]] = tab[r][num_vars] / val
    return Fraction(1) / val, w

def lp_feasible_strict(n, ineqs):
    """Exact Fraction Simplex checking existence of w > 0, sum w = 1, sum c_i w_i > rhs."""
    rows = [[Fraction(1)] * n + [Fraction(0)] + [Fraction(1)]]
    for i in range(n):
        r = [Fraction(0)] * (n + 1)
        r[i] = Fraction(-1)
        r[n] = Fraction(1)
        rows.append(r + [Fraction(0)])
    for c, rhs in ineqs:
        r = [Fraction(-(c[i] - rhs)) for i in range(n)] + [Fraction(1)]
        rows.append(r + [Fraction(0)])
    m = len(rows)
    nv = n + 1
    tab = [row[:-1] + [Fraction(1 if i == j else 0) for i in range(m)] + [row[-1]]
           for j, row in enumerate(rows)]
    tab.append([Fraction(0)] * n + [Fraction(-1)] + [Fraction(0)] * m + [Fraction(0)])
    basis = [nv + j for j in range(m)]
    tot = nv + m
    while True:
        enter = -1
        for c in range(tot):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][tot] / tab[r][enter]
                if best is None or ratio < best or (ratio == best and basis[r] < basis[leave]):
                    best = ratio
                    leave = r
        if leave == -1:
            return True, None
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(tot + 1)]
        basis[leave] = enter
    if tab[m][tot] > 0:
        w = [Fraction(0)] * n
        for r in range(m):
            if basis[r] < n:
                w[basis[r]] = tab[r][tot]
        s = sum(w)
        return True, [x / s for x in w]
    return False, None


# ============================================================================
# Constructive Peeling Algorithms (Theorems 2.10, 2.12, 2.13, 2.14)
# ============================================================================

def lift_is_qk(adj, s_mask, q_h):
    """Lift QK q_h of H = D - N^+[S] to an independent QK of D."""
    n_plus_qh = nplus_closed(adj, q_h)
    s_free = s_mask & ~n_plus_qh
    return q_h | s_free

def acyclic_support_qk(adj, submask, supp_mask):
    """Constructive proof of Theorem 2.13(a): 100% 1-coverage of acyclic support."""
    rem_supp = supp_mask & submask
    if rem_supp == 0:
        return chvatal_lovasz_any_qk(adj, submask)
    # Find a sink z of D[rem_supp]
    z = -1
    m = rem_supp
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if (adj[u] & rem_supp) == 0:
            z = u
            break
        m ^= lb
    assert z != -1, "Support is not acyclic"
    nz_closed = ((1 << z) | adj[z]) & submask
    q_h = acyclic_support_qk(adj, submask ^ nz_closed, rem_supp ^ (1 << z))
    return lift_is_qk(adj, 1 << z, q_h)

def constructive_peel_half_cov(adj, w, submask=None):
    """
    Constructive solver using Theorems 2.10, 2.12, 2.13, 2.14.
    Guaranteed to succeed with w(N^+[Q]) >= (1/2) w(submask) whenever
    D[submask] is oriented and |supp(w|_{submask})| <= 5.
    """
    n = len(adj)
    if submask is None:
        submask = (1 << n) - 1
    if submask == 0:
        return 0
    total_w = weight_of_mask(w, submask)
    if total_w == 0:
        return chvatal_lovasz_any_qk(adj, submask)
    supp = 0
    for v in range(n):
        if ((submask >> v) & 1) and w[v] > 0:
            supp |= (1 << v)
    # 1. If supp is acyclic, 100% coverage via Theorem 2.13(a)
    if is_acyclic(adj, supp):
        return acyclic_support_qk(adj, submask, supp)
    # 2. Check single-vertex peeling (Theorem 2.10): w(N^+_sub(x)) <= w(x)
    m = submask
    while m:
        lb = m & -m
        x = lb.bit_length() - 1
        if weight_of_mask(w, adj[x] & submask) <= w[x]:
            nx_closed = ((1 << x) | adj[x]) & submask
            q_h = constructive_peel_half_cov(adj, w, submask ^ nx_closed)
            return lift_is_qk(adj, 1 << x, q_h)
        m ^= lb
    # 3. Check Acyclic-Remainder Peeling on singletons x in supp (Theorem 2.13(b))
    m = supp
    while m:
        lb = m & -m
        x = lb.bit_length() - 1
        np_x = adj[x] & submask
        rem_supp = supp & ~((1 << x) | np_x)
        if is_acyclic(adj, rem_supp) and total_w - weight_of_mask(w, np_x) >= total_w / 2:
            nx_closed = ((1 << x) | np_x) & submask
            q_h = acyclic_support_qk(adj, submask ^ nx_closed, rem_supp)
            return lift_is_qk(adj, 1 << x, q_h)
        m ^= lb
    raise AssertionError("No peeling step found (expected for |supp| >= 6 only)")


# ============================================================================
# Weighted King-Pair & Repair Primitives (Theorem 2.11 & Target 2.3)
# ============================================================================

def weighted_king_pair(adj, w, x):
    n = len(adj)
    comp = complement_adj(adj)
    nx = comp[x]
    if nx == 0:
        return 1 << x
    best_k = -1
    best_key = None
    m = nx
    while m:
        lb = m & -m
        k = lb.bit_length() - 1
        cov_sub = (1 << k) | (adj[k] & nx)
        w_cov = weight_of_mask(w, cov_sub)
        d_sub = bin(adj[k] & nx).count("1")
        key = (w_cov, d_sub)
        if best_key is None or key > best_key:
            best_key = key
            best_k = k
        m ^= lb
    return (1 << x) | (1 << best_k)

def repair_qw(adj, w, x):
    n = len(adj)
    full = (1 << n) - 1
    q = weighted_king_pair(adj, w, x)
    if is_qk(adj, q):
        return q, 0
    visited = {x}
    for step in range(1, n + 1):
        zx = full ^ npp_closed(adj, q)
        best_z = -1
        best_key = None
        m = zx
        while m:
            lb = m & -m
            z = lb.bit_length() - 1
            wz = weight_of_mask(w, (1 << z) | adj[z])
            dz = bin(adj[z] & zx).count("1")
            key = (wz, dz)
            if best_key is None or key > best_key:
                best_key = key
                best_z = z
            m ^= lb
        if is_qk(adj, 1 << best_z):
            return 1 << best_z, step
        q = weighted_king_pair(adj, w, best_z)
        if is_qk(adj, q):
            return q, step
        if best_z in visited:
            return None, -1
        visited.add(best_z)
    return None, -1


# ============================================================================
# Graph Generators
# ============================================================================

def gen_random_oriented_sc_alpha2(n, max_delta, rng):
    for _ in range(3000):
        comp = [0] * n
        deg = [0] * n
        edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(edges)
        p = rng.uniform(0.15, 0.55)
        for u, v in edges:
            if rng.random() > p:
                continue
            if max_delta is not None and (deg[u] >= max_delta or deg[v] >= max_delta):
                continue
            if comp[u] & comp[v]:
                continue
            comp[u] |= (1 << v)
            comp[v] |= (1 << u)
            deg[u] += 1
            deg[v] += 1
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if (comp[u] >> v) & 1:
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def gen_adversarial_d3(n, rng):
    for _ in range(2000):
        comp = [0] * n
        deg = [0] * n
        for b in [1, 2, 3]:
            comp[0] |= (1 << b)
            comp[b] |= 1
            deg[0] += 1
            deg[b] += 1
        extra_pairs = [(u, v) for u in range(1, n) for v in range(u + 1, n)
                       if not (u in (1, 2, 3) and v in (1, 2, 3))
                       and not (u in (1, 2, 3) and v == 4)]
        rng.shuffle(extra_pairs)
        p = rng.uniform(0.0, 0.7)
        for u, v in extra_pairs:
            if rng.random() > p:
                continue
            if deg[u] >= 3 or deg[v] >= 3:
                continue
            if comp[u] & comp[v]:
                continue
            comp[u] |= (1 << v)
            comp[v] |= (1 << u)
            deg[u] += 1
            deg[v] += 1
        adj = [0] * n
        adj[1] |= (1 << 2)
        adj[2] |= (1 << 3)
        adj[3] |= (1 << 1)
        adj[0] |= (1 << 4)
        adj[4] |= (1 << 1) | (1 << 2) | (1 << 3)
        for m in range(5, n):
            adj[m] |= 1
            if not ((comp[m] >> 4) & 1):
                adj[m] |= (1 << 4)
        for u in range(1, n):
            for v in range(u + 1, n):
                if (comp[u] >> v) & 1:
                    continue
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def petersen_oriented(rng):
    edges = [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9)
    ]
    comp = [0] * 10
    for u, v in edges:
        comp[u] |= (1 << v)
        comp[v] |= (1 << u)
    for _ in range(1000):
        adj = [0] * 10
        for u in range(10):
            for v in range(u + 1, 10):
                if (comp[u] >> v) & 1:
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def grotzsch_oriented(rng):
    edges = [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,1),(5,4),(6,0),(6,2),(7,1),(7,3),(8,2),(8,4),(9,3),(9,0),
        (10,5),(10,6),(10,7),(10,8),(10,9)
    ]
    comp = [0] * 11
    for u, v in edges:
        comp[u] |= (1 << v)
        comp[v] |= (1 << u)
    for _ in range(1000):
        adj = [0] * 11
        for u in range(11):
            for v in range(u + 1, 11):
                if (comp[u] >> v) & 1:
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def clebsch_oriented(rng):
    comp = [0] * 16
    for u in range(16):
        for v in range(u + 1, 16):
            d = bin(u ^ v).count("1")
            if d == 1 or d == 4:
                comp[u] |= (1 << v)
                comp[v] |= (1 << u)
    for _ in range(100):
        adj = [0] * 16
        for u in range(16):
            for v in range(u + 1, 16):
                if (comp[u] >> v) & 1:
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None


# ============================================================================
# Gates 1 - 7
# ============================================================================

def gate_1_audit_g8_nokr():
    adj = [16, 68, 136, 34, 14, 87, 157, 59]
    n = 8
    assert is_oriented(adj) and is_sc(adj)
    comp = complement_adj(adj)
    assert comp == [14, 1, 1, 1, 0, 0, 0, 0], f"Unexpected complement: {comp}"
    iss = indep_sets(adj)
    assert max(bin(m).count("1") for m in iss) == 2
    qks = all_qks(adj)
    kd = king_pairs(adj)
    lp_qk, w_qk = exact_lp_minimax(n, [nplus_closed(adj, q) for q in qks])
    lp_kd, w_kd = exact_lp_minimax(n, [nplus_closed(adj, q) for q in kd])
    assert lp_qk == Fraction(2, 3) and lp_kd == Fraction(2, 3)
    w_b = [Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3),
           Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    best_is = max(weight_of_mask(w_b, nplus_closed(adj, s)) for s in iss)
    maxs = [s for s in iss if weight_of_mask(w_b, nplus_closed(adj, s)) == best_is]
    assert best_is == Fraction(1) and maxs == [1 << 4]
    u_mask = ((1 << n) - 1) ^ npp_closed(adj, 1 << 4)
    assert u_mask == 1  # U = {0}
    for b, miss in [(1, 5), (2, 6), (3, 7)]:
        pair = 1 | (1 << b)
        assert is_indep(adj, pair) and not is_qk(adj, pair)
        assert (((1 << n) - 1) ^ npp_closed(adj, pair)) == (1 << miss)
    for v in [5, 6, 7]:
        assert (1 << v) in kd
        assert weight_of_mask(w_b, nplus_closed(adj, 1 << v)) == Fraction(2, 3)
    print("[PASS] Gate 1: Lane 262 Theorem 2.9 (G_8^{noKR}) audited in exact Fraction (LP = 2/3).")

def gate_2_audit_thm_2_10():
    rng = random.Random(26602)
    # Test peeling reduction on 100 arbitrary-alpha digraphs WITH digons and sources,
    # plus 120 oriented arbitrary-alpha digraphs with |supp(w)| <= 3.
    peel_checks = 0
    for _ in range(100):
        n = rng.randint(5, 9)
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    adj[u] |= (1 << v)
        # Build a weight with some vertex x satisfying w(N+(x)) <= w(x)
        w_raw = [Fraction(rng.randint(0, 5)) for _ in range(n)]
        x = rng.randrange(n)
        w_raw[x] = sum(w_raw[v] for v in range(n) if (adj[x] >> v) & 1) + Fraction(rng.randint(0, 3))
        if sum(w_raw) == 0:
            w_raw[x] = Fraction(1)
        s = sum(w_raw)
        w = [val / s for val in w_raw]
        assert weight_of_mask(w, adj[x]) <= w[x]
        full = (1 << n) - 1
        h_mask = full ^ ((1 << x) | adj[x])
        # Find a QK of H with weight >= (1/2) w(V(H)) by exact enumeration on H
        w_h = weight_of_mask(w, h_mask)
        if h_mask == 0:
            q_d = 1 << x
        else:
            # Find best QK of H
            best_qh = None
            best_cov = Fraction(-1)
            # enumerate subsets of h_mask (<= 2^8 = 256)
            verts = [v for v in range(n) if (h_mask >> v) & 1]
            for r in range(1, 1 << len(verts)):
                m = 0
                for i, v in enumerate(verts):
                    if (r >> i) & 1:
                        m |= (1 << v)
                if not is_indep(adj, m):
                    continue
                c1 = nplus_closed(adj, m) & h_mask
                c2 = nplus_closed(adj, c1) & h_mask
                if c2 == h_mask:
                    cov = weight_of_mask(w, c1)
                    if cov > best_cov:
                        best_cov = cov
                        best_qh = m
            assert best_qh is not None
            if best_cov >= w_h / 2:
                q_d = lift_is_qk(adj, 1 << x, best_qh)
                assert is_qk(adj, q_d)
                assert weight_of_mask(w, nplus_closed(adj, q_d)) >= Fraction(1, 2)
                peel_checks += 1
    assert peel_checks >= 90
    # 120 oriented arbitrary-alpha |supp(w)| <= 3 constructive closures
    for _ in range(120):
        n = rng.randint(5, 11)
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.35:
                    adj[u] |= (1 << v)
                elif r < 0.70:
                    adj[v] |= (1 << u)
        k = rng.randint(1, 3)
        supp = rng.sample(range(n), k)
        w_raw = [Fraction(0)] * n
        for v in supp:
            w_raw[v] = Fraction(rng.randint(1, 10))
        s = sum(w_raw)
        w = [val / s for val in w_raw]
        q = constructive_peel_half_cov(adj, w)
        assert is_qk(adj, q)
        assert weight_of_mask(w, nplus_closed(adj, q)) >= Fraction(1, 2)
    print(f"[PASS] Gate 2: Lane 262 Theorem 2.10 audited ({peel_checks} digon/source lifts + 120/120 |supp|<=3 lifts).")

def gate_3_audit_thm_2_11_and_2_8_note():
    rng = random.Random(26603)
    # 1. Verify King-Pair Psi-Identity on 100 oriented alpha(D) <= 2 digraphs
    for _ in range(100):
        n = rng.randint(6, 10)
        adj = gen_random_oriented_sc_alpha2(n, None, rng)
        w_raw = [Fraction(rng.randint(0, 7)) for _ in range(n)]
        if sum(w_raw) == 0:
            w_raw[0] = Fraction(1)
        s = sum(w_raw)
        w = [val / s for val in w_raw]
        lhs = sum(w[x] * weight_of_mask(w, nplus_closed(adj, weighted_king_pair(adj, w, x))) for x in range(n))
        rhs = (1 + sum(x * x for x in w)) / 2
        assert lhs >= rhs >= Fraction(n + 1, 2 * n)
    # 2. Verify |M^-_{0,0}| <= 2 at Delta(D_bar) <= 3 on 100 adversarial instances
    for _ in range(100):
        n = rng.randint(8, 11)
        adj = gen_adversarial_d3(n, rng)
        comp = complement_adj(adj)
        assert max(bin(c).count("1") for c in comp) <= 3
        b_mask = comp[0]
        assert b_mask == 14  # {1, 2, 3}
        m_00 = [v for v in range(5, n) if (comp[v] & b_mask) == b_mask]
        assert len(m_00) <= 2
    # 3. Verify Theorem 2.8 precision note on G_9^KR
    adj_g9 = [384, 260, 264, 258, 161, 193, 145, 270, 112]
    b_mask = 14  # {1,2,3}
    m_minus = [4, 5, 6]
    # All m in M^- have deg^-_B(m) = 0 (no arc from B to m) AND deg^+_B(m) = 0
    for m in m_minus:
        deg_in_b = sum(1 for b in [1, 2, 3] if (adj_g9[b] >> m) & 1)
        deg_out_b = bin(adj_g9[m] & b_mask).count("1")
        assert deg_in_b == 0 and deg_out_b == 0
    # In G_8^{noKR}, 5,6,7 have deg^-_B(m) = 1 (not in M^-_0!) and deg^+_B(m) = 2
    adj_g8 = [16, 68, 136, 34, 14, 87, 157, 59]
    for m in [5, 6, 7]:
        deg_in_b = sum(1 for b in [1, 2, 3] if (adj_g8[b] >> m) & 1)
        assert deg_in_b == 1
    print("[PASS] Gate 3: Lane 262 Theorem 2.11 (100/100 Psi + 100/100 |M^-_{0,0}|<=2) & Thm 2.8 note audited.")

def gate_4_new_thms_2_12_and_2_13():
    rng = random.Random(26604)
    # 1. Theorem 2.12: Independent-Set Weight-Peeling on 100 digraphs with digons & |S| >= 2
    checked_is = 0
    for _ in range(100):
        n = rng.randint(6, 9)
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.30:
                    adj[u] |= (1 << v)
        iss = [m for m in indep_sets(adj) if bin(m).count("1") >= 2]
        if not iss:
            continue
        s_mask = rng.choice(iss)
        np_s = nplus_closed(adj, s_mask) ^ s_mask
        w_raw = [Fraction(rng.randint(1, 4)) for _ in range(n)]
        # Ensure w(N+(S)) <= w(S)
        need = sum(w_raw[v] for v in range(n) if (np_s >> v) & 1)
        have = sum(w_raw[v] for v in range(n) if (s_mask >> v) & 1)
        if have < need:
            v0 = (s_mask & -s_mask).bit_length() - 1
            w_raw[v0] += (need - have)
        tot = sum(w_raw)
        w = [val / tot for val in w_raw]
        assert weight_of_mask(w, np_s) <= weight_of_mask(w, s_mask)
        h_mask = ((1 << n) - 1) ^ (s_mask | np_s)
        w_h = weight_of_mask(w, h_mask)
        if h_mask == 0:
            q_d = s_mask
        else:
            verts = [v for v in range(n) if (h_mask >> v) & 1]
            best_qh = None
            best_cov = Fraction(-1)
            for r in range(1, 1 << len(verts)):
                m = 0
                for i, v in enumerate(verts):
                    if (r >> i) & 1:
                        m |= (1 << v)
                if not is_indep(adj, m):
                    continue
                c1 = nplus_closed(adj, m) & h_mask
                c2 = nplus_closed(adj, c1) & h_mask
                if c2 == h_mask:
                    cov = weight_of_mask(w, c1)
                    if cov > best_cov:
                        best_cov = cov
                        best_qh = m
            assert best_qh is not None
            if best_cov >= w_h / 2:
                q_d = lift_is_qk(adj, s_mask, best_qh)
                assert is_qk(adj, q_d)
                assert weight_of_mask(w, nplus_closed(adj, q_d)) >= Fraction(1, 2)
                checked_is += 1
    assert checked_is >= 80

    # 2. Theorem 2.13(a) & (b): Acyclic-Remainder 100%-Coverage & Peeling on 120 digraphs (with digons outside R)
    for _ in range(120):
        n = rng.randint(6, 11)
        adj = [0] * n
        # Make vertices 0..k-1 acyclic (DAG)
        k = rng.randint(2, min(5, n - 1))
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if u < k and v < k:
                    if u < v and rng.random() < 0.6:
                        adj[u] |= (1 << v)
                else:
                    if rng.random() < 0.35:
                        adj[u] |= (1 << v)
        r_mask = (1 << k) - 1
        assert is_acyclic(adj, r_mask)
        q = acyclic_support_qk(adj, (1 << n) - 1, r_mask)
        assert is_qk(adj, q)
        assert (nplus_closed(adj, q) & r_mask) == r_mask  # 100% 1-coverage of R!
    print(f"[PASS] Gate 4: NEW Theorems 2.12 ({checked_is} IS-peels) & 2.13 (120/120 100%-DAG-coverage) verified.")

def gate_5_new_thm_2_14_supp5():
    # 1. Exhaustive verification of all 729 oriented 4-vertex and 59,049 oriented 5-vertex supports
    for k in (4, 5):
        full = (1 << k) - 1
        pairs = list(combinations(range(k), 2))
        survivors = 0
        for choices in product((0, 1, 2), repeat=len(pairs)):
            adj = [0] * k
            for (u, v), ch in zip(pairs, choices):
                if ch == 1:
                    adj[u] |= (1 << v)
                elif ch == 2:
                    adj[v] |= (1 << u)
            if any(adj[u] == 0 for u in range(k)):
                continue
            hi = [u for u in range(k) if bin(adj[u]).count("1") >= 2]
            if not hi:
                continue
            if k == 5:
                # Quick sound filter: if u, v have d+ >= 2, |R| <= 2 => R acyclic => w(N+(u)), w(N+(v)) > 1/2
                if any((adj[hi[i]] & adj[hi[j]]) == 0 for i in range(len(hi)) for j in range(i + 1, len(hi))):
                    continue
            ineqs = []
            for u in range(k):
                c = [-1 if v == u else (1 if (adj[u] >> v) & 1 else 0) for v in range(k)]
                ineqs.append((c, Fraction(0)))
                rem = full ^ ((1 << u) | adj[u])
                if is_acyclic(adj, rem):
                    c2 = [1 if (adj[u] >> v) & 1 else 0 for v in range(k)]
                    ineqs.append((c2, Fraction(1, 2)))
            ok, _ = lp_feasible_strict(k, ineqs)
            if ok:
                survivors += 1
        assert survivors == 0, f"Unexpected survivor at k={k}"

    # 2. Constructive verification on 200 arbitrary-alpha oriented digraphs (n=6..12) with |supp(w)| in {4, 5}
    rng = random.Random(26605)
    for _ in range(200):
        n = rng.randint(6, 12)
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.35:
                    adj[u] |= (1 << v)
                elif r < 0.70:
                    adj[v] |= (1 << u)
        k = rng.choice([4, 5])
        supp = rng.sample(range(n), k)
        w_raw = [Fraction(0)] * n
        for v in supp:
            w_raw[v] = Fraction(rng.randint(1, 20))
        s = sum(w_raw)
        w = [val / s for val in w_raw]
        q = constructive_peel_half_cov(adj, w)
        assert is_qk(adj, q)
        assert weight_of_mask(w, nplus_closed(adj, q)) >= Fraction(1, 2)

    # 3. Sharpness witness at |supp(w)| = 6: 6-vertex tournament T_6* under w = (1/5,1/5,1/5,2/15,2/15,2/15)
    # A={0,1,2} (0->1->2->0), B={3,4,5} (3->5->4->3), 0->3,1->4,2->5, 3->1,2, 4->2,0, 5->0,1.
    adj_t6 = [
        (1 << 1) | (1 << 3),
        (1 << 2) | (1 << 4),
        (1 << 0) | (1 << 5),
        (1 << 5) | (1 << 1) | (1 << 2),
        (1 << 3) | (1 << 2) | (1 << 0),
        (1 << 4) | (1 << 0) | (1 << 1),
    ]
    assert is_oriented(adj_t6) and is_sc(adj_t6)
    w_t6 = [Fraction(1, 5), Fraction(1, 5), Fraction(1, 5),
            Fraction(2, 15), Fraction(2, 15), Fraction(2, 15)]
    assert sum(w_t6) == 1
    for u in range(6):
        assert weight_of_mask(w_t6, adj_t6[u]) > w_t6[u]
        rem = 63 ^ ((1 << u) | adj_t6[u])
        if is_acyclic(adj_t6, rem):
            assert weight_of_mask(w_t6, adj_t6[u]) > Fraction(1, 2)
    print("[PASS] Gate 5: NEW Theorem 2.14 (|supp(w)|<=5 universal closure: 729+59,049 exhaustive, 200/200 lifts, T_6* sharp at 6).")

def gate_6_new_thm_2_15_disjoint_zi():
    rng = random.Random(26606)
    checked = 0
    deg0_rescues = 0
    for n in [8, 9, 10, 11]:
        for _ in range(50):
            adj = gen_adversarial_d3(n, rng)
            if adj is None:
                continue
            full = (1 << n) - 1
            comp = complement_adj(adj)
            if (full ^ npp_closed(adj, 1 << 4)) != 1:
                continue
            checked += 1
            z_sets = [full ^ npp_closed(adj, 1 | (1 << b)) for b in [1, 2, 3]]
            assert (z_sets[0] & z_sets[1]) == 0
            assert (z_sets[1] & z_sets[2]) == 0
            assert (z_sets[0] & z_sets[2]) == 0
            prev_b = [3, 1, 2]
            next_b = [2, 3, 1]
            for i in range(3):
                zi = z_sets[i]
                if zi == 0:
                    continue
                m = zi
                all_deg0 = True
                while m:
                    lb = m & -m
                    z = lb.bit_length() - 1
                    # Unique in-neighbor in B is b_{i-1}
                    assert (adj[prev_b[i]] >> z) & 1
                    assert not ((adj[i + 1] >> z) & 1)
                    assert not ((adj[next_b[i]] >> z) & 1)
                    # Inclusion {u*} u N+(u*) u {b_i, b_{i+1}} subset N+(z) u N_comp(z)
                    req = 1 | adj[0] | (1 << (i + 1)) | (1 << next_b[i])
                    assert (req & ~(adj[z] | comp[z])) == 0
                    if comp[z] != 0:
                        all_deg0 = False
                    m ^= lb
                if all_deg0:
                    # Pick king z* of tournament D[Z_i]
                    z_star = -1
                    m = zi
                    while m:
                        lb = m & -m
                        z = lb.bit_length() - 1
                        c1 = (1 << z) | (adj[z] & zi)
                        c2 = c1
                        t = c1
                        while t:
                            lb2 = t & -t
                            u = lb2.bit_length() - 1
                            c2 |= (adj[u] & zi)
                            t ^= lb2
                        if c2 == zi:
                            z_star = z
                            break
                        m ^= lb
                    assert z_star != -1
                    assert is_qk(adj, 1 << z_star)
                    req = (1 << z_star) | 1 | adj[0] | (1 << (i + 1)) | (1 << next_b[i])
                    assert (req & ~nplus_closed(adj, 1 << z_star)) == 0
                    deg0_rescues += 1
    assert checked >= 60 and deg0_rescues >= 10
    print(f"[PASS] Gate 6: NEW Theorem 2.15 (Disjoint-Z_i & Deg-0-Z_i Rescue: {checked}/{checked} disjoint, {deg0_rescues}/{deg0_rescues} singleton-king rescues).")

def gate_7_weighted_king_pair_repair():
    rng = random.Random(26607)
    graphs = [
        ("C6(1,2)", [(1 << ((i + 1) % 6)) | (1 << ((i + 2) % 6)) for i in range(6)]),
        ("G_8^noKR", [16, 68, 136, 34, 14, 87, 157, 59]),
        ("G_9^KR", [384, 260, 264, 258, 161, 193, 145, 270, 112]),
    ]
    for i in range(5):
        graphs.append((f"Petersen_{i}", petersen_oriented(rng)))
    for i in range(5):
        graphs.append((f"Grotzsch_{i}", grotzsch_oriented(rng)))
    for i in range(5):
        graphs.append((f"Clebsch_{i}", clebsch_oriented(rng)))
    for n in [7, 8, 9, 10, 11]:
        for i in range(40):
            g = gen_random_oriented_sc_alpha2(n, None, rng)
            if g:
                graphs.append((f"rand_n{n}_{i}", g))

    non_tourn_zx = 0
    non_qk_total = 0
    min_avg = Fraction(1)
    for name, adj in graphs:
        n = len(adj)
        full = (1 << n) - 1
        comp = complement_adj(adj)
        ws = [[Fraction(1, n)] * n]
        w_r = [Fraction(rng.choice([0, 1, 2, 3, 5])) for _ in range(n)]
        if sum(w_r) > 0:
            s = sum(w_r)
            ws.append([x / s for x in w_r])
        for w in ws:
            avg = Fraction(0)
            for x in range(n):
                q0 = weighted_king_pair(adj, w, x)
                if not is_qk(adj, q0):
                    non_qk_total += 1
                    zx = full ^ npp_closed(adj, q0)
                    # Verify inclusion {z} u N+[Q_w(x)] subset N+[z] u N_comp(z) for all z in Z_x
                    cov_q0 = nplus_closed(adj, q0)
                    m = zx
                    while m:
                        lb = m & -m
                        z = lb.bit_length() - 1
                        assert ((cov_q0 | (1 << z)) & ~((1 << z) | adj[z] | comp[z])) == 0
                        if comp[z] & zx:
                            non_tourn_zx += 1
                        m ^= lb
                qr, _ = repair_qw(adj, w, x)
                assert qr is not None and is_qk(adj, qr)
                avg += w[x] * weight_of_mask(w, nplus_closed(adj, qr))
            assert avg >= Fraction(1, 2), f"repair_qw avg < 1/2 on {name}: {avg}"
            if avg < min_avg:
                min_avg = avg
    assert non_tourn_zx > 0  # confirms Z_x is NOT always a tournament
    print(f"[PASS] Gate 7: repair_qw verified on {len(graphs)} graphs (non_qk={non_qk_total}, non_tourn_Z_x={non_tourn_zx}, 0 cycles, min_avg={min_avg} >= 1/2).")

def main():
    gate_1_audit_g8_nokr()
    gate_2_audit_thm_2_10()
    gate_3_audit_thm_2_11_and_2_8_note()
    gate_4_new_thms_2_12_and_2_13()
    gate_5_new_thm_2_14_supp5()
    gate_6_new_thm_2_15_disjoint_zi()
    gate_7_weighted_king_pair_repair()
    print("\nALL 7/7 EXACT FRACTION GATES PASSED.")

if __name__ == "__main__":
    main()
