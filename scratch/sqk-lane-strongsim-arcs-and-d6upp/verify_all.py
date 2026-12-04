#!/usr/bin/env python3
"""
Exact integer and Fraction verification suite for Lane 131:
  Suite 1: Target 1 Theorem 1.1 (Transitive-Out Arc Deletion) — constructive lifting in exact Fraction.
  Suite 2: Target 1 Theorem 1.2 (2-Vertex-Connectedness / 1-Cut-Vertex Reduction via Source-Contraction
           zero_c_split + 3-Bucket Coupling) — constructive lifting in exact Fraction on diverse D1 v_c D2
           including disjoint-interval pairs like T4 v_c C4 (p1=0, p2=1/2) and multi-source |S2|>=2!
  Suite 3: Target 2 Sink-Free Delta^+(D) <= 6 Airtight Theorem U++ witnesses:
           - Cay(Z_12, {1,3,7}) + 3p(parity-2) (n=48, 8/48 at 0)
           - NEW tightest Bip3reg(side=4, digons) + 3p(parity-2) (n=32, ONLY 4/32 at 0)
           - C_3[I_2] + 4p(prev-all) (n=30, 6/30 at 0)
           - Exact verification of Proposition 2.1 (Pigeonhole Obstruction) & sharpness at Delta^+=7.
"""

from fractions import Fraction
import random
import sys


def all_qks(n, out_adj, ignore_2dom=0):
    """Return all independent sets Q (bitmasks) that 2-dominate all vertices not in ignore_2dom."""
    full = (1 << n) - 1
    need = full & ~ignore_2dom
    qks = []
    for m in range(0, 1 << n):
        indep = True
        np = m
        for u in range(n):
            if (m >> u) & 1:
                if out_adj[u] & m:
                    indep = False
                    break
                np |= out_adj[u]
        if not indep:
            continue
        npp = np
        for u in range(n):
            if (np >> u) & 1:
                npp |= out_adj[u]
        if (npp & need) == need:
            qks.append(m)
    return qks


def verify_strongsim_dist(n, out_adj, dist, ignore_2dom=0, label=""):
    """Verify in exact Fraction that dist = [(mask, Fraction)] is a valid (Forced-Seed) StrongSim dist."""
    full = (1 << n) - 1
    need = full & ~ignore_2dom
    total = sum(w for _, w in dist)
    assert total == Fraction(1), f"{label}: total prob {total} != 1"
    p_in = [Fraction(0)] * n
    p_cov = [Fraction(0)] * n
    for m, w in dist:
        assert w >= 0, f"{label}: negative weight {w}"
        if w == 0:
            continue
        np = m
        for u in range(n):
            if (m >> u) & 1:
                assert (out_adj[u] & m) == 0, f"{label}: Q={m} not independent"
                np |= out_adj[u]
        npp = np
        for u in range(n):
            if (np >> u) & 1:
                npp |= out_adj[u]
        assert (npp & need) == need, f"{label}: Q={m} fails 2-domination"
        for v in range(n):
            if (m >> v) & 1:
                p_in[v] += w
            if (np >> v) & 1:
                p_cov[v] += w
    for v in range(n):
        assert p_in[v] <= Fraction(1, 2), f"{label}: Pr[{v} in Q]={p_in[v]} > 1/2"
        assert p_cov[v] >= Fraction(1, 2), f"{label}: Pr[{v} in N^+[Q]]={p_cov[v]} < 1/2"
    return p_in, p_cov


def solve_strongsim_exact(n, out_adj, ignore_2dom=0):
    """Exact rational Simplex solver for (Forced-Seed) StrongSim using Fraction."""
    qks = all_qks(n, out_adj, ignore_2dom)
    k = len(qks)
    if k == 0:
        return None
    # Use scipy if available? No, pure exact Fraction simplex for small n (n<=8)!
    # Actually for small n, scipy.optimize.linprog isn't needed; exact rational simplex on k<=40 is instant.
    A = []
    b = []
    A.append([Fraction(1)] * k); b.append(Fraction(1))
    A.append([Fraction(-1)] * k); b.append(Fraction(-1))
    for v in range(n):
        r_in = [Fraction(1 if ((q >> v) & 1) else 0) for q in qks]
        r_cov = []
        for q in qks:
            np = q
            for u in range(n):
                if (q >> u) & 1:
                    np |= out_adj[u]
            r_cov.append(Fraction(-1 if ((np >> v) & 1) else 0))
        A.append(r_in); b.append(Fraction(1, 2))
        A.append(r_cov); b.append(Fraction(-1, 2))

    m = len(A)
    T = [[Fraction(0)] * (k + 2) for _ in range(m + 2)]
    B = [k + i for i in range(m)]
    N = list(range(k)) + [-1]
    for i in range(m):
        for j in range(k):
            T[i][j] = A[i][j]
        T[i][k] = Fraction(-1)
        T[i][k + 1] = b[i]
    T[m + 1][k] = Fraction(1)

    def pivot(r, s):
        inv = Fraction(1) / T[r][s]
        for i in range(m + 2):
            if i == r:
                continue
            f = T[i][s] * inv
            if f == 0:
                continue
            for j in range(k + 2):
                if j != s:
                    T[i][j] -= f * T[r][j]
        for j in range(k + 2):
            if j != s:
                T[r][j] *= inv
        for i in range(m + 2):
            if i != r:
                T[i][s] *= -inv
        T[r][s] = inv
        B[r], N[s] = N[s], B[r]

    def phase(ph):
        row = m + 1 if ph == 1 else m
        while True:
            s = -1
            for j in range(k + 1):
                if ph == 2 and N[j] == -1:
                    continue
                if s == -1 or T[row][j] < T[row][s] or (T[row][j] == T[row][s] and N[j] < N[s]):
                    s = j
            if T[row][s] >= 0:
                return True
            r = -1
            for i in range(m):
                if T[i][s] <= 0:
                    continue
                if r == -1:
                    r = i
                else:
                    lhs = T[i][k + 1] / T[i][s]
                    rhs = T[r][k + 1] / T[r][s]
                    if lhs < rhs or (lhs == rhs and B[i] < B[r]):
                        r = i
            if r == -1:
                return False
            pivot(r, s)

    r0 = min(range(m), key=lambda i: T[i][k + 1])
    if T[r0][k + 1] < 0:
        pivot(r0, k)
        if not phase(1) or T[m + 1][k + 1] < 0:
            return None
        for i in range(m):
            if B[i] == -1:
                s = min(range(k + 1), key=lambda j: (T[i][j], N[j]))
                pivot(i, s)
    if not phase(2):
        return None
    x = [Fraction(0)] * k
    for i in range(m):
        if 0 <= B[i] < k:
            x[B[i]] = T[i][k + 1]
    return [(qks[j], x[j]) for j in range(k) if x[j] > 0]


# ============================================================================
# SUITE 1: Theorem 1.1 — Transitive-Out Arc Deletion (Exact Fraction Lifting)
# ============================================================================
def run_suite_1():
    print("=== Suite 1: Theorem 1.1 (Transitive-Out Arc Deletion) — Exact Fraction Lifting ===")
    rng = random.Random(101)
    verified = 0
    for n in [4, 5, 6]:
        for _ in range(30):
            # Build random source-free digraph D with a transitive-out arc u -> v (d^-(v) >= 2, N^+(v) <= N^+[u])
            out = [0] * n
            for i in range(n):
                out[i] |= (1 << ((i + 1) % n))
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < 0.35:
                        out[u] |= (1 << v)
            # Find an arc u -> v with d^-(v) >= 2 and N^+(v) <= N^+[u]
            found = None
            for u in range(n):
                for v in range(n):
                    if not ((out[u] >> v) & 1):
                        continue
                    din_v = sum(1 for x in range(n) if (out[x] >> v) & 1)
                    if din_v < 2:
                        continue
                    np_u = out[u] | (1 << u)
                    if (out[v] & ~np_u) == 0:
                        found = (u, v)
                        break
                if found:
                    break
            if not found:
                continue
            u, v = found
            out_prime = list(out)
            out_prime[u] &= ~(1 << v)
            dist_prime = solve_strongsim_exact(n, out_prime)
            assert dist_prime is not None
            verify_strongsim_dist(n, out_prime, dist_prime, label=f"D'(n={n})")
            # Apply Theorem 1.1 lifting map: Q~ = Q \ {v} if {u, v} <= Q else Q
            lifted = {}
            for q, w in dist_prime:
                qt = (q & ~(1 << v)) if (((q >> u) & 1) and ((q >> v) & 1)) else q
                lifted[qt] = lifted.get(qt, Fraction(0)) + w
            dist_lifted = list(lifted.items())
            verify_strongsim_dist(n, out, dist_lifted, label=f"D_lifted(n={n}, {u}->{v})")
            verified += 1
    assert verified >= 25
    print(f"  PASS: {verified}/{verified} exact Fraction Transitive-Out Arc Deletion lifts verified!")


# ============================================================================
# SUITE 2: Theorem 1.2 — 1-Cut-Vertex 2-Connectedness (Exact Fraction Coupling)
# ============================================================================
def lift_cut_vertex_exact(n1, out1, c1, n2, out2, c2):
    """
    Constructively lift StrongSim(D1), StrongSim(D2), and Forced-Seed StrongSim((D2-{c2})/S2, {s*})
    to an exact Fraction StrongSim distribution on D = D1 v_c D2!
    Vertex numbering of D:
      0 = c
      1 .. n1-1 = V1 (mapped from V(D1)\{c1})
      n1 .. n1+n2-2 = V2 (mapped from V(D2)\{c2})
    """
    # Reindex D1 so c1 -> 0, D2 so c2 -> 0
    def reindex(n, out, c):
        perm = [c] + [v for v in range(n) if v != c]
        inv = [0] * n
        for i, v in enumerate(perm):
            inv[v] = i
        nout = [0] * n
        for u in range(n):
            for v in range(n):
                if (out[u] >> v) & 1:
                    nout[inv[u]] |= (1 << inv[v])
        return nout

    o1 = reindex(n1, out1, c1)
    o2 = reindex(n2, out2, c2)

    lam1 = solve_strongsim_exact(n1, o1)
    lam2 = solve_strongsim_exact(n2, o2)
    assert lam1 is not None and lam2 is not None

    p1 = sum(w for q, w in lam1 if q & 1)
    p2 = sum(w for q, w in lam2 if q & 1)

    # Ensure p1 <= p2 by swapping if needed
    swapped = False
    if p1 > p2:
        n1, n2 = n2, n1
        o1, o2 = o2, o1
        lam1, lam2 = lam2, lam1
        p1, p2 = p2, p1
        swapped = True

    N = n1 + n2 - 1
    outD = [0] * N
    for u in range(n1):
        for v in range(n1):
            if (o1[u] >> v) & 1:
                outD[u] |= (1 << v)
    def map2(x):
        return 0 if x == 0 else (n1 - 1 + x)
    for u in range(n2):
        for v in range(n2):
            if (o2[u] >> v) & 1:
                outD[map2(u)] |= (1 << map2(v))

    def embed1(q1):
        return q1
    def embed2(q2):
        m = 0
        for x in range(n2):
            if (q2 >> x) & 1:
                m |= (1 << map2(x))
        return m

    # Subcase A: p2 == 0 => p1 == 0
    if p2 == 0:
        dist = {}
        for q1, w1 in lam1:
            for q2, w2 in lam2:
                m = embed1(q1) | embed2(q2)
                dist[m] = dist.get(m, Fraction(0)) + w1 * w2
        verify_strongsim_dist(N, outD, list(dist.items()), label="CutVertex(p1=p2=0)")
        return N, outD, list(dist.items()), p1, p2, 0

    # Subcase B: p2 > 0, gamma = p1 / p2 in [0, 1]
    gamma = p1 / p2

    # Build H2 = D2 - {0} (vertices 1..n2-1, shifted to 0..n2-2)
    nh2 = n2 - 1
    oh2 = [0] * nh2
    in_h2 = [0] * nh2
    for u in range(1, n2):
        for v in range(1, n2):
            if (o2[u] >> v) & 1:
                oh2[u - 1] |= (1 << (v - 1))
                in_h2[v - 1] |= (1 << (u - 1))
    S2 = [u for u in range(nh2) if in_h2[u] == 0]

    # Build zero_c_split (alpha2, beta2) each of total mass 1/2 (embedded in D2 indices 1..n2-1)
    alpha2 = []  # [(mask_in_D2, w)], sum = 1/2
    beta2 = []   # [(mask_in_D2, w)], sum = 1/2
    if len(S2) == 0:
        mu_h2 = solve_strongsim_exact(nh2, oh2)
        assert mu_h2 is not None
        for q, w in mu_h2:
            q_d2 = q << 1
            alpha2.append((q_d2, w / 2))
            beta2.append((q_d2, w / 2))
    else:
        # Contract S2 to single source vertex s* = 0; remaining vertices 1..nh2-|S2|
        non_S2 = [u for u in range(nh2) if u not in S2]
        n_star = 1 + len(non_S2)
        idx_map = {u: i + 1 for i, u in enumerate(non_S2)}
        o_star = [0] * n_star
        for s in S2:
            for v in non_S2:
                if (oh2[s] >> v) & 1:
                    o_star[0] |= (1 << idx_map[v])
        for u in non_S2:
            for v in non_S2:
                if (oh2[u] >> v) & 1:
                    o_star[idx_map[u]] |= (1 << idx_map[v])
        mu_star = solve_strongsim_exact(n_star, o_star, ignore_2dom=1)
        assert mu_star is not None
        verify_strongsim_dist(n_star, o_star, mu_star, ignore_2dom=1, label="H2/S2")
        # Un-contract s* -> S2
        for q_st, w in mu_star:
            q_d2 = 0
            for u in non_S2:
                if (q_st >> idx_map[u]) & 1:
                    q_d2 |= (1 << (u + 1))
            if q_st & 1:
                for s in S2:
                    q_d2 |= (1 << (s + 1))
                beta2.append((q_d2, w))
            else:
                alpha2.append((q_d2, w))
        assert sum(w for _, w in beta2) == Fraction(1, 2)
        assert sum(w for _, w in alpha2) == Fraction(1, 2)

    # Partition lam1 into E0 (0 in Q1), E1 (0 in N^+(Q1)), E2 (0 not in N^+[Q1])
    E0, E1, E2 = [], [], []
    for q1, w1 in lam1:
        if q1 & 1:
            E0.append((q1, w1))
        else:
            np1 = q1
            for u in range(n1):
                if (q1 >> u) & 1:
                    np1 |= o1[u]
            if np1 & 1:
                E1.append((q1, w1))
            else:
                E2.append((q1, w1))
    q1_mass = sum(w for _, w in E1)
    r1_mass = sum(w for _, w in E2)
    assert p1 + q1_mass >= Fraction(1, 2)
    assert r1_mass <= Fraction(1, 2)

    # Buckets on side 2 (total mass 1):
    B0 = [(q2, gamma * w2) for q2, w2 in lam2 if q2 & 1]
    B_self = [(q2, gamma * w2) for q2, w2 in lam2 if not (q2 & 1)] + [
        (q2, (1 - gamma) * w2) for q2, w2 in beta2
    ]
    B_alpha = [(q2, (1 - gamma) * w2) for q2, w2 in alpha2]

    M_self = sum(w for _, w in B_self)
    assert M_self >= r1_mass, f"M_self={M_self} < r1={r1_mass}"

    dist = {}
    def pair_buckets(left, right, mass):
        if mass == 0:
            return
        ml = sum(w for _, w in left)
        mr = sum(w for _, w in right)
        assert ml == mass and mr == mass
        for q1, w1 in left:
            for q2, w2 in right:
                m = embed1(q1) | embed2(q2)
                dist[m] = dist.get(m, Fraction(0)) + (w1 * w2) / mass

    # 1. Pair E0 with B0 (mass p1)
    pair_buckets(E0, B0, p1)

    # 2. Split B_self into r1_mass (paired with E2) and (M_self - r1_mass) (paired with E1)
    if M_self > 0:
        frac_r1 = r1_mass / M_self
        B_self_for_E2 = [(q2, w * frac_r1) for q2, w in B_self if w > 0]
        B_self_for_E1 = [(q2, w * (1 - frac_r1)) for q2, w in B_self if w > 0]
    else:
        B_self_for_E2, B_self_for_E1 = [], []

    pair_buckets(E2, B_self_for_E2, r1_mass)
    pair_buckets(E1, B_self_for_E1 + B_alpha, q1_mass)

    dist_list = [(m, w) for m, w in dist.items() if w > 0]
    verify_strongsim_dist(N, outD, dist_list, label=f"CutVertex(p1={p1},p2={p2},|S2|={len(S2)})")
    return N, outD, dist_list, p1, p2, len(S2)


def run_suite_2():
    print("\n=== Suite 2: Theorem 1.2 (2-Vertex-Connectedness / 1-Cut-Vertex Coupling) — Exact Fraction ===")
    # Explicit hard witness 1: T4 (c=2 non-king, p1=0 forced!) v_c C4 (p2=1/2 forced!)
    T4 = [0b0110, 0b1100, 0b1000, 0b0001]  # 0->1,2; 1->2,3; 2->3; 3->0
    C4 = [0b0010, 0b0100, 0b1000, 0b0001]
    N, _, _, p1, p2, s2 = lift_cut_vertex_exact(4, T4, 2, 4, C4, 0)
    print(f"  PASS T4(non-king) v_c C4 (n={N}): p1={p1}, p2={p2}, |S2|={s2} -> EXACT StrongSim(D)!")

    # Explicit hard witness 2: T4 (c=2, p1=0) v_c D_multiS (|S2| = 2 sources in D2-{c}!)
    # D_multiS (n=5): c=0 -> {1, 2} (both d^-=1!), 1->3, 2->4, 3->4, 4->3, 3->0, 4->0 (strongly connected!)
    D_multiS = [0b00110, 0b01000, 0b10000, 0b10001, 0b01001]
    N, _, _, p1, p2, s2 = lift_cut_vertex_exact(4, T4, 2, 5, D_multiS, 0)
    print(f"  PASS T4(non-king) v_c D_multiS (n={N}): p1={p1}, p2={p2}, |S2|={s2} -> EXACT StrongSim(D)!")

    # Explicit hard witness 3: 40 random pairs of strongly connected oriented digraphs (n1, n2 in {3,4,5})
    rng = random.Random(202)
    cnt = 0
    multi_s2_cnt = 0
    for _ in range(40):
        def rand_sc(n):
            out = [0] * n
            for i in range(n):
                out[i] |= (1 << ((i + 1) % n))
            for _ in range(rng.randint(0, n)):
                u, v = rng.randrange(n), rng.randrange(n)
                if u != v and not ((out[v] >> u) & 1):
                    out[u] |= (1 << v)
            return out
        n1, n2 = rng.choice([3, 4, 5]), rng.choice([3, 4, 5])
        o1, o2 = rand_sc(n1), rand_sc(n2)
        c1, c2 = rng.randrange(n1), rng.randrange(n2)
        _, _, _, _, _, s2 = lift_cut_vertex_exact(n1, o1, c1, n2, o2, c2)
        cnt += 1
        if s2 >= 2:
            multi_s2_cnt += 1
    print(f"  PASS {cnt}/{cnt} random oriented SC 1-cut-vertex couplings verified in exact Fraction (incl. {multi_s2_cnt} with |S2|>=2)!")


# ============================================================================
# SUITE 3: Target 2 — Sink-Free Delta^+(D) <= 6 Airtight Theorem U++ Witnesses
# ============================================================================
def eval_upp_exact(n, out_adj):
    """Exact integer evaluation of Airtight Theorem U++ at every vertex v."""
    in_adj = [[] for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            in_adj[v].append(u)
    results = []
    for v in range(n):
        Npv = set(out_adj[v]) | {v}
        S = [w for w in range(n) if w not in Npv and len(in_adj[w]) > 0 and all(u in Npv for u in in_adj[w])]
        S_set = set(S)
        U = Npv | S_set
        T = sorted({w for s in S for w in out_adj[s] if w not in U})
        a1 = 0 if any(u in S_set for u in in_adj[v]) else 1
        Npv_list = sorted(Npv) if a1 == 0 else []
        num_req = len(T) + len(S) + len(Npv_list)
        cover = [[] for _ in range(len(S))]
        for i, s in enumerate(S):
            r1 = {s} | set(out_adj[s])
            r2 = set(r1)
            for x in out_adj[s]:
                r2.update(out_adj[x])
            for j, t in enumerate(T):
                if t in r1:
                    cover[i].append(j)
            for j, s2 in enumerate(S):
                if s2 in r2:
                    cover[i].append(len(T) + j)
            for j, u in enumerate(Npv_list):
                if u in r2:
                    cover[i].append(len(T) + len(S) + j)
        req_by = [[] for _ in range(num_req)]
        for i in range(len(S)):
            for r in cover[i]:
                req_by[r].append(i)
        if any(len(rb) == 0 for rb in req_by):
            results.append((len(out_adj[v]), len(S), len(T), len(S) + 100, a1, -999))
            continue
        # Exact minimum set cover
        best = [len(S)]
        cov = [False] * num_req
        used = [False] * len(S)
        forced = 0
        for r in range(num_req):
            if len(req_by[r]) == 1:
                i = req_by[r][0]
                if not used[i]:
                    used[i] = True
                    forced += 1
                    for rr in cover[i]:
                        cov[rr] = True
        def dfs(cur):
            if cur >= best[0]:
                return
            pick = -1
            md = 10**9
            for r in range(num_req):
                if not cov[r]:
                    d = len(req_by[r])
                    if d < md:
                        md = d
                        pick = r
            if pick == -1:
                best[0] = cur
                return
            for i in req_by[pick]:
                if used[i]:
                    continue
                used[i] = True
                newly = [rr for rr in cover[i] if not cov[rr]]
                for rr in newly:
                    cov[rr] = True
                dfs(cur + 1)
                for rr in newly:
                    cov[rr] = False
                used[i] = False
        dfs(forced)
        upp = 1 + len(out_adj[v]) + len(S) + len(T) - 2 * best[0]
        results.append((len(out_adj[v]), len(S), len(T), best[0], a1, upp))
    return results


def run_suite_3():
    print("\n=== Suite 3: Target 2 Sink-Free Delta^+(D) <= 6 Airtight Theorem U++ Witnesses ===")

    # 1. Cay(Z_12, {1,3,7}) + 3p(parity-2) (n=48, oriented SC sink-free, Delta^+=6)
    m, q = 12, 3
    n = m * (1 + q)
    out = [set() for _ in range(n)]
    for h in range(m):
        for g in (1, 3, 7):
            out[h].add((h + g) % m)
        for j in range(q):
            p = m + h * q + j
            out[h].add(p)
            if h % 2 == 0:
                out[p].update((1, 3))
            else:
                out[p].update((0, 2))
    out_l = [sorted(s) for s in out]
    res = eval_upp_exact(n, out_l)
    assert max(len(x) for x in out_l) == 6 and min(len(x) for x in out_l) >= 1
    mx = max(r[5] for r in res)
    nn = sum(1 for r in res if r[5] >= 0)
    assert mx == 0 and nn == 8
    assert all(res[h][5] == -1 for h in range(4))
    assert all(res[h][5] == 0 for h in range(4, 12))
    assert all(res[p][5] <= -1 for p in range(12, 48))
    print(f"  PASS Cay(Z_12,{{1,3,7}})+3p(parity-2) (n=48, ori SC sf, Delta^+=6): max_U++={mx}, nonneg={nn}/48")

    # 2. NEW TIGHTEST WITNESS: Bip3reg(side=4, digons) + 3p(parity-2) (n=32, SC sf, Delta^+=6)
    side = 4
    H = 2 * side
    n2 = H * 4
    out2 = [set() for _ in range(n2)]
    for a in range(side):
        for d in range(3):
            b = (a + d) % side
            out2[2 * a].add(2 * b + 1)
            out2[2 * b + 1].add(2 * a)
    for h in range(H):
        for j in range(3):
            p = H + h * 3 + j
            out2[h].add(p)
            if h % 2 == 0:
                out2[p].update((1, 3))
            else:
                out2[p].update((0, 2))
    out2_l = [sorted(s) for s in out2]
    res2 = eval_upp_exact(n2, out2_l)
    assert max(len(x) for x in out2_l) == 6 and min(len(x) for x in out2_l) >= 1
    mx2 = max(r[5] for r in res2)
    nn2 = sum(1 for r in res2 if r[5] >= 0)
    assert mx2 == 0 and nn2 == 4
    assert all(res2[h][5] == -1 for h in range(4))
    assert all(res2[h][5] == 0 for h in range(4, 8))
    assert all(res2[p][5] <= -1 for p in range(8, 32))
    print(f"  PASS Bip3reg(side=4,digons)+3p(parity-2) (n=32, SC sf, Delta^+=6): max_U++={mx2}, nonneg={nn2}/32 (NEW TIGHTEST)")

    # 3. C_3[I_2] + 4p(prev-all) (n=30, oriented SC sf, Delta^+=6)
    k, r, q3 = 3, 2, 4
    H3 = k * r
    n3 = H3 * (1 + q3)
    out3 = [set() for _ in range(n3)]
    for i in range(k):
        for a in range(r):
            h = i * r + a
            ni, pi = (i + 1) % k, (i + 2) % k
            for b in range(r):
                out3[h].add(ni * r + b)
            for j in range(q3):
                p = H3 + h * q3 + j
                out3[h].add(p)
                for b in range(r):
                    out3[p].add(pi * r + b)
    out3_l = [sorted(s) for s in out3]
    res3 = eval_upp_exact(n3, out3_l)
    mx3 = max(r[5] for r in res3)
    nn3 = sum(1 for r in res3 if r[5] >= 0)
    assert mx3 == 0 and nn3 == 6
    print(f"  PASS C_3[I_2]+4p(prev-all) (n=30, ori SC sf, Delta^+=6): max_U++={mx3}, nonneg={nn3}/30")

    # 4. Sharpness at Delta^+=7: C_3[I_3]+4p(prev-all) (n=45, ori SC sf, Delta^+=7) -> max_U++ = -2
    k4, r4, q4 = 3, 3, 4
    H4 = k4 * r4
    n4 = H4 * (1 + q4)
    out4 = [set() for _ in range(n4)]
    for i in range(k4):
        for a in range(r4):
            h = i * r4 + a
            ni, pi = (i + 1) % k4, (i + 2) % k4
            for b in range(r4):
                out4[h].add(ni * r4 + b)
            for j in range(q4):
                p = H4 + h * q4 + j
                out4[h].add(p)
                for b in range(r4):
                    out4[p].add(pi * r4 + b)
    out4_l = [sorted(s) for s in out4]
    res4 = eval_upp_exact(n4, out4_l)
    mx4 = max(r[5] for r in res4)
    assert mx4 == -2
    print(f"  PASS C_3[I_3]+4p(prev-all) (n=45, ori SC sf, Delta^+=7): max_U++={mx4} (sharp refutation)")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 EXACT INTEGER/FRACTION VERIFICATION SUITES PASSED (EXIT CODE 0).")
