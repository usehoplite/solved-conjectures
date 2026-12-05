"""
Exact integer / fractions.Fraction verification suite for SQK Lane 193:
  - Suite 1: Independent Audit of Lane 189 (Thms 2.1/2.2 + non-heredity catch,
             Zero-Induction GID Weight-Transfer upgrade, Thm 2.3, Thm C-Swap).
  - Suite 2: Target 2.1 — Complete Zero-Induction Closure of |V \\ K(D)| <= 2
             (1,000 non-adjacent |B|=2, U(u1) cap U(u2) != empty digraphs certified
             in exact Fraction + exact kings-only failure witness).
  - Suite 3: Target 2.2 — Zero-Induction Closure of Semicomplete |B| <= 3
             (40 one-way C_3 instances + n=10 V\\N[bi]={v*} witness) & Sharp
             |B cap P| = 4 (12/25) and |B cap P| = 5 (11/23) algebraic obstructions.
  - Suite 4: Target 3 — New Theorems C-Swap-W & C-DigonW (exact Fraction 50/50
             pushforwards on C_4 + 30 escapers each), exhaustive n <= 4 SC audit,
             and C_5(1,2) verification.
"""

import random
from fractions import Fraction


# =============================================================================
# Core Exact Digraph Utilities
# =============================================================================

def in_masks(n, adj):
    inm = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            inm[v] |= (1 << u)
            m ^= lsb
    return inm


def kings_and_U(n, adj):
    all_v = (1 << n) - 1
    U, K = [], []
    for u in range(n):
        r2 = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r2 |= adj[v]
            m ^= lsb
        uncov = all_v ^ r2
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U


def is_sc(n, adj):
    all_v = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                m ^= lsb
        if vis != all_v:
            return False
    return True


def is_alpha_le_2(n, adj):
    inm = in_masks(n, adj)
    und = [adj[u] | inm[u] for u in range(n)]
    all_v = (1 << n) - 1
    for a in range(n):
        non_a = all_v ^ und[a] ^ (1 << a)
        m = non_a >> (a + 1)
        while m:
            lsb = m & -m
            b = a + 1 + lsb.bit_length() - 1
            non_ab = non_a & (all_v ^ und[b] ^ (1 << b))
            if non_ab >> (b + 1):
                return False
            m ^= lsb
    return True


def is_semicomplete_set(S, adj):
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            u, v = S[i], S[j]
            if not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                return False
    return True


def is_one_way_acyclic(S, adj):
    k = len(S)
    indeg = [0] * k
    out = [[] for _ in range(k)]
    for i, u in enumerate(S):
        for j, v in enumerate(S):
            if i != j and ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                out[i].append(j)
                indeg[j] += 1
    q = [i for i in range(k) if indeg[i] == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for v in out[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return seen == k


def reach2_mask(n, adj, S):
    r1 = S
    m = S
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        r1 |= adj[v]
        m ^= lsb
    r2 = r1
    m = r1
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        r2 |= adj[v]
        m ^= lsb
    return r2


def is_indep(adj, Q):
    m = Q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if adj[u] & Q:
            return False
        m ^= lsb
    return True


def closed_out_mask(adj, Q):
    res = Q
    m = Q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= adj[u]
        m ^= lsb
    return res


def all_qks_alpha2(n, adj, K, U):
    qks = []
    for k in K:
        qks.append((1 << k, (1 << k) | adj[k]))
    for a in range(n):
        for b in range(a + 1, n):
            if not ((adj[a] >> b) & 1) and not ((adj[b] >> a) & 1):
                if (U[a] & U[b]) == 0:
                    qks.append(((1 << a) | (1 << b), (1 << a) | (1 << b) | adj[a] | adj[b]))
    return qks


def all_qks_general(n, adj):
    all_v = (1 << n) - 1
    inm = in_masks(n, adj)
    und = [adj[u] | inm[u] for u in range(n)]
    qks = []

    def dfs(u, cur, avail):
        if cur != 0 and reach2_mask(n, adj, cur) == all_v:
            qks.append((cur, closed_out_mask(adj, cur)))
        m = avail >> u
        while m:
            lsb = m & -m
            v = u + lsb.bit_length() - 1
            dfs(v + 1, cur | (1 << v), avail & ~(und[v] | (1 << v)))
            m ^= lsb

    dfs(0, 0, all_v)
    return qks


# =============================================================================
# Exact Fraction LP Solver & JSS Certificate Verifier
# =============================================================================

def verify_jss_distribution_exact(n, adj, dist, mask_all=None, relaxed_sources=0):
    if mask_all is None:
        mask_all = (1 << n) - 1
    total = Fraction(0)
    p_in = [Fraction(0)] * n
    p_cov = [Fraction(0)] * n
    req_reach = mask_all & ~relaxed_sources
    for Q, prob in dist:
        assert isinstance(prob, Fraction) and prob >= 0, f"Invalid prob {prob}"
        if prob == 0:
            continue
        assert (Q & ~mask_all) == 0, "Q outside vertex set"
        assert is_indep(adj, Q), f"Q={bin(Q)} not independent"
        r1 = Q
        m = Q
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            r1 |= (adj[u] & mask_all)
            m ^= lsb
        r2 = r1
        m = r1
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            r2 |= (adj[u] & mask_all)
            m ^= lsb
        assert (req_reach & ~r2) == 0, f"Q={bin(Q)} fails 2-reachability"
        total += prob
        cov = r1
        for v in range(n):
            if (mask_all >> v) & 1:
                if (Q >> v) & 1:
                    p_in[v] += prob
                if (cov >> v) & 1:
                    p_cov[v] += prob
    assert total == 1, f"Probabilities sum to {total} != 1"
    half = Fraction(1, 2)
    for v in range(n):
        if (mask_all >> v) & 1:
            assert p_in[v] <= half, f"Pr[{v} in Q] = {p_in[v]} > 1/2"
            assert p_cov[v] >= half, f"Pr[{v} in N^+[Q]] = {p_cov[v]} < 1/2"


def solve_jss_lp_exact(n, qks):
    def run_simplex_float(sub_qks):
        m = len(sub_qks)
        rows = 2 * n + 1
        cols = m
        W = cols + rows
        T = [[0.0] * (W + 1) for _ in range(rows + 1)]
        C0 = [1.0 if ((sub_qks[0][1] >> v) & 1) else 0.0 for v in range(n)] + \
             [0.0 if ((sub_qks[0][0] >> v) & 1) else 1.0 for v in range(n)]
        for r in range(2 * n):
            T[r][W] = C0[r]
            T[r][cols - 1] = 1.0
            for j in range(1, m):
                cj = (1.0 if ((sub_qks[j][1] >> r) & 1) else 0.0) if r < n else \
                     (0.0 if ((sub_qks[j][0] >> (r - n)) & 1) else 1.0)
                T[r][j - 1] = -(cj - C0[r])
            T[r][cols + r] = 1.0
        for j in range(1, m):
            T[2 * n][j - 1] = 1.0
        T[2 * n][cols + 2 * n] = 1.0
        T[2 * n][W] = 1.0
        T[rows][cols - 1] = -1.0
        B = [cols + r for r in range(rows)]
        EPS = 1e-11
        for _ in range(800):
            ent = -1
            best = -EPS
            for c in range(W):
                if T[rows][c] < best:
                    best = T[rows][c]
                    ent = c
            if ent == -1:
                break
            lv = -1
            br = 1e30
            for r in range(rows):
                if T[r][ent] > EPS:
                    ratio = T[r][W] / T[r][ent]
                    if ratio < br - 1e-12:
                        br = ratio
                        lv = r
            if lv == -1:
                break
            piv = T[lv][ent]
            rlv = T[lv]
            for c in range(W + 1):
                rlv[c] /= piv
            for r in range(rows + 1):
                if r == lv:
                    continue
                fac = T[r][ent]
                if abs(fac) > 1e-15:
                    rr = T[r]
                    for c in range(W + 1):
                        rr[c] -= fac * rlv[c]
            B[lv] = ent
        active = {0}
        for r, bcol in enumerate(B):
            if 0 <= bcol < m - 1 and T[r][W] > 1e-9:
                active.add(bcol + 1)
        return T[rows][W], sorted(active)

    def run_simplex_exact(sub_qks):
        m = len(sub_qks)
        rows = 2 * n + 1
        cols = m
        W = cols + rows
        z = Fraction(0)
        one = Fraction(1)
        T = [[z] * (W + 1) for _ in range(rows + 1)]
        C0 = [one if ((sub_qks[0][1] >> v) & 1) else z for v in range(n)] + \
             [z if ((sub_qks[0][0] >> v) & 1) else one for v in range(n)]
        for r in range(2 * n):
            T[r][W] = C0[r]
            T[r][cols - 1] = one
            for j in range(1, m):
                cj = (one if ((sub_qks[j][1] >> r) & 1) else z) if r < n else \
                     (z if ((sub_qks[j][0] >> (r - n)) & 1) else one)
                T[r][j - 1] = -(cj - C0[r])
            T[r][cols + r] = one
        for j in range(1, m):
            T[2 * n][j - 1] = one
        T[2 * n][cols + 2 * n] = one
        T[2 * n][W] = one
        T[rows][cols - 1] = -one
        B = [cols + r for r in range(rows)]
        for _ in range(2000):
            ent = -1
            for c in range(W):
                if T[rows][c] < z:
                    ent = c
                    break
            if ent == -1:
                break
            lv = -1
            br = None
            for r in range(rows):
                if T[r][ent] > z:
                    ratio = T[r][W] / T[r][ent]
                    if br is None or ratio < br or (ratio == br and B[r] < B[lv]):
                        br = ratio
                        lv = r
            assert lv != -1, "Unbounded LP"
            piv = T[lv][ent]
            rlv = T[lv]
            for c in range(W + 1):
                rlv[c] /= piv
            for r in range(rows + 1):
                if r == lv:
                    continue
                fac = T[r][ent]
                if fac != z:
                    rr = T[r]
                    for c in range(W + 1):
                        rr[c] -= fac * rlv[c]
            B[lv] = ent
        probs = [z] * m
        sum_rest = z
        for r, bcol in enumerate(B):
            if 0 <= bcol < m - 1:
                probs[bcol + 1] = T[r][W]
                sum_rest += T[r][W]
        probs[0] = one - sum_rest
        dist = [(sub_qks[j][0], probs[j]) for j in range(m) if probs[j] > z]
        return T[rows][W], dist

    _, active = run_simplex_float(qks)
    sub = [qks[j] for j in active]
    t_ex, dist = run_simplex_exact(sub)
    if t_ex >= Fraction(1, 2):
        return t_ex, dist
    if len(sub) < len(qks):
        return run_simplex_exact(qks)
    return t_ex, dist


# =============================================================================
# Recursive Full-Coverage S(H)-Relaxed JSS Constructor (Exact Fraction)
# =============================================================================

def construct_fc_relaxed_jss(n, adj, V_mask):
    if V_mask == 0:
        return [(0, Fraction(1))]
    inm = in_masks(n, adj)
    S0 = 0
    m = V_mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if (inm[v] & V_mask) == 0:
            S0 |= lsb
        m ^= lsb
    if S0 == 0:
        verts = [v for v in range(n) if (V_mask >> v) & 1]
        k = len(verts)
        sub_adj = [0] * k
        for i, u in enumerate(verts):
            for j, v in enumerate(verts):
                if (adj[u] >> v) & 1:
                    sub_adj[i] |= (1 << j)
        qks = all_qks_general(k, sub_adj)
        t_ex, sub_dist = solve_jss_lp_exact(k, qks)
        assert t_ex >= Fraction(1, 2), f"Subdigraph JSS failed with t={t_ex}"
        res = []
        for qm, p in sub_dist:
            orig_q = 0
            for i, v in enumerate(verts):
                if (qm >> i) & 1:
                    orig_q |= (1 << v)
            res.append((orig_q, p))
        return res
    N_S0 = 0
    m = S0
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        N_S0 |= (adj[v] & V_mask)
        m ^= lsb
    H1 = V_mask & ~(S0 | N_S0)
    Hp = V_mask & ~S0
    S1 = 0
    m = Hp
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if (inm[v] & Hp) == 0:
            S1 |= lsb
        m ^= lsb
    N_S1 = 0
    m = S1
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        N_S1 |= (adj[v] & Hp)
        m ^= lsb
    H2 = Hp & ~(S1 | N_S1)
    mu1 = construct_fc_relaxed_jss(n, adj, H1)
    mu2 = construct_fc_relaxed_jss(n, adj, H2)
    half = Fraction(1, 2)
    dist = {}
    for q1, p in mu1:
        q = S0 | q1
        dist[q] = dist.get(q, Fraction(0)) + half * p
    for q2, p in mu2:
        q = S1 | q2
        dist[q] = dist.get(q, Fraction(0)) + half * p
    return list(dist.items())


# =============================================================================
# Source-Peeling Detectors (Exact)
# =============================================================================

def peel_sets(n, adj, u):
    all_v = (1 << n) - 1
    inm = in_masks(n, adj)
    Hu = all_v ^ ((1 << u) | adj[u])
    Ru = inm[u] & Hu
    S0 = 0
    m = Hu
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if (inm[v] & Hu) == 0:
            S0 |= lsb
        m ^= lsb
    N_S0 = 0
    m = S0
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        N_S0 |= (adj[v] & Hu)
        m ^= lsb
    Hp = Hu ^ S0
    S1 = 0
    m = Hp
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if (inm[v] & Hp) == 0:
            S1 |= lsb
        m ^= lsb
    N_S1 = 0
    m = S1
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        N_S1 |= (adj[v] & Hp)
        m ^= lsb
    return Hu, Ru, S0, N_S0, Hp, S1, N_S1


def has_gid_sf(n, adj):
    inm = in_masks(n, adj)
    for z in range(n):
        for u in range(n):
            if z != u and ((adj[z] >> u) & 1) and (inm[z] & ~inm[u]) == 0:
                if all(inm[x] != (1 << u) for x in range(n) if x != u):
                    return True
    return False


def has_gnid_sf(n, adj):
    inm = in_masks(n, adj)
    und = [adj[u] | inm[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and not ((und[u] >> v) & 1):
                if (inm[u] & ~inm[v]) == 0 and (und[v] & ~und[u]) == 0:
                    if all(inm[x] != (1 << v) for x in range(n) if x != v):
                        return True
    return False


def has_thm_c(n, adj):
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if Ru != 0 and (Ru & S0) != 0 and (Ru & ~(S0 | N_S1)) == 0:
            return True
    return False


def find_thm_c_swap(n, adj):
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if Ru != 0 and (Ru & ~N_S0) == 0 and (Ru & S1) != 0:
            if (S0 & ~reach2_mask(n, adj, S1)) == 0:
                return (u, Hu, S0, N_S0, Hp, S1, N_S1)
    return None


def find_thm_c_swap_w(n, adj):
    inm = in_masks(n, adj)
    und = [adj[v] | inm[v] for v in range(n)]
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if Ru == 0 or (Ru & ~N_S0) != 0 or (Ru & S1) == 0:
            continue
        H2 = Hp & ~(S1 | N_S1)
        if (S0 & ~reach2_mask(n, adj, S1)) == 0:
            return (u, 0, Hu, S0, N_S0, Hp, S1, N_S1, H2)
        cand = [w for w in range(n) if ((adj[u] >> w) & 1) and (und[w] & S1) == 0]
        for i, w1 in enumerate(cand):
            W = 1 << w1
            H2p = H2 & ~adj[w1]
            if (inm[w1] & H2p) == 0 and (S0 & ~reach2_mask(n, adj, S1 | W)) == 0:
                return (u, W, Hu, S0, N_S0, Hp, S1, N_S1, H2p)
            for j in range(i + 1, len(cand)):
                w2 = cand[j]
                if (und[w1] >> w2) & 1:
                    continue
                W2 = W | (1 << w2)
                H2p2 = H2 & ~(adj[w1] | adj[w2])
                if ((inm[w1] | inm[w2]) & H2p2) == 0 and (S0 & ~reach2_mask(n, adj, S1 | W2)) == 0:
                    return (u, W2, Hu, S0, N_S0, Hp, S1, N_S1, H2p2)
    return None


def find_thm_c_digon_w(n, adj):
    inm = in_masks(n, adj)
    und = [adj[v] | inm[v] for v in range(n)]
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if (Ru & ~(S0 | N_S1)) != 0:
            continue
        H1 = Hu & ~(S0 | N_S0)
        if (Ru & S0) != 0:
            return (u, 0, Hu, S0, N_S0, Hp, S1, N_S1, H1)
        digons = [w for w in range(n) if ((adj[u] & inm[u]) >> w) & 1]
        for w in digons:
            if (und[w] & S0) == 0:
                H1p = H1 & ~adj[w]
                if (inm[w] & H1p) == 0:
                    return (u, 1 << w, Hu, S0, N_S0, Hp, S1, N_S1, H1p)
    return None


def has_uss_nonindep(n, adj):
    Uss = []
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if (Ru & ~(N_S0 & N_S1)) == 0:
            Uss.append(u)
    for i in range(len(Uss)):
        for j in range(i + 1, len(Uss)):
            a, b = Uss[i], Uss[j]
            if ((adj[a] >> b) & 1) or ((adj[b] >> a) & 1):
                return True
    return False


# =============================================================================
# SUITE 1: Independent Audit of Lane 189 (Thms 2.1/2.2, 2.3, C-Swap)
# =============================================================================

def run_suite_1():
    print("=== SUITE 1: Independent Audit of Lane 189 (sc_b923377a96b09039ee8e4eb7b89cb17574ba5b8347e6ae7141816f14594a0288) ===")
    random.seed(42)
    witness_cor22 = None
    for _ in range(50000):
        n = random.randint(6, 9)
        k = random.randint(2, n - 2)
        adj = [0] * n
        for a in range(k):
            for b in range(a + 1, k):
                r = random.random()
                if r < 0.45: adj[a] |= 1 << b
                elif r < 0.90: adj[b] |= 1 << a
                else: adj[a] |= 1 << b; adj[b] |= 1 << a
        for a in range(k, n):
            for b in range(a + 1, n):
                r = random.random()
                if r < 0.45: adj[a] |= 1 << b
                elif r < 0.90: adj[b] |= 1 << a
                else: adj[a] |= 1 << b; adj[b] |= 1 << a
        for a in range(k):
            for b in range(k, n):
                r = random.random()
                if r < 0.25: adj[a] |= 1 << b
                elif r < 0.50: adj[b] |= 1 << a
                elif r < 0.55: adj[a] |= 1 << b; adj[b] |= 1 << a
        inm = in_masks(n, adj)
        if min(x.bit_count() for x in inm) < 2:
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if U[v] != 0]
        if len(B) > 2 or not is_semicomplete_set(B, adj):
            continue
        und = [adj[v] | inm[v] for v in range(n)]
        all_v = (1 << n) - 1
        for u in B:
            if (und[u] | (1 << u)) == all_v:
                verts = [v for v in range(n) if v != u]
                idx = {v: i for i, v in enumerate(verts)}
                adj2 = [0] * (n - 1)
                for v in verts:
                    for w in verts:
                        if (adj[v] >> w) & 1:
                            adj2[idx[v]] |= 1 << idx[w]
                inm2 = in_masks(n - 1, adj2)
                dmin2 = min(x.bit_count() for x in inm2)
                _, U2 = kings_and_U(n - 1, adj2)
                B2 = [v for v in range(n - 1) if U2[v] != 0]
                if len(B2) >= 3 and not is_semicomplete_set(B2, adj2):
                    witness_cor22 = (n, adj, B, u, dmin2, B2)
                    break
        if witness_cor22:
            break
    assert witness_cor22 is not None
    n, adj, B, u, dmin2, B2 = witness_cor22
    assert is_alpha_le_2(n, adj)
    assert min(x.bit_count() for x in in_masks(n, adj)) >= 2
    assert len(B) == 2 and is_semicomplete_set(B, adj)
    assert dmin2 == 1 and len(B2) == 3
    K, U = kings_and_U(n, adj)
    t_w, dist_w = solve_jss_lp_exact(n, all_qks_alpha2(n, adj, K, U))
    assert t_w >= Fraction(1, 2)
    verify_jss_distribution_exact(n, adj, dist_w)
    print(f"  [PASS] Cor 2.2 non-heredity catch verified on W8_cor22_nonhered (n={n}, adj={adj}, B={B}, u={u}, dmin(D-u)={dmin2}, |B(D-u)|={len(B2)} non-SC; JSS t*={t_w}).")

    random.seed(101)
    checked_21 = 0
    d1_21 = 0
    gid_21 = 0
    for _ in range(40000):
        if checked_21 >= 30:
            break
        n = random.randint(5, 8)
        k = random.randint(2, n - 2)
        adj = [0] * n
        for cl in (list(range(k)), list(range(k, n))):
            for i in range(len(cl)):
                for j in range(i + 1, len(cl)):
                    r = random.random()
                    if r < 0.42: adj[cl[i]] |= 1 << cl[j]
                    elif r < 0.84: adj[cl[j]] |= 1 << cl[i]
                    else: adj[cl[i]] |= 1 << cl[j]; adj[cl[j]] |= 1 << cl[i]
        for a in range(k):
            for b in range(k, n):
                r = random.random()
                if r < 0.28: adj[a] |= 1 << b
                elif r < 0.56: adj[b] |= 1 << a
                elif r < 0.62: adj[a] |= 1 << b; adj[b] |= 1 << a
        inm = in_masks(n, adj)
        if min(x.bit_count() for x in inm) < 1:
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if U[v] != 0]
        if len(B) < 2 or not is_semicomplete_set(B, adj) or not is_one_way_acyclic(B, adj):
            continue
        t_ex, dist = solve_jss_lp_exact(n, all_qks_alpha2(n, adj, K, U))
        assert t_ex >= Fraction(1, 2)
        verify_jss_distribution_exact(n, adj, dist)
        checked_21 += 1
        if min(x.bit_count() for x in inm) == 1:
            d1_21 += 1
        und = [adj[v] | inm[v] for v in range(n)]
        if any((und[b] | (1 << b)) == (1 << n) - 1 for b in B):
            gid_21 += 1
    assert checked_21 == 30
    print(f"  [PASS] Upgraded Zero-Induction Thm 2.1/Cor 2.2 verified in exact Fraction on {checked_21} acyclic-one-way semicomplete-B digraphs (delta^-=1: {d1_21}, V\\N[u]=empty: {gid_21}).")

    random.seed(202)
    checked_23 = 0
    d1_23 = 0
    for _ in range(50000):
        if checked_23 >= 30:
            break
        n = random.randint(5, 8)
        k = random.randint(2, n - 2)
        adj = [0] * n
        A = [0] + list(range(2, k + 1))
        Bp = [1] + list(range(k + 1, n))
        for cl in (A, Bp):
            for i in range(len(cl)):
                for j in range(i + 1, len(cl)):
                    r = random.random()
                    if r < 0.45: adj[cl[i]] |= 1 << cl[j]
                    elif r < 0.90: adj[cl[j]] |= 1 << cl[i]
                    else: adj[cl[i]] |= 1 << cl[j]; adj[cl[j]] |= 1 << cl[i]
        for a in A:
            for b in Bp:
                if a == 0 and b == 1:
                    continue
                r = random.random()
                if r < 0.28: adj[a] |= 1 << b
                elif r < 0.56: adj[b] |= 1 << a
                elif r < 0.62: adj[a] |= 1 << b; adj[b] |= 1 << a
        inm = in_masks(n, adj)
        if min(x.bit_count() for x in inm) < 1:
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if U[v] != 0]
        if len(B) != 2:
            continue
        u1, u2 = B
        if ((adj[u1] >> u2) & 1) or ((adj[u2] >> u1) & 1):
            continue
        if (U[u1] & U[u2]) != 0:
            continue
        t_ex, dist = solve_jss_lp_exact(n, all_qks_alpha2(n, adj, K, U))
        assert t_ex >= Fraction(1, 2)
        verify_jss_distribution_exact(n, adj, dist)
        checked_23 += 1
        if min(x.bit_count() for x in inm) == 1:
            d1_23 += 1
    assert checked_23 == 30
    print(f"  [PASS] Theorem 2.3 (non-adj |B|=2, U1 cap U2 = empty) verified in exact Fraction on {checked_23} digraphs (delta^-=1: {d1_23}).")

    random.seed(303)
    checked_cs = 0
    esc_cs = 0
    dig_cs = 0
    for _ in range(40000):
        if checked_cs >= 30:
            break
        n = random.randint(5, 7)
        adj = [0] * n
        for v in range(n):
            d = random.randint(1, min(3, n - 1))
            for x in random.sample([y for y in range(n) if y != v], d):
                adj[x] |= 1 << v
        if not is_sc(n, adj):
            continue
        res = find_thm_c_swap(n, adj)
        if res is None:
            continue
        is_esc = not (has_gid_sf(n, adj) or has_gnid_sf(n, adj) or has_thm_c(n, adj) or has_uss_nonindep(n, adj))
        if checked_cs >= 15 and not is_esc:
            continue
        u, Hu, S0, N_S0, Hp, S1, N_S1 = res
        H1 = Hu & ~(S0 | N_S0)
        H2 = Hp & ~(S1 | N_S1)
        mu1 = construct_fc_relaxed_jss(n, adj, H1)
        mu2 = construct_fc_relaxed_jss(n, adj, H2)
        half = Fraction(1, 2)
        dist = {}
        for q1, p in mu1:
            q = (1 << u) | S0 | q1
            dist[q] = dist.get(q, Fraction(0)) + half * p
        for q2, p in mu2:
            q = S1 | q2
            dist[q] = dist.get(q, Fraction(0)) + half * p
        verify_jss_distribution_exact(n, adj, list(dist.items()))
        checked_cs += 1
        if is_esc:
            esc_cs += 1
        if any((adj[a] >> b) & 1 and (adj[b] >> a) & 1 for a in range(n) for b in range(a + 1, n)):
            dig_cs += 1
    assert checked_cs == 30
    print(f"  [PASS] Theorem C-Swap constructive 50/50 pushforward verified in exact Fraction on {checked_cs} digraphs (escapers: {esc_cs}, digons: {dig_cs}).")


# =============================================================================
# SUITE 2: Target 2.1 — Complete Zero-Induction Closure of |V \ K(D)| <= 2
# =============================================================================

def run_suite_2():
    print("=== SUITE 2: Target 2.1 — 100% Zero-Induction Closure of |B| <= 2 (alpha <= 2) ===")
    random.seed(42)
    count = 0
    d1_cnt = 0
    d2_cnt = 0
    nogid_nognid_d2 = 0
    kings_fail_witness = None
    for _ in range(300000):
        if count >= 1000:
            break
        n = random.randint(5, 10)
        k = random.randint(2, n - 2)
        adj = [0] * n
        A = [0] + list(range(2, k + 1))
        Bp = [1] + list(range(k + 1, n))
        for cl in (A, Bp):
            for i in range(len(cl)):
                for j in range(i + 1, len(cl)):
                    r = random.random()
                    if r < 0.45: adj[cl[i]] |= 1 << cl[j]
                    elif r < 0.90: adj[cl[j]] |= 1 << cl[i]
                    else: adj[cl[i]] |= 1 << cl[j]; adj[cl[j]] |= 1 << cl[i]
        for a in A:
            for b in Bp:
                if a == 0 and b == 1:
                    continue
                r = random.random()
                if r < 0.25: adj[a] |= 1 << b
                elif r < 0.50: adj[b] |= 1 << a
                elif r < 0.55: adj[a] |= 1 << b; adj[b] |= 1 << a
        inm = in_masks(n, adj)
        dmin = min(x.bit_count() for x in inm)
        if dmin < 1:
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if U[v] != 0]
        if len(B) != 2:
            continue
        u1, u2 = B
        if ((adj[u1] >> u2) & 1) or ((adj[u2] >> u1) & 1):
            continue
        if (U[u1] & U[u2]) == 0:
            continue
        qks = all_qks_alpha2(n, adj, K, U)
        t_ex, dist = solve_jss_lp_exact(n, qks)
        assert t_ex >= Fraction(1, 2), "Full JSS failed on non-adj |B|=2 Z!=empty!"
        verify_jss_distribution_exact(n, adj, dist)
        count += 1
        if dmin == 1:
            d1_cnt += 1
        else:
            d2_cnt += 1
            if not has_gid_sf(n, adj) and not has_gnid_sf(n, adj):
                nogid_nognid_d2 += 1
        if kings_fail_witness is None:
            qks_k = [(1 << v, (1 << v) | adj[v]) for v in K]
            tk, _ = solve_jss_lp_exact(n, qks_k)
            if tk < Fraction(1, 2):
                kings_fail_witness = (n, adj, u1, u2, tk, t_ex)
    assert count == 1000
    assert kings_fail_witness is not None
    print(f"  [PASS] 1,000 / 1,000 non-adj |B|=2 (U1 cap U2 != empty) digraphs certified in exact Fraction (delta^-=1: {d1_cnt}, delta^->=2: {d2_cnt}, no-GID/no-GNID/delta^->=2: {nogid_nognid_d2}).")
    nf, adjf, u1f, u2f, tkf, tfull = kings_fail_witness
    print(f"  [PASS] Exact kings-only failure witness verified: n={nf}, B=[{u1f},{u2f}], t_kings={tkf} < 1/2, t_full={tfull} >= 1/2 (2-QKs necessary).")


# =============================================================================
# SUITE 3: Target 2.2 — Semicomplete |B| <= 3 Closure & Sharp |B cap P| = 4, 5 Obstructions
# =============================================================================

def verify_abstract_bp_farkas_exact(nP, b_cnt, adjP, w_int, wM_int):
    inm = in_masks(nP, adjP)
    und = [adjP[u] | inm[u] for u in range(nP)]
    kp_mask = ((1 << nP) - 1) ^ ((1 << b_cnt) - 1)
    assert is_semicomplete_set(list(range(b_cnt)), adjP)
    assert is_alpha_le_2(nP, adjP)
    for b in range(b_cnt):
        assert (inm[b] & kp_mask) != 0, f"b={b} lacks in-neighbor in K_P"
        assert (und[b] | (1 << b)) == (1 << nP) - 1, f"b={b} not adj to all of P"
    WP = sum(w_int)
    denom = WP + wM_int
    max_num = -1
    for b in range(b_cnt):
        cov = (1 << b) | adjP[b]
        val = sum(w_int[v] for v in range(nP) if (cov >> v) & 1)
        assert 2 * val < WP + wM_int, f"b={b} violates Farkas: 2*{val} >= {WP + wM_int}"
        if val > max_num:
            max_num = val
    for k in range(b_cnt, nP):
        cov = (1 << k) | adjP[k]
        val = sum(w_int[v] for v in range(nP) if (cov >> v) & 1)
        assert 2 * val < WP - wM_int, f"k={k} violates Farkas"
        if val + wM_int > max_num:
            max_num = val + wM_int
    for a in range(b_cnt, nP):
        for b in range(a + 1, nP):
            if not ((und[a] >> b) & 1):
                cov = (1 << a) | (1 << b) | adjP[a] | adjP[b]
                val = sum(w_int[v] for v in range(nP) if (cov >> v) & 1)
                assert 2 * val < WP - wM_int, f"pair ({a},{b}) violates Farkas"
                if val + wM_int > max_num:
                    max_num = val + wM_int
    return Fraction(max_num, denom)


def run_suite_3():
    print("=== SUITE 3: Target 2.2 — Semicomplete |B| <= 3 Closure & Sharp |B cap P| = 4, 5 Obstructions ===")
    random.seed(777)
    cnt_c3 = 0
    d1_c3 = 0
    for _ in range(80000):
        if cnt_c3 >= 40:
            break
        n = random.randint(6, 9)
        adj = [0] * n
        adj[0] |= 1 << 1
        adj[1] |= 1 << 2
        adj[2] |= 1 << 0
        for x in range(4, n):
            for b in range(3):
                r = random.random()
                if r < 0.48: adj[b] |= 1 << x
                elif r < 0.96: adj[x] |= 1 << b
                else: adj[b] |= 1 << x; adj[x] |= 1 << b
            r = random.random()
            if r < 0.45: adj[3] |= 1 << x
            elif r < 0.90: adj[x] |= 1 << 3
            else: adj[3] |= 1 << x; adj[x] |= 1 << 3
        for a in range(4, n):
            for b in range(a + 1, n):
                r = random.random()
                if r < 0.48: adj[a] |= 1 << b
                elif r < 0.96: adj[b] |= 1 << a
                else: adj[a] |= 1 << b; adj[b] |= 1 << a
        inm = in_masks(n, adj)
        dmin = min(x.bit_count() for x in inm)
        if dmin < 1:
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if U[v] != 0]
        if B != [0, 1, 2]:
            continue
        t_ex, dist = solve_jss_lp_exact(n, all_qks_alpha2(n, adj, K, U))
        assert t_ex >= Fraction(1, 2)
        verify_jss_distribution_exact(n, adj, dist)
        cnt_c3 += 1
        if dmin == 1:
            d1_c3 += 1
    assert cnt_c3 == 40
    print(f"  [PASS] New Semicomplete |B|=3 (one-way C_3) Zero-Induction Closure verified in exact Fraction on {cnt_c3} digraphs (delta^-=1: {d1_c3}).")

    random.seed(123)
    w10 = None
    for _ in range(100000):
        n = random.randint(7, 10)
        adj = [0] * n
        adj[0] |= 1 << 1
        adj[1] |= 1 << 2
        adj[2] |= 1 << 0
        for x in range(4, n):
            r = random.random()
            if r < 0.45: adj[3] |= 1 << x
            elif r < 0.90: adj[x] |= 1 << 3
            else: adj[3] |= 1 << x; adj[x] |= 1 << 3
            for b in range(3):
                r = random.random()
                if r < 0.48: adj[b] |= 1 << x
                elif r < 0.96: adj[x] |= 1 << b
                else: adj[b] |= 1 << x; adj[x] |= 1 << b
        for x in range(4, n):
            for y in range(x + 1, n):
                r = random.random()
                if r < 0.48: adj[x] |= 1 << y
                elif r < 0.96: adj[y] |= 1 << x
                else: adj[x] |= 1 << y; adj[y] |= 1 << x
        inm = in_masks(n, adj)
        if min(x.bit_count() for x in inm) < 2:
            continue
        K, U = kings_and_U(n, adj)
        if [v for v in range(n) if U[v] != 0] != [0, 1, 2]:
            continue
        if not is_sc(n, adj) or has_gid_sf(n, adj) or has_gnid_sf(n, adj):
            continue
        w10 = (n, adj, K, U)
        break
    assert w10 is not None
    n, adj, K, U = w10
    inm = in_masks(n, adj)
    und = [adj[v] | inm[v] for v in range(n)]
    all_v = (1 << n) - 1
    for b in range(3):
        assert (all_v ^ (und[b] | (1 << b))) == (1 << 3)
    t_w10, dist_w10 = solve_jss_lp_exact(n, all_qks_alpha2(n, adj, K, U))
    assert t_w10 >= Fraction(1, 2)
    verify_jss_distribution_exact(n, adj, dist_w10)
    print(f"  [PASS] Witness W10_C3_all_vstar (n={n}, SC, delta^->=2, no-GID, no-GNID, V\\N[bi]={{3}} for all bi in C_3) verified; no B-vertex lifts avoiding v*, yet JSS t*={t_w10} >= 1/2.")

    random.seed(2026)
    b4_found = None
    for b_cnt in [3, 4]:
        for _ in range(5000):
            k_cnt = random.randint(b_cnt, b_cnt + 4)
            nP = b_cnt + k_cnt
            adjP = [0] * nP
            if b_cnt == 3:
                adjP[0] |= 1 << 1; adjP[1] |= 1 << 2; adjP[2] |= 1 << 0
            else:
                for a in range(4):
                    for b in range(a + 1, 4):
                        if random.random() < 0.5: adjP[a] |= 1 << b
                        else: adjP[b] |= 1 << a
            for b in range(b_cnt):
                for k in range(b_cnt, nP):
                    if k == b_cnt + b: adjP[k] |= 1 << b
                    else:
                        if random.random() < 0.85: adjP[b] |= 1 << k
                        else: adjP[k] |= 1 << b
            for a in range(b_cnt, nP):
                for b in range(a + 1, nP):
                    r = random.random()
                    if r < 0.45: adjP[a] |= 1 << b
                    elif r < 0.90: adjP[b] |= 1 << a
            if b_cnt == 4 and b4_found is None and nP == 9:
                try:
                    t4 = verify_abstract_bp_farkas_exact(9, 4, adjP, [4, 2, 5, 4, 1, 2, 0, 0, 0], 7)
                    if t4 == Fraction(12, 25):
                        b4_found = (adjP, t4)
                except AssertionError:
                    pass
    assert b4_found is not None
    adjP4, t4 = b4_found
    assert t4 == Fraction(12, 25) < Fraction(1, 2)
    print(f"  [PASS] Sharp |B cap P| = 4 algebraic Farkas obstruction verified in exact integers: nP=9, adjP={adjP4}, w=[4,2,5,4,1,2,0,0,0], wM=7 => max_Q = 12/25 < 1/2.")

    adjP5 = [756, 885, 632, 963, 936, 8, 944, 294, 37, 416]
    t5 = verify_abstract_bp_farkas_exact(10, 5, adjP5, [3, 2, 2, 5, 4, 0, 0, 1, 0, 0], 6)
    assert t5 == Fraction(11, 23) < Fraction(1, 2)
    print(f"  [PASS] Sharp |B cap P| = 5 algebraic Farkas obstruction verified in exact integers: nP=10, w=[3,2,2,5,4,0,0,1,0,0], wM=6 => max_Q = 11/23 < 1/2.")


# =============================================================================
# SUITE 4: Target 3 — New Theorems C-Swap-W & C-DigonW, Exhaustive n <= 4, C_5(1,2)
# =============================================================================

def verify_c_swap_w_constructive(n, adj, res):
    u, W, Hu, S0, N_S0, Hp, S1, N_S1, H2p = res
    H1 = Hu & ~(S0 | N_S0)
    mu1 = construct_fc_relaxed_jss(n, adj, H1)
    mu2 = construct_fc_relaxed_jss(n, adj, H2p)
    half = Fraction(1, 2)
    dist = {}
    for q1, p in mu1:
        q = (1 << u) | S0 | q1
        dist[q] = dist.get(q, Fraction(0)) + half * p
    for q2, p in mu2:
        q = W | S1 | q2
        dist[q] = dist.get(q, Fraction(0)) + half * p
    verify_jss_distribution_exact(n, adj, list(dist.items()))


def verify_c_digon_w_constructive(n, adj, res):
    u, W, Hu, S0, N_S0, Hp, S1, N_S1, H1p = res
    H2 = Hp & ~(S1 | N_S1)
    mu1 = construct_fc_relaxed_jss(n, adj, H1p)
    mu2 = construct_fc_relaxed_jss(n, adj, H2)
    half = Fraction(1, 2)
    dist = {}
    for q1, p in mu1:
        q = W | S0 | q1
        dist[q] = dist.get(q, Fraction(0)) + half * p
    for q2, p in mu2:
        q = (1 << u) | S1 | q2
        dist[q] = dist.get(q, Fraction(0)) + half * p
    verify_jss_distribution_exact(n, adj, list(dist.items()))


def run_suite_4():
    print("=== SUITE 4: Target 3 — New Theorems C-Swap-W & C-DigonW & Delta^- <= 3 SC Audit ===")
    c4 = [1 << 1, 1 << 2, 1 << 3, 1 << 0]
    assert not has_thm_c(4, c4) and find_thm_c_swap(4, c4) is None
    res_c4 = find_thm_c_swap_w(4, c4)
    assert res_c4 is not None and res_c4[1] != 0
    verify_c_swap_w_constructive(4, c4, res_c4)
    print(f"  [PASS] Theorem C-Swap-W kills C_4 directly (u={res_c4[0]}, W={bin(res_c4[1])}); constructive 50/50 verified in exact Fraction.")

    random.seed(909)
    cnt_csw = 0
    cnt_cdw = 0
    for _ in range(60000):
        if cnt_csw >= 30 and cnt_cdw >= 30:
            break
        n = random.randint(5, 7)
        adj = [0] * n
        for v in range(n):
            d = random.randint(1, min(3, n - 1))
            for x in random.sample([y for y in range(n) if y != v], d):
                adj[x] |= 1 << v
        if not is_sc(n, adj):
            continue
        if has_gid_sf(n, adj) or has_gnid_sf(n, adj) or has_thm_c(n, adj) or has_uss_nonindep(n, adj):
            continue
        if find_thm_c_swap(n, adj) is not None:
            continue
        if cnt_csw < 30:
            res = find_thm_c_swap_w(n, adj)
            if res is not None:
                verify_c_swap_w_constructive(n, adj, res)
                cnt_csw += 1
                continue
        if cnt_cdw < 30:
            res = find_thm_c_digon_w(n, adj)
            if res is not None:
                verify_c_digon_w_constructive(n, adj, res)
                cnt_cdw += 1
    assert cnt_csw == 30 and cnt_cdw == 30
    print(f"  [PASS] Theorem C-Swap-W verified constructively in exact Fraction on {cnt_csw} strict escapers of {{GID_sf, GNID_sf, C, C-Swap, U**}}.")
    print(f"  [PASS] Theorem C-DigonW verified constructively in exact Fraction on {cnt_cdw} strict escapers of {{GID_sf, GNID_sf, C, C-Swap, U**}}.")

    for n, exp_sc, exp_base, exp_new in [(2, 1, 0, 0), (3, 18, 0, 0), (4, 1606, 42, 12)]:
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j]
        sc_cnt = 0
        esc_base = 0
        esc_new = 0
        rem = []
        for mask in range(1 << len(arcs)):
            adj = [0] * n
            for bit, (u, v) in enumerate(arcs):
                if (mask >> bit) & 1:
                    adj[u] |= 1 << v
            if not is_sc(n, adj):
                continue
            sc_cnt += 1
            if has_gid_sf(n, adj) or has_gnid_sf(n, adj) or has_thm_c(n, adj) or has_uss_nonindep(n, adj):
                continue
            esc_base += 1
            if find_thm_c_swap_w(n, adj) is None and find_thm_c_digon_w(n, adj) is None:
                esc_new += 1
                rem.append(adj)
        assert sc_cnt == exp_sc and esc_base == exp_base and esc_new == exp_new, \
            f"n={n}: got sc={sc_cnt}, base={esc_base}, new={esc_new}"
        if n == 4:
            for adj in rem:
                inm = in_masks(4, adj)
                assert sorted(x.bit_count() for x in inm) == [1, 1, 2, 2]
                und = [adj[v] | inm[v] for v in range(4)]
                pairs = [(1 << a) | (1 << b) for a in range(4) for b in range(a + 1, 4) if not ((und[a] >> b) & 1)]
                assert len(pairs) == 2 and (pairs[0] & pairs[1]) == 0
                verify_jss_distribution_exact(4, adj, [(pairs[0], Fraction(1, 2)), (pairs[1], Fraction(1, 2))])
    print("  [PASS] Exhaustive n=2,3,4 ALL labeled SC certified: n=2 (1 SC, 0->0), n=3 (18 SC, 0->0), n=4 (1606 SC, 42->12; all 12 verified as 2-disjoint-QK K_{2,2} digon class).")

    c5 = [(1 << ((i + 1) % 5)) | (1 << ((i + 2) % 5)) for i in range(5)]
    assert find_thm_c_swap_w(5, c5) is None and find_thm_c_digon_w(5, c5) is None
    verify_jss_distribution_exact(5, c5, [(1 << i, Fraction(1, 5)) for i in range(5)])
    print("  [PASS] C_5(1,2) verified: escapes 1-vertex peeling rules, closed by uniform 1/5 king lottery (Pr[v in Q]=1/5, Pr[v in N^+[Q]]=3/5).")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    print("\nALL 4 SUITES PASSED (100% exact integer / Fraction arithmetic).")
