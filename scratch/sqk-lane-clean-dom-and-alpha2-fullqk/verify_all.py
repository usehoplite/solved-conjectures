#!/usr/bin/env python3
"""Exact integer / fractions.Fraction verification suite for:
  - Target 1: Independent audit of Lane 149 (sc_4699f9b783b3dc528e2d145906a89269b1331f144ddb2d1cc46731d31bb5973b) New Thms 1-2 & Prop 3,
              plus G_guard_allH(3,3,4) & C5_2_hub_4leaves_prev certificates.
  - Target 2: Universal Normalized Non-Edge lambda*(w) Theorem for alpha(D*) <= 2
              (Plain WLQK >= 1/2 & Sim(D*)), plus exact D10 unnormalized-cone obstruction.
"""

from fractions import Fraction
import random


def find_small_qk_exact(n, adj, subset=None):
    """Find a quasi-kernel of induced subdigraph D[subset] of size <= floor(|subset|/2).
    Uses exact backtracking for small orders (n <= 18)."""
    if subset is None:
        nodes = list(range(n))
    else:
        nodes = sorted(subset)
    k = len(nodes)
    if k == 0:
        return set()
    idx = {v: i for i, v in enumerate(nodes)}
    out_m = [0] * k
    adj_undir = [0] * k
    for i, u in enumerate(nodes):
        for w in adj[u]:
            if w in idx:
                j = idx[w]
                out_m[i] |= (1 << j)
                adj_undir[i] |= (1 << j)
                adj_undir[j] |= (1 << i)
    r2 = [0] * k
    for i in range(k):
        m = (1 << i) | out_m[i]
        tmp = out_m[i]
        while tmp:
            lsb = tmp & -tmp
            j = lsb.bit_length() - 1
            m |= out_m[j]
            tmp ^= lsb
        r2[i] = m
    full = (1 << k) - 1
    cap = k // 2

    # Greedy Chvatal-Lovasz heuristic first, then exact DFS up to cap
    def dfs(start, chosen_mask, forbidden_mask, cov_mask, sz):
        if cov_mask == full:
            return chosen_mask
        if sz == cap:
            return None
        # Pick an uncovered vertex u to speed up branching
        uncov = full ^ cov_mask
        u = (uncov & -uncov).bit_length() - 1
        # Candidates that 2-reach u and are not forbidden
        cands = []
        for v in range(k):
            if not ((forbidden_mask >> v) & 1) and ((r2[v] >> u) & 1):
                cands.append(v)
        cands.sort(key=lambda v: -(r2[v] & uncov).bit_count())
        for v in cands:
            res = dfs(v + 1, chosen_mask | (1 << v),
                      forbidden_mask | (1 << v) | adj_undir[v],
                      cov_mask | r2[v], sz + 1)
            if res is not None:
                return res
        return None

    mask = dfs(0, 0, 0, 0, 0)
    assert mask is not None, f"No QK of size <= {cap} found on {k} vertices!"
    return {nodes[i] for i in range(k) if (mask >> i) & 1}


def verify_qk(n, adj, Q):
    for u in Q:
        for v in Q:
            assert v not in adj[u], f"Not independent: {u}->{v}"
    r2 = set(Q)
    for q in Q:
        r2 |= adj[q]
        for w in adj[q]:
            r2 |= adj[w]
    assert len(r2) == n, f"Not 2-reaching: reached {len(r2)}/{n}"


def greedy_peeling(n, adj, in_adj, v, rng=None):
    rem = set(range(n)) - (adj[v] | {v})
    Q0, R0 = set(), set()
    while True:
        non_iso = [x for x in rem if not (in_adj[x] & rem) and (adj[x] & rem)]
        if not non_iso:
            break
        q = min(non_iso) if rng is None else rng.choice(non_iso)
        Q0.add(q)
        out_q = adj[q] & rem
        R0 |= out_q
        rem -= ({q} | out_q)
    S_iso = {x for x in rem if not (in_adj[x] & rem)}
    H_prime = rem - S_iso
    return Q0, R0, S_iso, H_prime


def build_G(k, m, L):
    stride = m * (1 + L)
    n = k * stride
    adj = [set() for _ in range(n)]
    def hub(c, j): return (c % k) * stride + j
    def leaf(c, j, r): return (c % k) * stride + m + j * L + r
    for c in range(k):
        for j in range(m):
            h = hub(c, j)
            for j2 in range(m):
                adj[h].add(hub(c + 1, j2))
            for r in range(L):
                lf = leaf(c, j, r)
                adj[h].add(lf)
                for j2 in range(m):
                    if j2 != j:
                        adj[lf].add(hub(c, j2))
    return n, adj


def suite1_audit_clean_dom():
    print("=== Suite 1: Audit of Lane 149 New Thm 1 (Clean-Source Domination Exclusion) & Lemma 1.1 ===")
    rng = random.Random(14901)
    tested = 0
    case_counts = {"A": 0, "B": 0, "C": 0}
    attempts = 0
    while tested < 100:
        attempts += 1
        n = rng.choice([7, 8, 9, 10, 11, 12, 13, 14])
        adj = [set() for _ in range(n)]
        in_adj = [set() for _ in range(n)]
        # Create random source-free digraph with digons and sinks allowed
        n_sinks = rng.choice([0, 0, 1, 2])
        sinks = set(range(n - n_sinks, n))
        for u in range(n):
            if u in sinks:
                continue
            deg = rng.randint(1, min(4, n - 1))
            for w in rng.sample([x for x in range(n) if x != u], deg):
                adj[u].add(w)
                in_adj[w].add(u)
        # Ensure source-free
        for u in range(n):
            if not in_adj[u]:
                p = rng.choice([x for x in range(n) if x != u and x not in sinks])
                adj[p].add(u)
                in_adj[u].add(p)
        # Pick a non-sink v
        non_sinks = [u for u in range(n) if adj[u]]
        v = rng.choice(non_sinks)
        Q0, R0, S_iso, H_prime = greedy_peeling(n, adj, in_adj, v, rng)
        # Verify Lemma 1.1: S_clean(v) == S_iso(v) ALWAYS!
        for s in S_iso:
            assert not (adj[s] & Q0), "Lemma 1.1 failed: arc from S_iso to Q0!"
        cov = set().union(*(adj[s] for s in S_iso)) if S_iso else set()
        if not adj[v].issubset(cov):
            continue
        # Constructive 3-case lift!
        # Pick minimal A subseteq S_iso covering N^+(v)
        A = set()
        uncov = set(adj[v])
        for w in list(uncov):
            if w in uncov:
                s = next(x for x in S_iso if w in adj[x])
                A.add(s)
                uncov -= adj[s]
        assert len(A) <= len(adj[v]) and len(A) <= len(S_iso)
        # Check if v is 2-reached by A u Q0
        AQ = A | Q0
        r2_AQ = set(AQ)
        for q in AQ:
            r2_AQ |= adj[q]
            for w in adj[q]:
                r2_AQ |= adj[w]
        if v in r2_AQ:
            Q_prime = find_small_qk_exact(n, adj, H_prime)
            Q = A | Q0 | Q_prime
            case_counts["A"] += 1
        elif in_adj[v] & H_prime:
            H_dbl = H_prime | {v}
            Q_dbl = find_small_qk_exact(n, adj, H_dbl)
            Q = A | Q0 | Q_dbl
            case_counts["B"] += 1
        else:
            rem_in = in_adj[v] & (S_iso - A)
            assert rem_in, "v must have in-neighbor in S_iso \\ A in Case C!"
            u_in = min(rem_in)
            Q_prime = find_small_qk_exact(n, adj, H_prime)
            Q = A | {u_in} | Q0 | Q_prime
            case_counts["C"] += 1
        verify_qk(n, adj, Q)
        assert len(Q) <= n // 2, f"|Q|={len(Q)} > floor({n}/2)={n//2}"
        tested += 1

    print(f"  [PASS] 100/100 constructive Clean-Source Domination lifts (odd/even, digons/sinks) "
          f"verified with |Q|<=floor(n/2); S_clean=S_iso 100%; cases={case_counts}.")

    # Verify Clean-Dom kills G(k,m,L) at a single leaf
    for (k, m, L) in [(3, 3, 4), (3, 5, 2), (3, 4, 4), (3, 3, 6)]:
        n, adj = build_G(k, m, L)
        in_adj = [set() for _ in range(n)]
        for u in range(n):
            for w in adj[u]:
                in_adj[w].add(u)
        v = m  # first leaf
        Q0, R0, S_iso, H_prime = greedy_peeling(n, adj, in_adj, v)
        cov = set().union(*(adj[s] for s in S_iso))
        assert adj[v].issubset(cov), f"G({k},{m},{L}) leaf not dominated!"
    print("  [PASS] Clean-Source Domination Exclusion kills G(3,3,4), G(3,5,2), G(3,4,4), G(3,3,6) at a single leaf.")


def suite2_audit_thm2_and_prop3():
    print("=== Suite 2: Audit of Lane 149 New Thm 2 (Sink Bounds) & Prop 3 (Oriented Leaf-Budget) ===")
    rng = random.Random(14902)
    # 60 even-n sink lifts
    for _ in range(60):
        n = rng.choice([6, 8, 10, 12])
        adj = [set() for _ in range(n)]
        in_adj = [set() for _ in range(n)]
        z = n - 1  # sink
        for u in range(n - 1):
            deg = rng.randint(1, 3)
            for w in rng.sample([x for x in range(n) if x != u], deg):
                adj[u].add(w)
                in_adj[w].add(u)
        for u in range(n):
            if not in_adj[u]:
                p = rng.randrange(n - 1)
                while p == u:
                    p = rng.randrange(n - 1)
                adj[p].add(u)
                in_adj[u].add(p)
        Q_prime = find_small_qk_exact(n, adj, set(range(n - 1)))
        r2 = set(Q_prime)
        for q in Q_prime:
            r2 |= adj[q]
            for w in adj[q]:
                r2 |= adj[w]
        Q = Q_prime if z in r2 else (Q_prime | {z})
        verify_qk(n, adj, Q)
        assert len(Q) <= n // 2
    print("  [PASS] 60/60 constructive even-n Zero-Sink lifts verified (digons allowed).")

    # 60 odd-n multi-sink uncovered-count checks (both parities of r)
    for r in [1, 2, 3, 4]:
        for _ in range(15):
            n = rng.choice([7, 9, 11])
            if r >= n - 2:
                continue
            adj = [set() for _ in range(n)]
            in_adj = [set() for _ in range(n)]
            sinks = set(range(n - r, n))
            core = set(range(n - r))
            for u in core:
                deg = rng.randint(1, min(3, n - 1))
                for w in rng.sample([x for x in range(n) if x != u], deg):
                    adj[u].add(w)
                    in_adj[w].add(u)
            for u in range(n):
                if not in_adj[u]:
                    p = rng.choice([x for x in core if x != u])
                    adj[p].add(u)
                    in_adj[u].add(p)
            Q_prime = find_small_qk_exact(n, adj, core)
            r2 = set(Q_prime)
            for q in Q_prime:
                r2 |= adj[q]
                for w in adj[q]:
                    r2 |= adj[w]
            U = sinks - r2
            Q = Q_prime | U
            verify_qk(n, adj, Q)
            if len(U) <= r // 2:
                assert len(Q) <= n // 2
    print("  [PASS] 60/60 odd-n Multi-Sink uncovered-count lifts verified (r=1..4, both parities).")

    # 100 exact checks of Proposition 3 on random oriented source-free digraphs
    for _ in range(100):
        n = rng.randint(8, 22)
        adj = [set() for _ in range(n)]
        in_adj = [set() for _ in range(n)]
        for i in range(n):
            adj[i].add((i + 1) % n)
            in_adj[(i + 1) % n].add(i)
        for _ in range(rng.randint(n, 2 * n)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v and v not in adj[u] and u not in adj[v]:
                adj[u].add(v)
                in_adj[v].add(u)
        W1 = {x for x in range(n) if len(in_adj[x]) == 1}
        ell = [len(adj[w] & W1) for w in range(n)]
        for v in range(n):
            H0 = set(range(n)) - (adj[v] | {v})
            Sv = {x for x in H0 if not (in_adj[x] & H0)}
            assert len(Sv & W1) == sum(ell[w] for w in adj[v])
            assert Fraction(len(Sv)) <= sum(Fraction(len(adj[w]) + ell[w], 2) for w in adj[v])
    print("  [PASS] 100/100 random oriented SF digraphs match Proposition 3 exact leaf-budget identities.")


def suite3_target1_certificates():
    print("=== Suite 3: Target 1 Structural Certificates (G_guard_allH(3,3,4) & C5_2_hub_4leaves_prev) ===")
    # 1. G_guard_allH(3, 3, 4) (n = 81)
    k, m, L = 3, 3, 4
    stride = m * (1 + 2 * L)
    n = k * stride
    adj = [set() for _ in range(n)]
    def hub(c, j): return (c % k) * stride + j
    def pleaf(c, j, r): return (c % k) * stride + m + j * L + r
    def guard(c, j, r): return (c % k) * stride + m + m * L + j * L + r
    for c in range(k):
        for j in range(m):
            h = hub(c, j)
            for j2 in range(m):
                adj[h].add(hub(c + 1, j2))
            for r in range(L):
                p = pleaf(c, j, r)
                g = guard(c, j, r)
                adj[h].add(p)
                for j2 in range(m):
                    if j2 != j:
                        adj[p].add(hub(c, j2))
                adj[p].add(guard(c + 1, j, r))
                for j2 in range(m):
                    adj[g].add(hub(c, j2))
                adj[g].add(guard(c + 1, j, r))
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            assert u not in adj[w], "digon!"
            assert not (adj[u] & adj[w]), "transitive-out arc!"
            in_adj[w].add(u)
    e = 1 if n % 2 == 0 else 0
    min_thm21p = 10**9
    min_uplus = 10**9
    for v in range(n):
        H0 = set(range(n)) - (adj[v] | {v})
        Sv = {x for x in H0 if not (in_adj[x] & H0)}
        min_uplus = min(min_uplus, len(Sv) - len(adj[v]))
        Q0, R0, S_iso, H_prime = greedy_peeling(n, adj, in_adj, v)
        I_cov = {s for s in S_iso if (in_adj[s] & R0)}
        S_un = S_iso - I_cov
        margin = len(S_un) - (len(adj[v]) + 2 + e + (len(R0) - len(Q0)) + len(I_cov))
        min_thm21p = min(min_thm21p, margin)
        cov = set().union(*(adj[s] for s in S_iso)) if S_iso else set()
        assert not adj[v].issubset(cov), f"Clean-Dom failed at v={v}!"
    assert n == 81 and min_uplus == 5 and min_thm21p == -9
    print(f"  [PASS] G_guard_allH(3,3,4) (n={n}, D+={max(len(a) for a in adj)}, D-={max(len(a) for a in in_adj)}): "
          f"0 digons, 0 trans-out, 0 Clean-Dom fails, min(|S_v|-d^+)={min_uplus}, min_Thm21+={min_thm21p}.")

    # 2. C5_2_hub_4leaves_prev (n = 25 odd, Delta^- = Delta^+ = 6)
    n2 = 25
    adj2 = [set() for _ in range(n2)]
    for c in range(5):
        adj2[c].add((c + 1) % 5)
        adj2[c].add((c + 2) % 5)
        for r in range(4):
            lf = 5 + 4 * c + r
            adj2[c].add(lf)
            adj2[lf].add((c - 1) % 5)
    in2 = [set() for _ in range(n2)]
    for u in range(n2):
        for w in adj2[u]:
            assert u not in adj2[w]
            in2[w].add(u)
    assert max(len(a) for a in adj2) == 6 and max(len(a) for a in in2) == 6
    # Verify exact 0 on V0/V1 relaxation AND Clean-Dom failure at every leaf!
    leaf_dom_fails = 0
    for v in range(n2):
        H0 = set(range(n2)) - (adj2[v] | {v})
        Sv = {x for x in H0 if not (in2[x] & H0)}
        Q0, R0, S_iso, H_prime = greedy_peeling(n2, adj2, in2, v)
        is_v1 = 1 if Q0 else 0
        assert len(Sv) == len(adj2[v]) + 2 + is_v1
        cov = set().union(*(adj2[s] for s in S_iso)) if S_iso else set()
        if v >= 5:
            assert adj2[v].issubset(cov)
            leaf_dom_fails += 1
    assert leaf_dom_fails == 20
    print(f"  [PASS] C5_2_hub_4leaves_prev (n=25 odd, D-=D+=6): exact 0 on V0/V1 relaxation, "
          f"killed at all 20/20 leaves by Clean-Source Sibling-Leaf Lemma.")


def verify_lambda_star(n, adj, non_adj, w):
    W = sum(w)
    assert W > 0
    # Verify alpha <= 2
    for x in range(n):
        for y in non_adj[x]:
            assert not (non_adj[x] & non_adj[y]), "alpha > 2!"
    B = []
    for u in range(n):
        r = {u} | adj[u]
        for x in adj[u]:
            r |= adj[x]
        B.append(set(range(n)) - r)
    T = [u for u in range(n) if B[u]]
    M_QK = {u: [m for m in non_adj[u] if not (B[u] & B[m])] for u in T}
    for x in range(n):
        for y in non_adj[x]:
            if y > x:
                assert not (B[x] & B[y]), "H1 failed"
    for u in T:
        assert len(M_QK[u]) > 0, "H2 failed"

    lam = {}
    for v in range(n):
        if w[v] == 0:
            continue
        Mv = sum(w[u] for u in non_adj[v])
        if Mv == 0:
            Q = frozenset([v]) if not B[v] else frozenset([v, M_QK[v][0]])
            lam[Q] = lam.get(Q, Fraction(0)) + w[v]
        else:
            for u in non_adj[v]:
                if w[u] > 0:
                    Q = frozenset([v, u])
                    lam[Q] = lam.get(Q, Fraction(0)) + (w[v] * w[u]) / Mv
    assert sum(lam.values()) == W
    exp_cov = Fraction(0)
    for Q, wt in lam.items():
        verify_qk(n, adj, Q)
        cov_set = set(Q)
        for q in Q:
            cov_set |= adj[q]
        exp_cov += wt * sum(w[v] for v in cov_set)
    exp_ratio = exp_cov / (W * W)
    lb = Fraction(1, 2) + sum(x * x for x in w) / (2 * W * W)
    assert exp_ratio >= lb
    return exp_ratio, lb


def suite4_target2_lambda_star():
    print("=== Suite 4: Target 2 — Theorem 2.1 Universal Normalized lambda*(w) Verification ===")
    rng = random.Random(20261204)
    tested = 0
    tested_d3 = 0
    tested_unb = 0
    for _ in range(600):
        n = rng.choice([6, 8, 10, 14, 18])
        max_deg = rng.choice([3, 0])
        non_adj = [set() for _ in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if (max_deg == 0 or (len(non_adj[u]) < max_deg and len(non_adj[v]) < max_deg)) and not (non_adj[u] & non_adj[v]):
                if rng.random() < 0.7:
                    non_adj[u].add(v)
                    non_adj[v].add(u)
        adj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if j in non_adj[i]:
                    continue
                r = rng.randrange(10)
                if r < 4:
                    adj[i].add(j)
                elif r < 8:
                    adj[j].add(i)
                else:
                    adj[i].add(j)
                    adj[j].add(i)
        B = []
        for u in range(n):
            r = {u} | adj[u]
            for x in adj[u]:
                r |= adj[x]
            B.append(set(range(n)) - r)
        if any((B[x] & B[y]) for x in range(n) for y in non_adj[x] if y > x):
            continue
        if any(B[u] and not any(not (B[u] & B[m]) for m in non_adj[u]) for u in range(n)):
            continue
        w = [Fraction(rng.choice([0, 0, 1, 2, 5, 13])) for _ in range(n)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        verify_lambda_star(n, adj, non_adj, w)
        tested += 1
        if max_deg == 3:
            tested_d3 += 1
        else:
            tested_unb += 1
    assert tested >= 200
    print(f"  [PASS] {tested}/{tested} exact Fraction alpha<=2 instances ({tested_d3} Delta<=3, {tested_unb} unbounded, "
          f"with digons & zero weights) satisfy E[w(N^+[Q])] >= W/2 + sum(w_v^2)/(2W).")


def suite5_target2_D12_obstruction():
    print("=== Suite 5: Target 2 — Theorem 2.3 Exact Sharpness Obstruction D12 ===")
    # D12: X={0,1,2} (3-cycle), Y={3,4,5} (3-cycle), non-edges X x Y (K_{3,3}),
    #      Z={6,7,8} (3-cycle) beating all of X u Y,
    #      aux {9, 10, 11} (3-cycle 9->10->11->9) with zero weight:
    #        X -> 9 -> Y u Z,  Y -> 10 -> X u Z,  X u Y -> 11 -> Z.
    #      Strictly oriented (0 digons), Delta(D_bar)=3, alpha=2, and S_ok = V (T = empty)!
    n = 12
    adj = [set() for _ in range(n)]
    non_adj = [set() for _ in range(n)]
    for x in [0, 1, 2]:
        for y in [3, 4, 5]:
            non_adj[x].add(y)
            non_adj[y].add(x)
    for (u, v) in [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
                   (6, 7), (7, 8), (8, 6), (9, 10), (10, 11), (11, 9)]:
        adj[u].add(v)
    for z in [6, 7, 8]:
        for v in range(6):
            adj[z].add(v)
    for x in [0, 1, 2]:
        adj[x].add(9); adj[x].add(11); adj[10].add(x)
    for y in [3, 4, 5]:
        adj[9].add(y); adj[y].add(10); adj[y].add(11)
    for z in [6, 7, 8]:
        adj[9].add(z); adj[10].add(z); adj[11].add(z)
    # Verify strictly oriented, Delta(D_bar)=3, alpha=2, S_ok = V
    for u in range(n):
        assert len(non_adj[u]) <= 3
        for v in adj[u]:
            assert u not in adj[v]
        for v in range(n):
            if v != u and v not in non_adj[u]:
                assert (v in adj[u]) ^ (u in adj[v])
        r2 = {u} | adj[u]
        for x in adj[u]:
            r2 |= adj[x]
        assert len(r2) == n, f"Vertex {u} not in S_ok!"

    w = [Fraction(1)] * 9 + [Fraction(0)] * 3
    W = sum(w)
    # Unnormalized lambda_1 = sum w_x * 1_{x}
    cov1 = sum(w[x] * sum(w[v] for v in ({x} | adj[x])) for x in range(n)) / (W * W)
    # Unnormalized lambda_2 = sum_{{x,y} in E} w_x w_y * 1_{{x,y}}
    edges = [(x, y) for x in range(n) for y in non_adj[x] if y > x]
    e_tot = sum(w[x] * w[y] for x, y in edges)
    cov2 = sum(w[x] * w[y] * sum(w[v] for v in ({x, y} | adj[x] | adj[y])) for x, y in edges) / (W * e_tot)
    # Normalized lambda*(w)
    cov_star, lb_star = verify_lambda_star(n, adj, non_adj, w)
    assert cov1 == Fraction(4, 9) and cov2 == Fraction(4, 9)
    assert cov_star == Fraction(16, 27) and lb_star == Fraction(5, 9)
    print(f"  [PASS] D12 (n=12, oriented, Delta<=3, alpha=2, S_ok=V) at w=(1^9, 0^3):")
    print(f"         Unnormalized lambda_1 cov = {cov1} < 1/2, lambda_2 cov = {cov2} < 1/2 (refutes {{a*lam1+b*lam2}} cone!).")
    print(f"         Normalized   lambda*  cov = {cov_star} > lb = {lb_star} > 1/2!")


if __name__ == "__main__":
    suite1_audit_clean_dom()
    suite2_audit_thm2_and_prop3()
    suite3_target1_certificates()
    suite4_target2_lambda_star()
    suite5_target2_D12_obstruction()
    print("\nALL 5 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
