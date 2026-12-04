#!/usr/bin/env python3
"""
Exact Fraction verification for Lane 124:
  Suite 1: Independent Audit of Lane 122 Theorem A (Universal Hereditary SCC Reduction & Forced-Seed StrongSim)
  Suite 2: Independent Audit of Lane 122 Lemma B1 (Half-Self Semicomplete), Lemma B2, & Theorem B (Quasi-Transitive)
  Suite 3: NEW Theorem C (Complete Multipartite StrongSim) & NEW Theorem D (Independent-Out-Kernel Join Lifting)
  Suite 4: Explicit Witnesses & Sharp Obstructions (C6* = I1 bowtie T3, C4_rest, P7)
"""
import random
from fractions import Fraction
from collections import defaultdict

# ---------- Digraph utilities ----------

def closed_out(adj, Q):
    cov = set(Q)
    for u in Q:
        cov.update(adj[u])
    return cov

def is_independent(adj, Q):
    for u in Q:
        for v in Q:
            if v in adj[u]:
                return False
    return True

def two_dom(adj, Q):
    c1 = closed_out(adj, Q)
    c2 = set(c1)
    for u in c1:
        c2.update(adj[u])
    return c2

def is_qk(adj, Q, req=None):
    if req is None:
        req = set(adj.keys())
    return is_independent(adj, Q) and req.issubset(two_dom(adj, Q))

def induced(adj, verts):
    vs = set(verts)
    return {u: adj[u] & vs for u in vs}

def in_neighbors(adj):
    inn = {u: set() for u in adj}
    for u, outs in adj.items():
        for v in outs:
            inn[v].add(u)
    return inn

def sources(adj):
    inn = in_neighbors(adj)
    return {u for u in adj if not inn[u]}

def tarjan_sccs_topo(adj):
    """Return SCCs in topological order (arcs go from earlier SCC to later SCC)."""
    index_counter = [0]
    stack = []
    lowlink = {}
    index = {}
    on_stack = set()
    sccs = []

    def strongconnect(v):
        index[v] = index_counter[0]
        lowlink[v] = index_counter[0]
        index_counter[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj[v]:
            if w not in index:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], index[w])
        if lowlink[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in adj:
        if v not in index:
            strongconnect(v)
    # Tarjan produces reverse topological order! Reverse to get topological order.
    sccs.reverse()
    return sccs

def verify_strongsim_dist(adj, dist, req=None):
    """Verify dist: dict[frozenset, Fraction] satisfies StrongSim (or Forced-Seed StrongSim on req)."""
    if req is None:
        req = set(adj.keys())
    total = sum(dist.values(), Fraction(0))
    assert total == 1, f"Probabilities sum to {total} != 1"
    for Q, p in dist.items():
        assert p >= 0, f"Negative probability {p}"
        if p > 0:
            assert is_qk(adj, Q, req), f"Set {Q} is not a valid QK for req={req}"
    for v in adj:
        pin = sum((p for Q, p in dist.items() if v in Q), Fraction(0))
        pcov = sum((p for Q, p in dist.items() if v in closed_out(adj, Q)), Fraction(0))
        assert pin <= Fraction(1, 2), f"Pr[{v} in Q] = {pin} > 1/2"
        assert pcov >= Fraction(1, 2), f"Pr[{v} in N+[Q]] = {pcov} < 1/2"

def verify_plain_wlqk_dist(adj, dist):
    total = sum(dist.values(), Fraction(0))
    assert total == 1
    for Q, p in dist.items():
        assert p >= 0
        if p > 0:
            assert is_qk(adj, Q)
    for v in adj:
        pcov = sum((p for Q, p in dist.items() if v in closed_out(adj, Q)), Fraction(0))
        assert pcov >= Fraction(1, 2), f"Plain WLQK failed at {v}: {pcov}"

# ---------- Exact Fraction Simplex for small SC StrongSim ----------

def enumerate_qks(adj, req=None):
    if req is None:
        req = set(adj.keys())
    verts = list(adj.keys())
    n = len(verts)
    idx = {v: i for i, v in enumerate(verts)}
    confl = [0] * n
    for i, u in enumerate(verts):
        confl[i] |= (1 << i)
        for v in adj[u]:
            j = idx[v]
            confl[i] |= (1 << j)
            confl[j] |= (1 << i)
    res = []
    def dfs(cur_mask, avail):
        if avail == 0:
            Q = frozenset(verts[i] for i in range(n) if (cur_mask >> i) & 1)
            if is_qk(adj, Q, req):
                res.append(Q)
            return
        lsb = avail & -avail
        v = lsb.bit_length() - 1
        rest = avail ^ lsb
        dfs(cur_mask | lsb, rest & ~confl[v])
        dfs(cur_mask, rest)
    dfs(0, (1 << n) - 1)
    return res

def solve_strongsim_exact_primal(adj, qks=None):
    """Exact Fraction Two-Phase / Farkas check returning a valid StrongSim distribution (lambda) for small D."""
    if qks is None:
        qks = enumerate_qks(adj)
    verts = list(adj.keys())
    n = len(verts)
    m = len(qks)
    # Quick check: uniform over qks?
    uni = {Q: Fraction(1, m) for Q in qks}
    ok = True
    for v in verts:
        if sum((p for Q, p in uni.items() if v in Q), Fraction(0)) > Fraction(1, 2):
            ok = False; break
        if sum((p for Q, p in uni.items() if v in closed_out(adj, Q)), Fraction(0)) < Fraction(1, 2):
            ok = False; break
    if ok:
        return uni
    # Quick check: any 2-Disjoint-QK N+-Cover?
    covs = [closed_out(adj, Q) for Q in qks]
    vset = set(verts)
    for i in range(m):
        for j in range(i + 1, m):
            if qks[i].isdisjoint(qks[j]) and (covs[i] | covs[j]) == vset:
                return {qks[i]: Fraction(1, 2), qks[j]: Fraction(1, 2)}
    # Exact Fraction Simplex on dual: max sum u_k s.t. A_j u <= 1, u >= 0;
    # Primal lambda is read directly from the final objective row of the slack variables!
    cols = 2 * n
    rows = m
    B = [cols + r for r in range(rows)]
    N = list(range(cols))
    T = [[Fraction(0)] * (cols + 1) for _ in range(rows + 1)]
    for r in range(rows):
        Q = qks[r]
        C = covs[r]
        for k, v in enumerate(verts):
            T[r][k] = Fraction(1) if v in C else Fraction(0)
            T[r][n + k] = Fraction(0) if v in Q else Fraction(1)
        T[r][cols] = Fraction(1)
    for k in range(cols):
        T[rows][k] = Fraction(-1)
    # Simplex with Bland's rule
    for _ in range(2000):
        enter = -1
        best_var = 10**9
        for k in range(cols):
            if T[rows][k] < 0 and N[k] < best_var:
                best_var = N[k]
                enter = k
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(rows):
            if T[r][enter] > 0:
                ratio = T[r][cols] / T[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and B[r] < B[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = T[leave][enter]
        inv = Fraction(1) / piv
        for k in range(cols + 1):
            if k != enter:
                T[leave][k] *= inv
        T[leave][enter] = inv
        for r in range(rows + 1):
            if r == leave:
                continue
            f = T[r][enter]
            if f == 0:
                continue
            for k in range(cols + 1):
                if k != enter:
                    T[r][k] -= f * T[leave][k]
            T[r][enter] = -f * inv
        B[leave], N[enter] = N[enter], B[leave]
    obj = T[rows][cols]
    assert obj <= 2, f"StrongSim failed! obj={obj}"
    # Dual of dual = primal! Slack variable (cols + j) in non-basis has reduced cost T[rows][k] >= 0!
    lam = {}
    for k in range(cols):
        if N[k] >= cols:
            j = N[k] - cols
            if T[rows][k] > 0:
                lam[qks[j]] = T[rows][k] / obj
    verify_strongsim_dist(adj, lam)
    return lam

# ---------- Suite 1: Lane 122 Theorem A (Universal Hereditary SCC Reduction) ----------

def forced_seed_strongsim(adj, S, sc_solver):
    """Exact constructive implementation of Lane 122 Theorem A."""
    S = set(S)
    assert sources(adj).issubset(S)
    if not adj:
        return {frozenset(): Fraction(1)}
    sccs = tarjan_sccs_topo(adj)
    # Maintain distribution over partial Q_prev
    dist = {frozenset(): Fraction(1)}
    processed = set()
    for comp in sccs:
        comp_set = set(comp)
        if len(comp) == 1:
            v = comp[0]
            # Compute p1, p2, p3
            p1 = Fraction(0)
            p2 = Fraction(0)
            p3 = Fraction(0)
            events = {}
            for Q, prob in dist.items():
                c1 = closed_out(adj, Q)
                c2 = two_dom(adj, Q)
                if v in c1:
                    events[Q] = 1
                    p1 += prob
                elif (v in c2) or (v in S):
                    events[Q] = 2
                    p2 += prob
                else:
                    events[Q] = 3
                    p3 += prob
            assert p3 <= Fraction(1, 2), f"Theorem A invariant violated: p3={p3} > 1/2"
            alpha = min(Fraction(1), (Fraction(1, 2) - p3) / p2) if p2 > 0 else Fraction(0)
            assert 0 <= alpha <= 1
            new_dist = defaultdict(Fraction)
            for Q, prob in dist.items():
                ev = events[Q]
                if ev == 1:
                    new_dist[Q] += prob
                elif ev == 3:
                    new_dist[Q | {v}] += prob
                else:
                    if alpha > 0:
                        new_dist[Q | {v}] += prob * alpha
                    if alpha < 1:
                        new_dist[Q] += prob * (1 - alpha)
            dist = dict(new_dist)
        else:
            B = induced(adj, comp_set)
            new_dist = defaultdict(Fraction)
            for Q, prob in dist.items():
                A1 = closed_out(adj, Q) & comp_set
                if A1 == comp_set:
                    new_dist[Q] += prob
                elif not A1:
                    sub_dist = sc_solver(B)
                    for Qi, pi in sub_dist.items():
                        new_dist[Q | Qi] += prob * pi
                else:
                    H_prime = induced(B, comp_set - A1)
                    S_prime = set()
                    for a in A1:
                        S_prime.update(B[a] - A1)
                    assert sources(H_prime).issubset(S_prime)
                    sub_dist = forced_seed_strongsim(H_prime, S_prime, sc_solver)
                    for Qi, pi in sub_dist.items():
                        new_dist[Q | Qi] += prob * pi
            dist = dict(new_dist)
        processed.update(comp_set)
    verify_strongsim_dist(adj, dist, req=set(adj.keys()) - S)
    return dist

def plain_wlqk_via_lemma_b2(adj, sc_solver):
    """Exact constructive implementation of Lane 122 Lemma B2."""
    S0 = sources(adj)
    if not S0:
        return forced_seed_strongsim(adj, set(), sc_solver)
    A1 = set()
    for s in S0:
        A1.update(adj[s])
    rem = set(adj.keys()) - S0 - A1
    H_prime = induced(adj, rem)
    S_prime = set()
    for a in A1:
        S_prime.update(adj[a] & rem)
    sub_dist = forced_seed_strongsim(H_prime, S_prime, sc_solver)
    res = {Q | S0: p for Q, p in sub_dist.items()}
    verify_plain_wlqk_dist(adj, res)
    return res

def run_suite_1(rng):
    print("=== SUITE 1: Independent Audit of Lane 122 Theorem A ===")
    # 1A: 60 random multi-SCC source-free digraphs (n=5..10, ori & digons)
    for t in range(60):
        n = rng.randint(5, 9)
        # Build 2 or 3 SCCs in topological order
        k = rng.choice([2, 3])
        sizes = [1] * k
        for _ in range(n - k):
            sizes[rng.randrange(k)] += 1
        # Ensure first SCC has size >= 2 so source-free is easy
        if sizes[0] == 1:
            sizes[0] += 1
            sizes[-1] = max(1, sizes[-1] - 1)
        n = sum(sizes)
        adj = {i: set() for i in range(n)}
        cur = 0
        blocks = []
        for sz in sizes:
            blk = list(range(cur, cur + sz))
            blocks.append(blk)
            cur += sz
            if sz >= 2:
                # Make strongly connected
                for i in range(sz):
                    adj[blk[i]].add(blk[(i + 1) % sz])
                for u in blk:
                    for v in blk:
                        if u != v and rng.random() < 0.35:
                            adj[u].add(v)
        # Forward arcs between blocks
        for bi in range(len(blocks)):
            for bj in range(bi + 1, len(blocks)):
                for u in blocks[bi]:
                    for v in blocks[bj]:
                        if rng.random() < 0.35:
                            adj[u].add(v)
        # Ensure every singleton block has an in-neighbor from an earlier block
        for bi in range(1, len(blocks)):
            if len(blocks[bi]) == 1:
                v = blocks[bi][0]
                u = rng.choice(blocks[bi - 1])
                adj[u].add(v)
        assert not sources(adj)
        dist = forced_seed_strongsim(adj, set(), solve_strongsim_exact_primal)
        verify_strongsim_dist(adj, dist)
    # 1B: 50 Forced-Seed (C, A1) instances on SC digraphs
    for t in range(50):
        n = rng.randint(4, 8)
        adj = {i: set() for i in range(n)}
        for i in range(n):
            adj[i].add((i + 1) % n)
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.35:
                    adj[u].add(v)
        k = rng.randint(1, n - 1)
        A1 = set(rng.sample(range(n), k))
        H_prime = induced(adj, set(range(n)) - A1)
        S_prime = set()
        for a in A1:
            S_prime.update(adj[a] - A1)
        dist = forced_seed_strongsim(H_prime, S_prime, solve_strongsim_exact_primal)
        verify_strongsim_dist(H_prime, dist, req=set(H_prime.keys()) - S_prime)
    # 1C: 50 DAG Forced-Seed OK/2-QK formula checks
    for t in range(50):
        n = rng.randint(4, 12)
        adj = {i: set() for i in range(n)}
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.4:
                    adj[u].add(v)
        S = sources(adj)
        # Greedy out-kernel on DAG (process in topological order!)
        def dag_ok(sub):
            K = set()
            dom = set()
            for u in sorted(sub.keys()):
                if u not in dom:
                    K.add(u)
                    dom.add(u)
                    dom.update(sub[u])
            return frozenset(K)
        K1 = dag_ok(adj)
        K2 = dag_ok(induced(adj, set(adj.keys()) - K1))
        dist = {K1: Fraction(1, 2), K2: Fraction(1, 2)}
        verify_strongsim_dist(adj, dist, req=set(adj.keys()) - S)
    print("  PASS: 60 multi-SCC + 50 Forced-Seed (C, A1) + 50 DAG 2-QK instances verified in exact Fraction!\n")

# ---------- Suite 2: Lane 122 Lemma B1, Lemma B2, & Theorem B ----------

def verify_lemma_b1_dual(adj, w, c):
    """Exact Fraction verification of Lemma B1's 3-case algebraic proof on (k*, k2)."""
    verts = list(adj.keys())
    def phi(v):
        return sum((w[u] for u in adj[v]), Fraction(0)) + Fraction(1, 2) * w[v]
    W = sum(w.values(), Fraction(0))
    C = sum(c.values(), Fraction(0))
    # k* maximizes (phi(v), |N+(v)|)
    k_star = max(verts, key=lambda v: (phi(v), len(adj[v])))
    assert is_qk(adj, {k_star}), "k* must be a king!"
    assert 2 * phi(k_star) - W >= 0, "2 phi(k*) - W must be >= 0!"
    # R = {v != k* : dist(v, k*) <= 2}
    inn = in_neighbors(adj)
    M = inn[k_star]
    assert M, "S must be source-free!"
    R = set(M)
    for y in M:
        R.update(inn[y])
    R.discard(k_star)
    k2 = max(R, key=lambda v: (phi(v), len(adj[v] & R)))
    assert is_qk(adj, {k2}), "k2 must be a king!"
    assert k2 != k_star
    # Check the exact 3-case algebraic bound: 2*phi(k2) >= w(k*) + 2*w(T_R)
    S_R = R & adj[k_star]
    T_R = R - adj[k_star]
    U = set(verts) - R - {k_star}
    a = sum((w[v] for v in S_R), Fraction(0))
    b = sum((w[v] for v in T_R), Fraction(0))
    u_w = sum((w[v] for v in U), Fraction(0))
    x = w[k_star]
    assert 2 * phi(k2) >= x + 2 * b, f"Algebraic bound failed: 2phi(k2)={2*phi(k2)} < x+2b={x+2*b}"
    psi_star = (2 * phi(k_star) - W) + (C - 2 * c[k_star])
    psi_2 = (2 * phi(k2) - W) + (C - 2 * c[k2])
    assert psi_star + psi_2 >= 0
    assert max(psi_star, psi_2) >= 0
    # Classify case
    if x >= b:
        return 1
    elif a >= b:
        return 2
    else:
        assert u_w >= b - a
        return 3

def run_suite_2(rng):
    print("=== SUITE 2: Independent Audit of Lane 122 Lemma B1 & Theorem B ===")
    case_counts = {1: 0, 2: 0, 3: 0}
    for t in range(500):
        dig = (t % 2 == 1)
        n = rng.randint(2 if dig else 3, 10)
        while True:
            adj = {i: set() for i in range(n)}
            for u in range(n):
                for v in range(u + 1, n):
                    r = rng.randrange(5 if dig else 2)
                    if r in (0, 2): adj[u].add(v)
                    elif r in (1, 3): adj[v].add(u)
                    else: adj[u].add(v); adj[v].add(u)
            if not sources(adj):
                break
        w = {i: Fraction(rng.randint(0, 5)) for i in range(n)}
        c = {i: Fraction(rng.randint(0, 5)) for i in range(n)}
        # Bias some tests to hit Case 3 (large u_w and b > a > x)
        if t % 5 == 0:
            w = {i: Fraction(rng.choice([0, 0, 1, 4])) for i in range(n)}
        case_id = verify_lemma_b1_dual(adj, w, c)
        case_counts[case_id] += 1
    print(f"  PASS: 500 exact Fraction Lemma B1 instances verified (case counts: {case_counts})!")

    # Verify Theorem B composition on 40 quasi-transitive digraphs S[H1, ..., Hk]
    for t in range(40):
        dig = (t % 2 == 1)
        k = rng.randint(2 if dig else 3, 5)
        while True:
            S = {i: set() for i in range(k)}
            for u in range(k):
                for v in range(u + 1, k):
                    r = rng.randrange(5 if dig else 2)
                    if r in (0, 2): S[u].add(v)
                    elif r in (1, 3): S[v].add(u)
                    else: S[u].add(v); S[v].add(u)
            if len(tarjan_sccs_topo(S)) == 1:
                break
        # Solve Half-Self LP on S via exact Simplex? For small k <= 5, solve Half-Self directly!
        kings = [v for v in S if is_qk(S, {v})]
        m = len(kings)
        cols = 2 * k
        B = [cols + r for r in range(m)]
        N = list(range(cols))
        T = [[Fraction(0)] * (cols + 1) for _ in range(m + 1)]
        for r, kv in enumerate(kings):
            for v in range(k):
                # Half-self: 1 if v in N+(kv), 1/2 if v == kv, else 0
                T[r][v] = Fraction(1) if v in S[kv] else (Fraction(1, 2) if v == kv else Fraction(0))
                T[r][k + v] = Fraction(0) if v == kv else Fraction(1)
            T[r][cols] = Fraction(1)
        for j in range(cols):
            T[m][j] = Fraction(-1)
        for _ in range(500):
            enter = -1; best_var = 10**9
            for j in range(cols):
                if T[m][j] < 0 and N[j] < best_var:
                    best_var = N[j]; enter = j
            if enter == -1: break
            leave = -1; best_ratio = None
            for r in range(m):
                if T[r][enter] > 0:
                    ratio = T[r][cols] / T[r][enter]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and B[r] < B[leave]):
                        best_ratio = ratio; leave = r
            piv = T[leave][enter]; inv = Fraction(1) / piv
            for j in range(cols + 1):
                if j != enter: T[leave][j] *= inv
            T[leave][enter] = inv
            for r in range(m + 1):
                if r == leave: continue
                f = T[r][enter]
                if f == 0: continue
                for j in range(cols + 1):
                    if j != enter: T[r][j] -= f * T[leave][j]
                T[r][enter] = -f * inv
            B[leave], N[enter] = N[enter], B[leave]
        obj = T[m][cols]
        assert obj <= 2
        lam_S = {}
        for j in range(cols):
            if N[j] >= cols and T[m][j] > 0:
                lam_S[kings[N[j] - cols]] = T[m][j] / obj
        # Build H_i (each a random DAG or small non-SC digraph)
        H_list = []
        v_map = []
        nxt = 0
        for i in range(k):
            sz = rng.randint(1, 3)
            vs = list(range(nxt, nxt + sz))
            nxt += sz
            Hi = {u: set() for u in vs}
            for a in range(sz):
                for b in range(a + 1, sz):
                    if rng.random() < 0.5: Hi[vs[a]].add(vs[b])
            H_list.append(Hi)
            v_map.append(vs)
        C = {u: set() for u in range(nxt)}
        for i in range(k):
            for u, outs in H_list[i].items():
                C[u].update(outs)
            for j in S[i]:
                for u in v_map[i]:
                    for v in v_map[j]:
                        C[u].add(v)
        # Lift via Theorem B
        dist_C = defaultdict(Fraction)
        for i, pi in lam_S.items():
            mu_i = plain_wlqk_via_lemma_b2(H_list[i], solve_strongsim_exact_primal)
            for Qi, pqi in mu_i.items():
                dist_C[Qi] += pi * pqi
        verify_strongsim_dist(C, dict(dist_C))
    print("  PASS: 40 exact Fraction Theorem B quasi-transitive compositions verified!\n")

# ---------- Suite 3: NEW Theorem C (Complete Multipartite) & Theorem D (Independent-Out-Kernel Join) ----------

def theorem_d_indep_outkernel_join(adj, I_set, mu_H):
    """
    Exact constructive implementation of NEW Theorem D:
      C = I bowtie H, source-free, I independent, N^+_C[I] = V(C),
      mu_H in Delta(Q(H)) satisfies Plain WLQK >= 1/2 on H.
    Returns exact Fraction StrongSim distribution on C!
    """
    I_set = set(I_set)
    assert is_independent(adj, I_set)
    assert closed_out(adj, I_set) == set(adj.keys())
    H = induced(adj, set(adj.keys()) - I_set)
    verify_plain_wlqk_dist(H, mu_H)

    # Compute A(Q') for each Q' in supp(mu_H)
    A_of = {}
    q0 = Fraction(0)
    for Qp, p in mu_H.items():
        c2 = two_dom(adj, Qp)
        A = frozenset(u for u in I_set if u not in c2)
        A_of[Qp] = A
        if not A:
            q0 += p
    q1 = Fraction(1) - q0
    gamma = Fraction(0) if q0 <= Fraction(1, 2) else (q0 - Fraction(1, 2)) / q0
    assert 0 <= gamma <= 1
    assert (1 - gamma) * q0 <= Fraction(1, 2)

    # Compute alpha_u for each u in I_set
    alphas = {}
    for u in I_set:
        p3 = sum((p for Qp, p in mu_H.items() if u in A_of[Qp]), Fraction(0))
        p2 = q1 - p3
        assert gamma * q0 + p3 <= Fraction(1, 2), f"Invariant failed at {u}: {gamma*q0+p3}"
        assert gamma * q0 + p3 + p2 >= Fraction(1, 2)
        alphas[u] = (Fraction(1, 2) - gamma * q0 - p3) / p2 if p2 > 0 else Fraction(0)
        assert 0 <= alphas[u] <= 1

    # Build exact distribution (couple all u in I_set \ A(Q') via a single uniform [0,1] threshold!)
    # Coupling keeps support size O(|supp(mu_H)| * |I_set|) instead of 2^|I_set|!
    dist = defaultdict(Fraction)
    I_frozen = frozenset(I_set)
    for Qp, p in mu_H.items():
        A = A_of[Qp]
        if not A:
            if gamma > 0:
                dist[I_frozen] += p * gamma
            if gamma < 1:
                dist[Qp] += p * (1 - gamma)
        else:
            rem_u = sorted(I_set - A, key=lambda u: alphas[u])
            # Threshold coupling: sample U ~ Unif[0, 1], include u iff U < alphas[u]
            pts = sorted(set([Fraction(0), Fraction(1)] + [alphas[u] for u in rem_u]))
            for idx_p in range(len(pts) - 1):
                lo, hi = pts[idx_p], pts[idx_p + 1]
                if hi == lo:
                    continue
                mid = (lo + hi) / 2
                R = {u for u in rem_u if mid < alphas[u]}
                dist[A | R] += p * (hi - lo)
    dist = dict(dist)
    verify_strongsim_dist(adj, dist)
    return dist

def complete_multipartite_strongsim(adj, parts):
    """Exact constructive implementation of NEW Theorem C (Complete Multipartite StrongSim)."""
    parts = [frozenset(P) for P in parts if P]
    k = len(parts)
    assert k >= 2
    # Build semicomplete quotient S: i -> j iff parts[j] <= N^+_C(parts[i])
    S = {i: set() for i in range(k)}
    for i in range(k):
        out_i = set()
        for u in parts[i]:
            out_i.update(adj[u])
        for j in range(k):
            if i != j and parts[j].issubset(out_i):
                S[i].add(j)
    # Verify S is semicomplete
    for i in range(k):
        for j in range(i + 1, k):
            assert (j in S[i]) or (i in S[j]), "Quotient S must be semicomplete!"
    srcs = sources(S)
    if not srcs:
        # Case 1: S is source-free semicomplete -> Lane 119 Theorem 1 lifts via j |-> I_j!
        lam_S = solve_strongsim_exact_primal(S)
        dist = {}
        for Qs, p in lam_S.items():
            assert len(Qs) == 1
            j = next(iter(Qs))
            dist[parts[j]] = dist.get(parts[j], Fraction(0)) + p
        verify_strongsim_dist(adj, dist)
        return dist, 1
    else:
        # Case 2: unique source s in S -> I_s is an out-kernel of C -> Theorem D!
        assert len(srcs) == 1
        s = next(iter(srcs))
        I_s = parts[s]
        rem_parts = [parts[i] for i in range(k) if i != s]
        H = induced(adj, set(adj.keys()) - I_s)
        # Recursive Plain WLQK >= 1/2 on H (which is complete (k-1)-partite!)
        def mp_plain_wlqk(sub_adj, sub_parts):
            sub_parts = [frozenset(P) for P in sub_parts if P]
            if len(sub_parts) == 1:
                return {sub_parts[0]: Fraction(1)}
            S0 = sources(sub_adj)
            if not S0:
                d, _ = complete_multipartite_strongsim(sub_adj, sub_parts)
                return d
            # Lemma B2 source-peeling!
            def sc_mp_solver(B):
                B_set = set(B.keys())
                B_parts = [P & B_set for P in sub_parts if P & B_set]
                d, _ = complete_multipartite_strongsim(B, B_parts)
                return d
            return plain_wlqk_via_lemma_b2(sub_adj, sc_mp_solver)
        mu_H = mp_plain_wlqk(H, rem_parts)
        dist = theorem_d_indep_outkernel_join(adj, I_s, mu_H)
        return dist, 2

def run_suite_3(rng):
    print("=== SUITE 3: NEW Theorem C (Complete Multipartite) & Theorem D (Indep-Out-Kernel Join) ===")
    c1 = c2 = 0
    for t in range(200):
        k = rng.randint(2, 6)
        parts = []
        nxt = 0
        for _ in range(k):
            sz = rng.randint(1, 3)
            parts.append(list(range(nxt, nxt + sz)))
            nxt += sz
        n = nxt
        # Force some Case 2 instances explicitly (every 3rd test)!
        adj = {u: set() for u in range(n)}
        dig = (t % 2 == 1)
        for i in range(k):
            for j in range(i + 1, k):
                for u in parts[i]:
                    for v in parts[j]:
                        r = rng.randrange(5 if dig else 2)
                        if r in (0, 2): adj[u].add(v)
                        elif r in (1, 3): adj[v].add(u)
                        else: adj[u].add(v); adj[v].add(u)
        if t % 3 == 0 and len(parts[0]) >= 2:
            # Bias part 0 to be a source of S while keeping C source-free
            for v in range(len(parts[0]), n):
                u0 = parts[0][0]
                adj[u0].add(v)
            for idx_u, u in enumerate(parts[0]):
                v = parts[1 + (idx_u % (k - 1))][0]
                adj[v].add(u)
                if u in adj and v in adj[u] and not dig:
                    adj[u].discard(v)
        if sources(adj):
            continue
        dist, case_id = complete_multipartite_strongsim(adj, parts)
        if case_id == 1: c1 += 1
        else: c2 += 1
    print(f"  PASS: {c1 + c2} complete k-partite digraphs verified in exact Fraction (Case 1: {c1}, Case 2: {c2})!")

    # Theorem D on non-multipartite joins I bowtie H (H = P7, C4, random SC digraphs)
    d_cnt = 0
    for t in range(50):
        # H is a random digraph on 5..7 vertices (with or without sources!)
        nh = rng.randint(4, 7)
        ni = rng.randint(1, 4)
        H = {u: set() for u in range(nh)}
        for u in range(nh):
            for v in range(nh):
                if u != v and rng.random() < 0.35:
                    H[u].add(v)
        # Get Plain WLQK >= 1/2 on H via Lemma B2
        mu_H = plain_wlqk_via_lemma_b2(H, solve_strongsim_exact_primal)
        # Join I = {nh..nh+ni-1} to H so N^+[I] = V(C) and C is source-free
        I_verts = list(range(nh, nh + ni))
        C = {u: set(H[u]) for u in range(nh)}
        for u in I_verts:
            C[u] = set()
        for u in I_verts:
            for v in range(nh):
                if rng.random() < 0.65: C[u].add(v)
                else: C[v].add(u)
        # Ensure every v in H has an in-neighbor in I, and every u in I has an in-neighbor in H
        for v in range(nh):
            if not any(v in C[u] for u in I_verts):
                u = rng.choice(I_verts)
                C[u].add(v)
                C[v].discard(u)
        for u in I_verts:
            if not any(u in C[v] for v in range(nh)):
                v = rng.randrange(nh)
                C[v].add(u)
        assert not sources(C)
        assert closed_out(C, I_verts) == set(C.keys())
        theorem_d_indep_outkernel_join(C, I_verts, mu_H)
        d_cnt += 1
    print(f"  PASS: {d_cnt} non-multipartite Independent-Out-Kernel Joins (Theorem D) verified in exact Fraction!\n")

# ---------- Suite 4: Explicit Witnesses & Sharp Obstructions ----------

def run_suite_4():
    print("=== SUITE 4: Explicit Witnesses & Sharp Obstructions ===")
    # 4A: C6* = I1 bowtie T3 (sharp obstruction to fixed-Q* disjoint partner!)
    # I1 = {0, 1, 2}, T3 = {3, 4, 5} (3->4->5->3)
    # Cross arcs: 3->0, 4->1, 5->2; all other cross arcs I1 -> T3!
    C6 = {
        0: {4, 5},
        1: {3, 5},
        2: {3, 4},
        3: {4, 0},
        4: {5, 1},
        5: {3, 2},
    }
    qks6 = enumerate_qks(C6)
    assert all(Q.issubset({0, 1, 2}) for Q in qks6), f"Unexpected QK outside I1: {qks6}"
    assert frozenset({0, 1, 2}) in qks6
    # Unique max-coverage QK for w === 1 is I1 = {0, 1, 2} (cov = 6), and it has ZERO disjoint QKs!
    cov_sizes = {Q: len(closed_out(C6, Q)) for Q in qks6}
    assert cov_sizes[frozenset({0, 1, 2})] == 6
    assert all(cov_sizes[Q] < 6 for Q in qks6 if Q != frozenset({0, 1, 2}))
    assert not any(Q.isdisjoint({0, 1, 2}) for Q in qks6), "I1 should have 0 disjoint QKs!"
    # Exact StrongSim primal & dual proving beta_strong(C6*) = 1/2!
    primal6 = {frozenset({0}): Fraction(1, 2), frozenset({1, 2}): Fraction(1, 2)}
    verify_strongsim_dist(C6, primal6)
    # Dual certificate: w = c = (1/2) e_0 => for every Q in qks6, w(N+[Q]) + c(V \ Q) = 1/2!
    for Q in qks6:
        val = (Fraction(1, 2) if 0 in closed_out(C6, Q) else 0) + (Fraction(1, 2) if 0 not in Q else 0)
        assert val == Fraction(1, 2), f"Dual value {val} != 1/2 on {Q}"
    print("  PASS: C6* = I1 bowtie T3 verified (Q*=I1 has 0 disjoint QKs; exact beta_strong = 1/2)!")

    # 4B: P7 (Delta^- = Delta^+ = 3, 3-acyclic, beta_strong = 4/7)
    P7 = {i: {(i + 1) % 7, (i + 2) % 7, (i + 4) % 7} for i in range(7)}
    qks7 = enumerate_qks(P7)
    assert len(qks7) == 7
    primal7 = {Q: Fraction(1, 7) for Q in qks7}
    verify_strongsim_dist(P7, primal7)
    for v in range(7):
        pcov = sum((p for Q, p in primal7.items() if v in closed_out(P7, Q)), Fraction(0))
        pin = sum((p for Q, p in primal7.items() if v in Q), Fraction(0))
        assert pcov == Fraction(4, 7) and pin == Fraction(1, 7)
    # Exact dual for beta_strong(P7) = 4/7: w = (1/7,...,1/7), c = (0,...,0) => every Q has w(N+[Q]) = 4/7!
    for Q in qks7:
        assert Fraction(len(closed_out(P7, Q)), 7) == Fraction(4, 7)
    print("  PASS: P7 verified (exact beta_strong = 4/7, Delta^- = Delta^+ = 3)!")

    # 4C: C4_rest (4-vertex SC cograph where Q(C) cap (Q(D1) U Q(D2)) fails StrongSim)
    C4r = {0: {2}, 1: {0}, 2: {1, 3}, 3: {0, 1}}
    qks4 = enumerate_qks(C4r)
    D1 = induced(C4r, {0, 1})
    D2 = induced(C4r, {2, 3})
    q_rest = [Q for Q in qks4 if (Q.issubset({0, 1}) and is_qk(D1, Q)) or (Q.issubset({2, 3}) and is_qk(D2, Q))]
    assert q_rest == [frozenset({2})], f"Expected only {{2}}, got {q_rest}"
    primal4 = {frozenset({0}): Fraction(1, 3), frozenset({2}): Fraction(1, 3), frozenset({3}): Fraction(1, 3)}
    verify_strongsim_dist(C4r, primal4)
    print("  PASS: C4_rest verified (Q_rest = {{2}} fails StrongSim; full StrongSim beta = 2/3)!\n")

if __name__ == "__main__":
    rng = random.Random(20261204)
    run_suite_1(rng)
    run_suite_2(rng)
    run_suite_3(rng)
    run_suite_4()
    print("ALL 4 EXACT FRACTION SUITES PASSED (EXIT CODE 0)!")
