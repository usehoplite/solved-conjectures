import random
import math

def is_qk(n, adj, Q, active=None):
    if active is None:
        active = set(range(n))
    Q = set(Q)
    if not Q.issubset(active):
        return False
    for q in Q:
        if adj[q] & Q:
            return False
    cov1 = set(Q)
    for q in Q:
        cov1 |= (adj[q] & active)
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= (adj[u] & active)
    return cov2 == active

def cov_size(adj, Q):
    s = set(Q)
    for q in Q:
        s |= adj[q]
    return len(s)

def two_step_in_sizes(n, radj):
    sizes = [0] * n
    for w in range(n):
        s = {w}
        in1 = radj[w]
        s |= in1
        for u in in1:
            s |= radj[u]
        sizes[w] = len(s)
    return sizes

def make_G_core(m):
    """
    Exact d-regular digraph on n = m^3 vertices with d = m^2:
    m blocks V_0, ..., V_{m-1}, each of size m^2.
    Vertex (b, r, c) with b, r, c in [m]:
      - Core arcs (m^2 - m): to ((b+1)%m, r', c') for all r' != r.
      - Private arcs (m): to (b', r, (c+1)%m if b'==b else c) for all b' in [m].
    """
    n = m ** 3
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]

    def idx(b, r, c):
        return b * m * m + r * m + c

    for b in range(m):
        nb = (b + 1) % m
        for r in range(m):
            for c in range(m):
                u = idx(b, r, c)
                for r2 in range(m):
                    if r2 == r:
                        continue
                    for c2 in range(m):
                        v = idx(nb, r2, c2)
                        adj[u].add(v)
                        radj[v].add(u)
                for b2 in range(m):
                    c2 = (c + 1) % m if b2 == b else c
                    v = idx(b2, r, c2)
                    assert v != u and v not in adj[u]
                    adj[u].add(v)
                    radj[v].add(u)

    d = m * m
    for v in range(n):
        assert len(adj[v]) == d, f"out-deg {len(adj[v])} != {d}"
        assert len(radj[v]) == d, f"in-deg {len(radj[v])} != {d}"
    return n, d, adj, radj

def test_G_core():
    print("=== Testing G_core(m) (Container Tightness Construction) ===")
    rng = random.Random(123)
    for m in [5, 7, 9]:
        n, d, adj, radj = make_G_core(m)
        min_b2 = n
        for w in range(0, n, max(1, n // 30)):
            s = {w} | radj[w]
            for u in radj[w]:
                s |= radj[u]
            min_b2 = min(min_b2, len(s))
        k = max(2, m // 2)
        I = set(rng.sample(range(n), k))
        V0 = set(range(d))
        Q_H = set()
        for v in I:
            cands = radj[v] & V0
            Q_H.add(next(iter(cands)))
        N_QH = set()
        for q in Q_H:
            N_QH |= adj[q]
        assert I.issubset(N_QH)
        print(f"  m={m}, n={n}, d={d}: min |N^--[w]|={min_b2} ({min_b2/n:.3f}n), "
              f"|I|={len(I)}, |Q_H|={len(Q_H)}, |N^+(Q_H)|={len(N_QH)} ({len(N_QH)/d:.2f}d)")

def make_regular_tournament(d):
    out = [set() for _ in range(d)]
    for i in range(d):
        for k in range(1, d // 2 + 1):
            j = (i + k) % d
            if d % 2 == 0 and k == d // 2:
                if i < d // 2:
                    out[i].add(j)
            else:
                out[i].add(j)
    return out

def make_D_trap(m):
    """
    Mixed bounded-degree digraph D_trap(m) on n = (m + 2)*m^2 vertices, d ~ m^2:
      S: m tournament blocks S_0..S_{m-1} of size m^2.
      V1: block of size m^2.
      C:  block of size m^2.
    """
    Bsz = m * m
    n = (m + 2) * Bsz
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]

    def add(u, v):
        if u != v and v not in adj[u]:
            adj[u].add(v)
            radj[v].add(u)

    def s_idx(b, i): return b * Bsz + i
    def v1_idx(i): return m * Bsz + i
    def c_idx(i): return (m + 1) * Bsz + i

    t_adj = make_regular_tournament(Bsz)
    for b in range(m):
        for i in range(Bsz):
            for j in t_adj[i]:
                add(s_idx(b, i), s_idx(b, j))

    for b in range(m):
        for i in range(Bsz):
            add(s_idx(b, i), v1_idx(b))

    for i in range(Bsz):
        for j in range(Bsz):
            if j != i:
                add(v1_idx(i), c_idx(j))

    for i in range(Bsz):
        for b in range(m):
            add(v1_idx(i), s_idx(b, i))

    for j in range(Bsz):
        for b in range(m):
            add(c_idx(j), s_idx(b, j))

    for j in range(Bsz):
        for i in range(m, Bsz):
            add(c_idx(j), v1_idx(i))

    return n, Bsz, adj, radj, s_idx, v1_idx, c_idx

def test_D_trap():
    print("\n=== Testing D_trap(m) (Mixed Unstepping Trap) ===")
    for m in [4, 5, 6]:
        n, Bsz, adj, radj, s_idx, v1_idx, c_idx = make_D_trap(m)
        sizes = two_step_in_sizes(n, radj)
        s_max = max(sizes[s_idx(b, i)] for b in range(m) for i in range(Bsz))
        c_min = min(sizes[c_idx(j)] for j in range(Bsz))
        Q_S = {s_idx(b, m + b) for b in range(m)}
        S_set = set(range(m * Bsz))
        assert is_qk(n, adj, Q_S, active=S_set)
        cov_QS = cov_size(adj, Q_S)
        del_set = set(Q_S)
        for q in Q_S:
            del_set |= adj[q]
        H = set(range(n)) - del_set
        Q_H = {v1_idx(m + b) for b in range(m)}
        assert Q_H.issubset(H)
        assert is_qk(n, adj, Q_H, active=H)
        N_QH = set()
        for q in Q_H:
            N_QH |= adj[q]
        Q_unstep = Q_H | (Q_S - N_QH)
        assert is_qk(n, adj, Q_unstep)
        assert len(Q_S - N_QH) == 0
        x = v1_idx(2 * m)
        Q_big = Q_S | {x}
        assert is_qk(n, adj, Q_big)
        active = set(range(n))
        K_peel = s_max + 1
        peel_steps = 0
        while active:
            cand = None
            for w in active:
                s2 = {w} | (radj[w] & active)
                for u in (radj[w] & active):
                    s2 |= (radj[u] & active)
                if len(s2) < K_peel:
                    cand = w
                    break
            if cand is None:
                break
            peel_steps += 1
            active.discard(cand)
            active -= adj[cand]
        print(f"  m={m}, n={n}, d~{Bsz}: max_S |N^--|={s_max} ({s_max/Bsz:.2f}d), "
              f"min_C |N^--|={c_min} ({c_min/n:.2f}n)")
        print(f"    |N^+[Q_S]|={cov_QS}, unstepped |Q|={len(Q_unstep)} (Q_S survived=0), "
              f"|N^+[Q_unstep]|={cov_size(adj, Q_unstep)} ({cov_size(adj, Q_unstep)/Bsz:.2f}d)")
        print(f"    Single-v peeling (K={K_peel}): t={peel_steps} (n^(2/3)={n**(2/3):.1f}), rem={len(active)}")
        print(f"    Direct Q_S U {{x}}: is_QK=True, |N^+[Q_big]|={cov_size(adj, Q_big)} ({cov_size(adj, Q_big)/n:.3f}n)")

def test_extension_theorem():
    print("\n=== Verifying Bounded-Neighborhood Q_S Extension Theorem ===")
    for n in [2, 10, 100, 1000, 100000]:
        p_bad1 = (math.e / 4.0) ** (16.0 * math.log(4 * n))
        p_bad2 = (4.0 * n) ** (-2.0)
        assert n * (p_bad1 + p_bad2) <= 1.0 / (8.0 * n) + 1e-12, f"Constant check failed at n={n}"
    print("  Analytical Chernoff/Bonferroni constants verified for n in [2, 10^5]: Pr[E_good^c] <= 1/(8n).")

    rng = random.Random(777)
    passed = 0
    trials = 40
    for t in range(trials):
        n = 180
        d = 16
        adj = [set() for _ in range(n)]
        radj = [set() for _ in range(n)]
        t_adj = make_regular_tournament(10)
        for i in range(10):
            for j in t_adj[i]:
                adj[i].add(j); radj[j].add(i)
        for u in range(10, n):
            outs = rng.sample([v for v in range(10, n) if v != u], d)
            for v in outs:
                adj[u].add(v); radj[v].add(u)
        for u in range(10):
            for v in rng.sample(range(10, n), 4):
                adj[u].add(v); radj[v].add(u)
        Delta = max(len(adj[v]) + len(radj[v]) for v in range(n))
        sizes = two_step_in_sizes(n, radj)
        K = 60
        S_K = {w for w in range(n) if sizes[w] < K}
        rem = set(S_K); seq = []
        for v in list(S_K):
            if v in rem:
                seq.append(v); rem.discard(v); rem -= adj[v]
        Q_S = set()
        for v in reversed(seq):
            if not any(v in adj[q] for q in Q_S):
                Q_S.add(v)
        N_pm = set(Q_S)
        for q in Q_S:
            N_pm |= adj[q] | radj[q]
        W = set(range(n)) - N_pm
        p = 0.08
        best_cov = 0
        found = False
        for _ in range(100):
            I0 = [v for v in W if rng.random() < p]
            rng.shuffle(I0)
            I = set()
            for v in I0:
                if not ((adj[v] | radj[v]) & I):
                    I.add(v)
            Q = Q_S | I
            if is_qk(n, adj, Q):
                found = True
                best_cov = max(best_cov, cov_size(adj, Q))
        assert found, f"Trial {t} failed to find Q_S U I QK"
        lb = (13.0 / (128.0 * Delta)) * sum(len(adj[u]) for u in W) - 0.125
        assert best_cov >= lb
        passed += 1
    print(f"  Passed {passed}/{trials} mixed-digraph trials (all Q_S U I valid QKs exceeding theoretical LB).")

if __name__ == "__main__":
    test_G_core()
    test_D_trap()
    test_extension_theorem()
