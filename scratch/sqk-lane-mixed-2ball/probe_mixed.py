import random
import math

def make_regular_tournament(n, rng):
    """Regular (or near-regular) tournament on n vertices: out-deg floor((n-1)/2) or ceil."""
    out = [set() for _ in range(n)]
    for i in range(n):
        for k in range(1, n // 2 + 1):
            j = (i + k) % n
            if n % 2 == 0 and k == n // 2:
                if i < n // 2:
                    out[i].add(j)
            else:
                out[i].add(j)
    return out

def make_T3_tour(m, d, seed=42):
    """
    Lane 12's 3-layer d-regular family T_3^{tour}(m, d):
    n = 3*m*d vertices:
      Layer S: m blocks S_0..S_{m-1} of size d (tournaments, internal deg ~d/2)
      Layer Z: m blocks Z_0..Z_{m-1} of size d (tournaments, internal deg ~d/2)
      Layer Y: m blocks Y_0..Y_{m-1} of size d (tournaments, internal deg ~d/2)
    Inter-layer:
      S -> Z: random (d//2)-regular bipartite
      Z_b -> Y_b: block-local (d//2)-regular bipartite
      Y_b -> S_b: block-local (d//2)-regular bipartite
    """
    rng = random.Random(seed)
    n = 3 * m * d
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]

    def add_edge(u, v):
        if u != v and v not in adj[u]:
            adj[u].add(v)
            radj[v].add(u)

    def idx(layer, b, i):
        return layer * (m * d) + b * d + i

    t_adj = make_regular_tournament(d, rng)
    for layer in range(3):
        for b in range(m):
            for i in range(d):
                for j in t_adj[i]:
                    add_edge(idx(layer, b, i), idx(layer, b, j))

    k = d // 2
    S_nodes = [idx(0, b, i) for b in range(m) for i in range(d)]
    Z_nodes = [idx(1, b, i) for b in range(m) for i in range(d)]
    for _ in range(k):
        perm = Z_nodes[:]
        rng.shuffle(perm)
        for u, v in zip(S_nodes, perm):
            add_edge(u, v)

    for b in range(m):
        for i in range(d):
            for off in range(k):
                j = (i + off) % d
                add_edge(idx(1, b, i), idx(2, b, j))
                add_edge(idx(2, b, i), idx(0, b, j))

    return n, adj, radj

def two_step_in_sizes(n, radj, active=None):
    if active is None:
        active = set(range(n))
    sizes = {}
    for w in active:
        s = {w}
        in1 = radj[w] & active
        s |= in1
        for u in in1:
            s |= (radj[u] & active)
        sizes[w] = len(s)
    return sizes

def is_qk(n, adj, Q, active=None):
    if active is None:
        active = set(range(n))
    Q = set(Q)
    if not Q.issubset(active):
        return False
    for q in Q:
        if (adj[q] & Q):
            return False
    cov1 = set(Q)
    for q in Q:
        cov1 |= (adj[q] & active)
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= (adj[u] & active)
    return cov2 == active

def cov_size(adj, Q, active=None):
    s = set(Q)
    for q in Q:
        if active is None:
            s |= adj[q]
        else:
            s |= (adj[q] & active)
    return len(s)

def cl_qk(adj, active, order=None):
    rem = set(active)
    seq = []
    if order is None:
        order = list(active)
    for v in order:
        if v in rem:
            seq.append(v)
            rem.discard(v)
            rem -= adj[v]
    Q = set()
    for v in reversed(seq):
        if not any(v in adj[q] for q in Q):
            Q.add(v)
    return Q

def test_peeling_unstep(n, adj, radj, K):
    active = set(range(n))
    seq = []
    while active:
        sizes = two_step_in_sizes(n, radj, active)
        cand = [w for w, sz in sizes.items() if sz < K]
        if not cand:
            break
        w = min(cand, key=lambda x: sizes[x])
        seq.append(w)
        active.discard(w)
        active -= adj[w]
    Q = cl_qk(adj, active) if active else set()
    for w in reversed(seq):
        if not any(w in adj[q] for q in Q):
            Q.add(w)
    assert is_qk(n, adj, Q)
    return len(seq), len(active), len(Q), cov_size(adj, Q)

def test_qk_peeling(n, adj, radj, K):
    active = set(range(n))
    layers = []
    while active:
        sizes = two_step_in_sizes(n, radj, active)
        S_i = {w for w, sz in sizes.items() if sz < K}
        if not S_i:
            break
        Q_Si = cl_qk(adj, S_i)
        layers.append(Q_Si)
        del_set = set(Q_Si)
        for q in Q_Si:
            del_set |= (adj[q] & active)
        active -= del_set
    Q = cl_qk(adj, active) if active else set()
    for Q_Si in reversed(layers):
        for q in Q_Si:
            if not any(q in adj[x] for x in Q):
                Q.add(q)
    assert is_qk(n, adj, Q)
    return len(layers), len(active), len(Q), cov_size(adj, Q)

def main():
    for m, d in [(6, 12), (10, 20), (12, 24)]:
        n, adj, radj = make_T3_tour(m, d, seed=42)
        sizes = two_step_in_sizes(n, radj)
        s_max = max(sizes[i] for i in range(m * d))
        z_min = min(sizes[i] for i in range(m * d, 2 * m * d))
        y_min = min(sizes[i] for i in range(2 * m * d, 3 * m * d))
        K = (s_max + min(z_min, y_min)) // 2
        t, rem, qsz, csz = test_peeling_unstep(n, adj, radj, K)
        nl, rem2, qsz2, csz2 = test_qk_peeling(n, adj, radj, K)
        S = {w for w, sz in sizes.items() if sz < K}
        Q_S = cl_qk(adj, S)
        print(f"T3_tour(m={m}, d={d}, n={n}, n^(2/3)={n**(2/3):.1f}): "
              f"S_max={s_max}, Z_min={z_min}, Y_min={y_min}, K={K}")
        print(f"  Single-v peeling: t={t}, rem={rem}, |Q|={qsz}, |N^+[Q]|={csz} ({csz/n:.3f}n)")
        print(f"  QK peeling:       steps={nl}, rem={rem2}, |Q|={qsz2}, |N^+[Q]|={csz2} ({csz2/n:.3f}n)")
        print(f"  Q_S alone:        |Q_S|={len(Q_S)}, |N^+_D[Q_S]|={cov_size(adj, Q_S)}, is_QK(D)={is_qk(n, adj, Q_S)}")

if __name__ == "__main__":
    main()
