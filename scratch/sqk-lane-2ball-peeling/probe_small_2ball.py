import random
from collections import deque

def exact_rV(n, adj):
    """Find max |N^+[Q]| over all QKs Q of digraph (n, adj) via backtracking."""
    # adj[u] is bitmask of out-neighbors of u (no self-loop)
    n1 = [adj[u] | (1 << u) for u in range(n)]
    n2 = [0] * n
    for u in range(n):
        m = n1[u]
        x = adj[u]
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            m |= adj[v]
            x ^= lsb
        n2[u] = m
    in_adj = [0] * n
    for u in range(n):
        x = adj[u]
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            x ^= lsb
    undir = [adj[u] | in_adj[u] | (1 << u) for u in range(n)]
    full = (1 << n) - 1

    best_r = 0
    best_q = 0
    min_r = n + 1

    # Enumerate independent sets Q with N^{++}[Q] == full
    # Prune: if remaining candidates cannot cover uncovered vertices in 2 steps
    # Precompute for each vertex u, suffix union of n2
    def dfs(idx, q_mask, cov1, cov2, avail):
        nonlocal best_r, best_q, min_r
        if cov2 == full:
            c1 = cov1.bit_count()
            if c1 > best_r:
                best_r = c1
                best_q = q_mask
            if c1 < min_r:
                min_r = c1
            # Can we add more to q_mask? Only if available
        if idx == n or not avail:
            return
        # Find next available vertex >= idx
        rem = avail >> idx
        if not rem:
            return
        # Upper bound check: can avail even cover full \ cov2?
        uncov = full ^ cov2
        if uncov:
            can_cov = 0
            x = avail
            while x:
                lsb = x & -x
                v = lsb.bit_length() - 1
                can_cov |= n2[v]
                x ^= lsb
            if (can_cov & uncov) != uncov:
                return
        v = idx + (rem & -rem).bit_length() - 1
        # Branch 1: include v
        dfs(v + 1, q_mask | (1 << v), cov1 | n1[v], cov2 | n2[v], avail & ~undir[v])
        # Branch 2: exclude v
        dfs(v + 1, q_mask, cov1, cov2, avail & ~(1 << v))

    dfs(0, 0, 0, 0, full)
    return best_r, min_r, best_q

def stats(n, adj):
    in_deg = [0] * n
    out_deg = [adj[u].bit_count() for u in range(n)]
    in_adj = [0] * n
    for u in range(n):
        x = adj[u]
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            in_deg[v] += 1
            in_adj[v] |= (1 << u)
            x ^= lsb
    delta = max(in_deg[u] + out_deg[u] for u in range(n))
    dbar = sum(out_deg) / n
    max_nmm = 0
    max_npp = 0
    for u in range(n):
        m = in_adj[u] | (1 << u)
        x = in_adj[u]
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            m |= in_adj[v]
            x ^= lsb
        max_nmm = max(max_nmm, m.bit_count())

        m2 = adj[u] | (1 << u)
        x = adj[u]
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            m2 |= adj[v]
            x ^= lsb
        max_npp = max(max_npp, m2.bit_count())
    return delta, dbar, max_nmm, max_npp

# Test 1: Random digraphs and circulants of small n, looking for small rV/n with small max_nmm/delta
print("=== Circulant digraphs n=12..18 ===")
for n in [12, 15, 16, 18]:
    best = (1.0, None)
    for _ in range(200):
        k = random.randint(2, n // 2)
        S = random.sample(range(1, n), k)
        adj = [0] * n
        for u in range(n):
            for s in S:
                adj[u] |= (1 << ((u + s) % n))
        delta, dbar, max_nmm, max_npp = stats(n, adj)
        rV, min_r, _ = exact_rV(n, adj)
        ratio = rV / n
        if ratio < best[0]:
            best = (ratio, (S, rV, min_r, delta, dbar, max_nmm, max_npp))
    print(f"n={n}: min rV/n = {best[0]:.4f}, info={best[1]}")

# Test 2: Explicit core-plus-private-out-neighbor + blocks construction
print("\n=== Block + Hub/Core constructions ===")
def build_block_core(m, b_size):
    # m blocks of size b_size, plus m hubs x_i -> B_i, plus q_i -> core C + x_i
    # Try to see what rV is!
    # Blocks B_0..B_{m-1} (each a regular tournament of size b_size)
    # Plus core C of size b_size (regular tournament)
    # Plus Q of size m: q_i -> all of C and q_i -> x_i; x_i -> all of B_i
    # To make source-free and avoid trivial QKs: B_i -> q_i?
    n = m * b_size + b_size + 2 * m
    adj = [0] * n
    def B(i, j): return i * b_size + j
    def C(j): return m * b_size + j
    def Q(i): return m * b_size + b_size + i
    def X(i): return m * b_size + b_size + m + i
    # Tournaments inside B_i and C
    for i in range(m):
        for a in range(b_size):
            for b in range(1, b_size // 2 + 1):
                adj[B(i, a)] |= 1 << B(i, (a + b) % b_size)
    for a in range(b_size):
        for b in range(1, b_size // 2 + 1):
            adj[C(a)] |= 1 << C((a + b) % b_size)
    # q_i -> C and x_i
    for i in range(m):
        for a in range(b_size):
            adj[Q(i)] |= 1 << C(a)
        adj[Q(i)] |= 1 << X(i)
        for a in range(b_size):
            adj[X(i)] |= 1 << B(i, a)
            adj[B(i, a)] |= 1 << Q(i)
    return n, adj

for m, b_size in [(3, 3), (3, 5), (4, 3)]:
    n, adj = build_block_core(m, b_size)
    delta, dbar, max_nmm, max_npp = stats(n, adj)
    rV, min_r, _ = exact_rV(n, adj)
    print(f"block_core(m={m}, b={b_size}): n={n}, rV={rV} ({rV/n:.3f}), min_r={min_r}, delta={delta}, dbar={dbar:.2f}, max_nmm={max_nmm}, max_npp={max_npp}")
