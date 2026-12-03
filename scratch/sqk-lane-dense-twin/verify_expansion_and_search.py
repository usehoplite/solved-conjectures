import random
import math

def closed_out(mask, adj):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= adj[u]
        m ^= lsb
    return res

def closed_in(mask, in_adj):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= in_adj[u]
        m ^= lsb
    return res

def is_qk(mask, n, adj):
    full = (1 << n) - 1
    n1 = closed_out(mask, adj)
    if n1 == full:
        return True, n1
    n2 = closed_out(n1, adj)
    return (n2 == full), n1

def sample_mis_of_I0(n, adj, in_adj, p, rng):
    """Sample I0 with prob p, then take a greedy MIS of D[I0]."""
    I0 = []
    for u in range(n):
        if rng.random() < p:
            I0.append(u)
    rng.shuffle(I0)
    I = 0
    forb = 0
    for u in I0:
        if not ((forb >> u) & 1):
            I |= (1 << u)
            forb |= (1 << u) | adj[u] | in_adj[u]
    return I

def build_core_private_template(m, seed=42):
    """
    Attempt to build a d-regular-ish digraph on n = m^3 vertices with core-plus-private
    out-neighbors:
    Partition V into m blocks B_0, ..., B_{m-1} of size m^2.
    Inside each B_i, partition into m sub-clusters C_{i,0}, ..., C_{i,m-1} of size m.
    Try to make N^{--}[w] small while keeping QKs small.
    Variant: cyclic blocks B_i -> B_{i+1} with internal tournament or sparse arcs.
    """
    rng = random.Random(seed)
    n = m * m * m
    adj = [0] * n
    in_adj = [0] * n
    # Each vertex in B_i points to m^2/2 vertices in B_i (regular tournament on B_i)
    # AND to 1 vertex in each of m/2 other blocks?
    # Let's test: B_i has internal regular tournament (out-deg (m^2-1)/2) +
    # each u in B_i points to m^2/2 vertices of B_{(i+1)%m}
    B_sz = m * m
    for i in range(m):
        base = i * B_sz
        nxt = ((i + 1) % m) * B_sz
        for a in range(B_sz):
            u = base + a
            # Internal tournament on B_i
            for step in range(1, (B_sz - 1) // 2 + 1):
                v = base + (a + step) % B_sz
                adj[u] |= (1 << v)
            # Half of B_{i+1}
            for step in range(B_sz // 2):
                v = nxt + (a + step) % B_sz
                adj[u] |= (1 << v)
    for u in range(n):
        m_out = adj[u]
        while m_out:
            lsb = m_out & -m_out
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m_out ^= lsb
    return n, adj, in_adj

# 1. Test Probabilistic Expansion-to-LQK on random regular-ish digraphs D(n, p_edge)
print("=== 1. Probabilistic Expansion-to-LQK on D(n, p_edge) ===")
rng = random.Random(7)
for n, p_edge in [(64, 0.25), (125, 0.20), (216, 0.167)]:
    adj = [0] * n
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p_edge:
                adj[u] |= (1 << v)
                in_adj[v] |= (1 << u)
    degs = [((adj[u] | in_adj[u])).bit_count() for u in range(n)]
    Delta = max(degs)
    min_n2_in = min(closed_in(closed_in(1 << w, in_adj), in_adj).bit_count() for w in range(n))
    p_samp = 1.0 / (2.0 * Delta)  # slightly larger than 1/(8*Delta) for finite n
    qks_found = 0
    best_cov = 0
    trials = 50
    for _ in range(trials):
        I = sample_mis_of_I0(n, adj, in_adj, p_samp, rng)
        ok, n1 = is_qk(I, n, adj)
        if ok:
            qks_found += 1
            best_cov = max(best_cov, n1.bit_count())
    print(f"D({n:3d}, {p_edge:.3f}): Delta={Delta:2d}, min|N^--[w]|={min_n2_in:3d} ({min_n2_in/n:.2f}n), "
          f"MIS(I0) QKs={qks_found:2d}/{trials}, max|N^+[Q]|={best_cov:3d} ({best_cov/n:.3f}n)")

# 2. Test core-private / cyclic-tournament template (small N^--[w]!)
print("\n=== 2. Cyclic-tournament template (small N^--[w]) ===")
for m in [3, 4, 5]:
    n, adj, in_adj = build_core_private_template(m)
    Delta = max((adj[u] | in_adj[u]).bit_count() for u in range(n))
    min_n2_in = min(closed_in(closed_in(1 << w, in_adj), in_adj).bit_count() for w in range(n))
    # Find QK by greedy MIS of full graph (random ordering)
    qks_found = 0
    best_cov = 0
    for _ in range(40):
        order = list(range(n))
        rng.shuffle(order)
        J = 0
        forb = 0
        for u in order:
            if not ((forb >> u) & 1):
                J |= (1 << u)
                forb |= (1 << u) | adj[u] | in_adj[u]
        ok, n1 = is_qk(J, n, adj)
        if ok:
            qks_found += 1
            best_cov = max(best_cov, n1.bit_count())
    print(f"CyclicTourn(m={m}, n={n:3d}): Delta={Delta:2d}, min|N^--[w]|={min_n2_in:3d} ({min_n2_in/n:.2f}n), "
          f"random MIS QKs={qks_found:2d}/40, max|N^+[Q]|={best_cov:3d} ({best_cov/n:.3f}n)")
