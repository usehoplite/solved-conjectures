import random
import math

def compute_nmm(verts, adj, in_adj):
    """For induced subgraph on verts (bitmask), return dict u -> |N^{--}[u]|."""
    res = {}
    m = verts
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n1 = (in_adj[u] & verts) | (1 << u)
        n2 = n1
        x = in_adj[u] & verts
        while x:
            l2 = x & -x
            v = l2.bit_length() - 1
            n2 |= (in_adj[v] & verts)
            x ^= l2
        res[u] = n2.bit_count()
        m ^= lsb
    return res

def greedy_qk(verts, adj, in_adj, order=None):
    """Standard Chvatal-Lovasz QK on induced subgraph verts using given vertex order."""
    if order is None:
        order = []
        m = verts
        while m:
            lsb = m & -m
            order.append(lsb.bit_length() - 1)
            m ^= lsb
    # Iteratively pick first remaining vertex v, delete N^+[v], then unstep in reverse!
    rem = verts
    chosen = []
    for v in order:
        if (rem >> v) & 1:
            chosen.append(v)
            rem &= ~((adj[v] & rem) | (1 << v))
    # Unstep in reverse
    Q = 0
    for v in reversed(chosen):
        # Check if Q has an arc to v
        if (in_adj[v] & Q) == 0:
            Q |= (1 << v)
    return Q

def verify_qk(verts, adj, Q):
    # Check Q subset verts, independent, and N^{++}[Q] == verts
    assert (Q & ~verts) == 0
    m = Q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        assert (adj[u] & Q) == 0, "Not independent!"
        m ^= lsb
    n1 = Q
    m = Q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n1 |= (adj[u] & verts)
        m ^= lsb
    n2 = n1
    m = n1
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        n2 |= (adj[u] & verts)
        m ^= lsb
    assert n2 == verts, "Does not 2-dominate!"
    return n1.bit_count()

def test_peeling_degeneracy(n, adj, K):
    """
    Test: peel vertices w with |N^{--}_{D'}[w]| < K (either deleting w alone or deleting N^+[w]).
    Check what QK size we get by CL in peeling order, reverse peeling order, max-outdeg order, etc.
    """
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lsb
    full = (1 << n) - 1

    # Mode 1: Single-vertex N^+-deletion peeling of small N^{--}
    rem = full
    peeled_w = []
    while rem:
        nmm = compute_nmm(rem, adj, in_adj)
        cands = [u for u, sz in nmm.items() if sz < K]
        if not cands:
            break
        # Pick cand with max out-degree in rem
        w = max(cands, key=lambda u: (adj[u] & rem).bit_count())
        peeled_w.append(w)
        rem &= ~((adj[w] & rem) | (1 << w))

    # Mode 2: Vertex-only peeling (degeneracy order for N^{--})
    rem2 = full
    deg_order = []
    while rem2:
        nmm = compute_nmm(rem2, adj, in_adj)
        u_min = min(nmm, key=lambda u: nmm[u])
        if nmm[u_min] >= K:
            break
        deg_order.append(u_min)
        rem2 &= ~(1 << u_min)

    # Try CL QK with different orders on full graph
    best_cov = 0
    for ord_name, order in [
        ("deg_order", deg_order + [u for u in range(n) if (rem2 >> u) & 1]),
        ("rev_deg", list(reversed(deg_order)) + [u for u in range(n) if (rem2 >> u) & 1]),
        ("max_out", sorted(range(n), key=lambda u: -(adj[u].bit_count()))),
        ("min_in", sorted(range(n), key=lambda u: in_adj[u].bit_count())),
    ]:
        Q = greedy_qk(full, adj, in_adj, order)
        cov = verify_qk(full, adj, Q)
        best_cov = max(best_cov, cov)
    return len(peeled_w), rem.bit_count(), len(deg_order), best_cov

# Generate structured small-N^{--} bounded-degree digraphs:
# 1. Blowups / noisy disjoint cliques with sparse inter-clique arcs
# 2. Cyclic blowups of C_k (k = 5, 6, 7) with cliques of size b
# 3. Local-band circulants (e.g. out-neighbors in [1..d] mod n -> small N^{--} = 2d+1!)
print("=== Local-band circulants: u -> u+1..u+d (mod n) ===")
for n, d in [(60, 10), (100, 15), (120, 20), (125, 25)]:
    adj = [0] * n
    for u in range(n):
        for s in range(1, d + 1):
            adj[u] |= (1 << ((u + s) % n))
    # Here |N^{--}[w]| = 2d + 1 = O(Delta), Delta = 2d, dbar = d!
    K = 3 * d
    pw, rem_sz, deg_len, best_cov = test_peeling_degeneracy(n, adj, K)
    print(f"Band(n={n}, d={d}): max_N--={2*d+1}, peeled_w={pw}, rem={rem_sz}, deg_len={deg_len}, best_QK_cov={best_cov} ({best_cov/n:.3f})")

print("\n=== Cyclic blowup of C_k with dense internal tournaments ===")
for k, b in [(5, 12), (6, 12), (7, 10)]:
    n = k * b
    adj = [0] * n
    for i in range(k):
        # tournament inside block i
        for a in range(b):
            for s in range(1, b // 2 + 1):
                adj[i * b + a] |= (1 << (i * b + (a + s) % b))
        # all arcs from block i to block (i+1)%k
        nxt = (i + 1) % k
        for a in range(b):
            for c in range(b):
                if random.random() < 0.5:
                    adj[i * b + a] |= (1 << (nxt * b + c))
    K = 3 * b + 1
    pw, rem_sz, deg_len, best_cov = test_peeling_degeneracy(n, adj, K)
    print(f"C_{k}[T_{b}] (n={n}): peeled_w={pw}, rem={rem_sz}, deg_len={deg_len}, best_QK_cov={best_cov} ({best_cov/n:.3f})")
