import itertools
import random
from collections import defaultdict

def all_qks(n, adj):
    """Find all quasi-kernels of digraph on 0..n-1 with out-neighbor bitmasks adj."""
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lsb
    # Precompute undirected adjacency for independence
    undir = [adj[u] | in_adj[u] for u in range(n)]
    
    qks = []
    # Backtrack independent sets
    def bt(idx, cur_mask, forbidden):
        if idx == n:
            if cur_mask == 0:
                return
            # Check reachability in <= 2 steps
            n1 = cur_mask
            m = cur_mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n1 |= adj[u]
                m ^= lsb
            if n1 == full:
                qks.append((cur_mask, n1))
                return
            n2 = n1
            m = n1 & ~cur_mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n2 |= adj[u]
                m ^= lsb
            if n2 == full:
                qks.append((cur_mask, n1))
            return
        # Option 1: skip idx
        bt(idx + 1, cur_mask, forbidden)
        # Option 2: include idx if not forbidden
        if not (forbidden & (1 << idx)):
            bt(idx + 1, cur_mask | (1 << idx), forbidden | undir[idx] | (1 << idx))
    bt(0, 0, 0)
    return qks

def analyze(n, adj):
    qks = all_qks(n, adj)
    L_mask = 0
    for q, n1 in qks:
        L_mask |= q
    ell = L_mask.bit_count()
    r = 0
    best_n1 = 0
    for q, n1 in qks:
        cov_L = (n1 & L_mask).bit_count()
        if cov_L > r:
            r = cov_L
        c = n1.bit_count()
        if c > best_n1:
            best_n1 = c
    return ell, r, best_n1, len(qks), L_mask

# 1. Exhaustive on small oriented graphs? For n=4,5,6 random + structured
print("=== Random digraphs (various densities) ===")
min_ratio = 1.0
min_example = None
for n in range(3, 14):
    trials = 2000 if n <= 9 else (500 if n <= 11 else 150)
    n_min = 1.0
    for _ in range(trials):
        p = random.choice([0.15, 0.25, 0.35, 0.5, 0.7])
        oriented = random.choice([True, False])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if oriented:
                    x = random.random()
                    if x < p / 2:
                        adj[u] |= (1 << v)
                    elif x < p:
                        adj[v] |= (1 << u)
                else:
                    if random.random() < p:
                        adj[u] |= (1 << v)
                    if random.random() < p:
                        adj[v] |= (1 << u)
        ell, r, best_n1, nq, _ = analyze(n, adj)
        ratio = r / ell
        if ratio < n_min:
            n_min = ratio
        if ratio < min_ratio:
            min_ratio = ratio
            min_example = (n, ell, r, best_n1, adj)
    print(f"n={n:2d}: min r/|L| = {n_min:.4f}")

print(f"\nGlobal random min r/|L| = {min_ratio:.4f}: n={min_example[0]}, ell={min_example[1]}, r={min_example[2]}, max|N+[Q]|={min_example[3]}")

# 2. Special families: C_k, regular tournaments, C_4[C_3], Paley-like circulants, source-free blowups
print("\n=== Structured families ===")
def circulant(n, steps):
    adj = [0] * n
    for u in range(n):
        for s in steps:
            v = (u + s) % n
            if v != u:
                adj[u] |= (1 << v)
    return adj

families = [
    ("C3", 3, circulant(3, [1])),
    ("C4", 4, circulant(4, [1])),
    ("C5", 5, circulant(5, [1])),
    ("C6", 6, circulant(6, [1])),
    ("C7", 7, circulant(7, [1])),
    ("T3", 3, circulant(3, [1])),
    ("T5 (reg tourn)", 5, circulant(5, [1, 2])),
    ("T7 (Paley)", 7, circulant(7, [1, 2, 4])),
    ("T9 (circ 1,2,3,4)", 9, circulant(9, [1, 2, 3, 4])),
    ("T11 (Paley)", 11, circulant(11, [1, 3, 4, 5, 9])),
    ("T13 (circ 1..6)", 13, circulant(13, [1, 2, 3, 4, 5, 6])),
]

# C_4[C_3]: 12 vertices
adj_c4c3 = [0] * 12
for b in range(4):
    for x in range(3):
        u = 3 * b + x
        # internal C3
        adj_c4c3[u] |= (1 << (3 * b + (x + 1) % 3))
        # to next block
        nb = (b + 1) % 4
        for y in range(3):
            adj_c4c3[u] |= (1 << (3 * nb + y))
families.append(("C4[C3]", 12, adj_c4c3))

# C_3[C_3]: 9 vertices
adj_c3c3 = [0] * 9
for b in range(3):
    for x in range(3):
        u = 3 * b + x
        adj_c3c3[u] |= (1 << (3 * b + (x + 1) % 3))
        nb = (b + 1) % 3
        for y in range(3):
            adj_c3c3[u] |= (1 << (3 * nb + y))
families.append(("C3[C3]", 9, adj_c3c3))

# Regular tournament T_5 with a source s -> t -> T_5 (from obstruction 3)
adj_obs3 = [0] * 7
adj_obs3[0] |= (1 << 1)
for v in range(2, 7):
    adj_obs3[1] |= (1 << v)
for u in range(5):
    for s in [1, 2]:
        adj_obs3[2 + u] |= (1 << (2 + (u + s) % 5))
families.append(("s->t->T5", 7, adj_obs3))

for name, n, adj in families:
    ell, r, best_n1, nq, _ = analyze(n, adj)
    print(f"{name:20s}: n={n:2d}, |L|={ell:2d}, r={r:2d}, r/|L|={r/ell:.4f}, max|N+[Q]|={best_n1:2d}, #QKs={nq}")
