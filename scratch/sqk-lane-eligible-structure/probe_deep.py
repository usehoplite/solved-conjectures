import random
import math

def all_qks(n, adj):
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lsb
    undir = [adj[u] | in_adj[u] for u in range(n)]
    qks = []
    def bt(idx, cur_mask, forbidden):
        if idx == n:
            if cur_mask == 0:
                return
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
        bt(idx + 1, cur_mask, forbidden)
        if not (forbidden & (1 << idx)):
            bt(idx + 1, cur_mask | (1 << idx), forbidden | undir[idx] | (1 << idx))
    bt(0, 0, 0)
    return qks

def circulant(n, steps):
    adj = [0] * n
    for u in range(n):
        for s in steps:
            v = (u + s) % n
            if v != u:
                adj[u] |= (1 << v)
    return adj

def lex_product(n1, adj1, n2, adj2):
    """G1[G2]: replace each vertex of G1 with a copy of G2."""
    n = n1 * n2
    adj = [0] * n
    for u1 in range(n1):
        for u2 in range(n2):
            u = u1 * n2 + u2
            # internal arcs
            m2 = adj2[u2]
            while m2:
                lsb = m2 & -m2
                v2 = lsb.bit_length() - 1
                adj[u] |= (1 << (u1 * n2 + v2))
                m2 ^= lsb
            # external arcs
            m1 = adj1[u1]
            while m1:
                lsb = m1 & -m1
                v1 = lsb.bit_length() - 1
                for v2 in range(n2):
                    adj[u] |= (1 << (v1 * n2 + v2))
                m1 ^= lsb
    return n, adj

def analyze_full(name, n, adj):
    qks = all_qks(n, adj)
    L_mask = 0
    for q, n1 in qks:
        L_mask |= q
    ell = L_mask.bit_count()
    r = max((n1 & L_mask).bit_count() for q, n1 in qks)
    r_min = min((n1 & L_mask).bit_count() for q, n1 in qks)
    max_n1 = max(n1.bit_count() for q, n1 in qks)
    a_L = sum((adj[u] & L_mask).bit_count() for u in range(n) if (L_mask >> u) & 1)
    # Also check alpha(D[L])
    L_verts = [u for u in range(n) if (L_mask >> u) & 1]
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lsb
    undir = [adj[u] | in_adj[u] for u in range(n)]
    alpha_L = 0
    def bt_ind(idx, sz, forb):
        nonlocal alpha_L
        if sz + (len(L_verts) - idx) <= alpha_L:
            return
        if idx == len(L_verts):
            if sz > alpha_L:
                alpha_L = sz
            return
        u = L_verts[idx]
        if not (forb & (1 << u)):
            bt_ind(idx + 1, sz + 1, forb | undir[u] | (1 << u))
        bt_ind(idx + 1, sz, forb)
    bt_ind(0, 0, 0)
    print(f"{name:24s}: n={n:2d}, |L|={ell:2d}, r={r:2d} (min={r_min:2d}), r/|L|={r/ell:.4f}, alpha_L={alpha_L:2d}, a_L={a_L:3d} (avg_d={a_L/ell:.2f}), #QKs={len(qks)}")

# 1. Circulants on n=15, 17, 19, 21 with various step densities
print("=== Circulants (n=15..21) ===")
for n in [15, 17, 19]:
    # Try dense (tournament-like), medium (n^{2/3} ~ 6), sparse (3, 4)
    half = (n - 1) // 2
    analyze_full(f"T_{n} (reg tourn)", n, circulant(n, list(range(1, half + 1))))
    analyze_full(f"C_{n}(1,2,3)", n, circulant(n, [1, 2, 3]))
    analyze_full(f"C_{n}(1,3,5)", n, circulant(n, [1, 3, 5]))
    analyze_full(f"C_{n}(1,2,4,8)", n, circulant(n, [1, 2, 4, 8]))

# 2. Lexicographic products
print("\n=== Lexicographic products ===")
t3 = circulant(3, [1])
t5 = circulant(5, [1, 2])
c4 = circulant(4, [1])
c5 = circulant(5, [1])
for name, (n, adj) in [
    ("T3[T3]", lex_product(3, t3, 3, t3)),
    ("T3[T5]", lex_product(3, t3, 5, t5)),
    ("T5[T3]", lex_product(5, t5, 3, t3)),
    ("C4[T3]", lex_product(4, c4, 3, t3)),
    ("C5[T3]", lex_product(5, c5, 3, t3)),
    ("T3[C4]", lex_product(3, t3, 4, c4)),
]:
    analyze_full(name, n, adj)

# 3. 3-layer B -> A -> S -> B constructions (with internal structure)
print("\n=== 3-layer B -> A -> S -> B ===")
for b_sz, a_sz, s_sz in [(5, 5, 3), (7, 5, 3), (6, 6, 4)]:
    n = b_sz + a_sz + s_sz
    adj = [0] * n
    B = list(range(0, b_sz))
    A = list(range(b_sz, b_sz + a_sz))
    S = list(range(b_sz + a_sz, n))
    # A -> S complete
    for u in A:
        for v in S:
            adj[u] |= (1 << v)
    # B -> A (partial or complete)
    for idx, u in enumerate(B):
        for j in range(max(1, a_sz // 2)):
            v = A[(idx + j) % a_sz]
            adj[u] |= (1 << v)
    # S -> B (partial or complete)
    for idx, u in enumerate(S):
        for v in B:
            adj[u] |= (1 << v)
    # Internal regular tournaments on B, A, S
    for grp in [B, A, S]:
        m = len(grp)
        for i in range(m):
            for step in range(1, (m - 1) // 2 + 1):
                adj[grp[i]] |= (1 << grp[(i + step) % m])
    analyze_full(f"3layer({b_sz},{a_sz},{s_sz})", n, adj)

# 4. Random oriented circulants on n=15, 17, 19
print("\n=== Random oriented circulants ===")
for n in [15, 17, 19]:
    min_r = 1.0
    best = None
    pairs = [(s, n - s) for s in range(1, (n + 1) // 2)]
    for _ in range(40):
        steps = []
        p = random.choice([0.3, 0.5, 0.7, 1.0])
        for a, b in pairs:
            if random.random() < p:
                steps.append(random.choice([a, b]))
        if not steps:
            continue
        adj = circulant(n, steps)
        qks = all_qks(n, adj)
        L_mask = 0
        for q, n1 in qks:
            L_mask |= q
        ell = L_mask.bit_count()
        r = max((n1 & L_mask).bit_count() for q, n1 in qks)
        if r / ell < min_r:
            min_r = r / ell
            best = (steps, ell, r, len(qks))
    print(f"n={n}: min r/|L| = {min_r:.4f}, steps={best[0]}, |L|={best[1]}, r={best[2]}, #QKs={best[3]}")
