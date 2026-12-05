from fractions import Fraction
import random

def is_sc(n, adj):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s; q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt; vis |= lsb; q.append(lsb.bit_length() - 1); nxt ^= lsb
        if vis != full: return False
    return True

def precompute(n, adj):
    np = [(1 << v) | adj[v] for v in range(n)]
    r2 = [0] * n
    for v in range(n):
        m = np[v]; x = m
        while m:
            lsb = m & -m; x |= adj[lsb.bit_length() - 1]; m ^= lsb
        r2[v] = x
    G = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                G[u] |= (1 << v)
    return np, r2, G

rng = random.Random(31415)
tested_b = 0
fail_b = 0
min_b = Fraction(2)
for trial in range(500):
    nb = rng.randint(3, 6)
    na = rng.randint(1, 3)
    n = 1 + nb + na + 1
    u_star = 0
    B = list(range(1, 1 + nb))
    A = list(range(1 + nb, 1 + nb + na))
    m = n - 1
    adj = [0] * n
    for a in A: adj[u_star] |= (1 << a)
    adj[m] |= (1 << u_star)
    for i in range(nb):
        for j in range(i + 1, nb):
            if rng.random() < 0.5: adj[B[i]] |= (1 << B[j])
            else: adj[B[j]] |= (1 << B[i])
    G = [0] * n
    for b in B: G[u_star] |= (1 << b); G[b] |= (1 << u_star)
    b_minus = rng.choice(B)
    adj[b_minus] |= (1 << m)
    for b in B:
        if b == b_minus: continue
        r = rng.random()
        if r < 0.4:
            G[m] |= (1 << b); G[b] |= (1 << m)
        elif r < 0.7:
            adj[m] |= (1 << b)
        else:
            adj[b] |= (1 << m)
    for a in A:
        if (G[a] & G[m]) == 0 and rng.random() < 0.3:
            G[a] |= (1 << m); G[m] |= (1 << a)
        else:
            adj[m] |= (1 << a)
    pairs = [(u, v) for u in A for v in A if u < v] + [(a, b) for a in A for b in B]
    rng.shuffle(pairs)
    for u, v in pairs:
        if (G[u] & G[v]) == 0 and rng.random() < 0.25:
            G[u] |= (1 << v); G[v] |= (1 << u)
        else:
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    if not is_sc(n, adj): continue
    np, r2, G_chk = precompute(n, adj)
    if (r2[u_star] >> m) & 1: continue
    tested_b += 1
    full = (1 << n) - 1
    w = [rng.choice([0, 1, 2, 5]) for _ in range(n)]
    if sum(w) == 0: w[m] = 1
    W = sum(w)
    def wsum(mask):
        s = 0; x = mask
        while x:
            lsb = x & -x; s += w[lsb.bit_length() - 1]; x ^= lsb
        return s
    best = 0
    if r2[m] == full:
        best = max(best, wsum(np[m]))
    for b in B:
        if (G_chk[m] >> b) & 1 and (r2[m] | r2[b]) == full:
            best = max(best, wsum(np[m] | np[b]))
        if (r2[u_star] | r2[b]) == full:
            best = max(best, wsum(np[u_star] | np[b]))
    ratio = Fraction(best, W)
    if ratio < min_b: min_b = ratio
    if ratio < Fraction(1, 2): fail_b += 1

print(f"|M^-|=1 Subcase B (m not in N++(u*), B^0!=empty, n=6..11): tested={tested_b}, fails(<1/2)={fail_b}, min={min_b} ({float(min_b):.4f})")
