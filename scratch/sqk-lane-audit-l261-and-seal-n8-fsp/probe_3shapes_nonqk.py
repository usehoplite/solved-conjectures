import random
from fractions import Fraction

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

def is_tf(n, G):
    for u in range(n):
        for v in range(u + 1, n):
            if ((G[u] >> v) & 1) and (G[u] & G[v]):
                return False
    return True

def eval_nonqk_f8(adj, w):
    n = 8; full = 255
    np, r2, G = precompute(n, adj)
    W = sum(w)
    def ws(mask):
        s = 0; x = mask
        while x: lsb = x & -x; s += w[lsb.bit_length() - 1]; x ^= lsb
        return s
    best_key = (-1, -1); best_r2 = 0; best_J = None
    for u in range(n):
        k = (ws(np[u]), bin(np[u]).count('1'))
        if k > best_key: best_key, best_r2, best_J = k, r2[u], (u,)
    for u in range(n):
        for v in range(u + 1, n):
            if (G[u] >> v) & 1:
                c = np[u] | np[v]
                k = (ws(c), bin(c).count('1'))
                if k > best_key: best_key, best_r2, best_J = k, r2[u] | r2[v], (u, v)
    if best_r2 == full:
        return 2.0, None
    U = full ^ best_r2
    U_verts = [v for v in range(n) if (U >> v) & 1]
    u_star = max(U_verts, key=lambda u: (ws(np[u] & U), bin(np[u] & U).count('1')))
    B = [v for v in range(n) if (G[u_star] >> v) & 1]
    A = [v for v in range(n) if (adj[u_star] >> v) & 1]
    M = [v for v in range(n) if (adj[v] >> u_star) & 1]
    shape = (len(B), len(A), len(M))
    # eval F_8
    best_kr = 0; best_f8 = 0
    kr_qks = 0
    for b in B:
        if (r2[u_star] | r2[b]) == full:
            kr_qks += 1
            v = ws(np[u_star] | np[b])
            best_kr = max(best_kr, v); best_f8 = max(best_f8, v)
    for m in M:
        if r2[m] == full:
            best_f8 = max(best_f8, ws(np[m]))
        for b in B:
            if ((G[m] >> b) & 1) and (r2[m] | r2[b]) == full:
                best_f8 = max(best_f8, ws(np[m] | np[b]))
    for i in range(len(M)):
        for j in range(i + 1, len(M)):
            if ((G[M[i]] >> M[j]) & 1) and (r2[M[i]] | r2[M[j]]) == full:
                best_f8 = max(best_f8, ws(np[M[i]] | np[M[j]]))
    return best_f8 / W, (shape, best_kr / W, kr_qks, u_star, best_J, B, A, M)

rng = random.Random(4242)
by_shape = {}
for trial in range(8000):
    shape0 = rng.choice([(3, 2, 2), (4, 1, 2), (3, 1, 3)])
    nb, na, nm = shape0
    B0 = list(range(1, 1 + nb))
    A0 = list(range(1 + nb, 1 + nb + na))
    M0 = list(range(1 + nb + na, 8))
    adj = [0] * 8
    for a in A0: adj[0] |= (1 << a)
    for m in M0: adj[m] |= (1 << 0)
    adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
    for i in range(nb):
        for j in range(i + 1, nb):
            u, v = B0[i], B0[j]
            if u <= 3 and v <= 3: continue
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    G = [0] * 8
    for b in B0: G[0] |= (1 << b); G[b] |= (1 << 0)
    # Force A0[0] -> B0 so J* = {A0[0]} covers B0!
    q = A0[0]
    for b in B0: adj[q] |= (1 << b)
    # No arcs q -> M0!
    pairs = [(u, v) for u in range(1, 8) for v in range(u + 1, 8)
             if not (u in B0 and v in B0) and not (u == q and v in B0) and not (v == q and u in B0)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if (G[u] & G[v]) == 0 and rng.random() < 0.35:
            G[u] |= (1 << v); G[v] |= (1 << u)
        else:
            if u == q and v in M0: adj[v] |= (1 << u)
            elif v == q and u in M0: adj[u] |= (1 << v)
            elif rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    if not is_sc(8, adj): continue
    # Give weights biased so J*={q} is maximizer
    w = [0] * 8
    for b in B0: w[b] = rng.randint(2, 6)
    for a in A0: w[a] = rng.randint(0, 3)
    for m in M0: w[m] = rng.randint(1, 5)
    if sum(w) == 0: w[1] = 1
    r, info = eval_nonqk_f8(adj, w)
    if info is not None:
        sh = info[0]
        if sh not in by_shape:
            by_shape[sh] = [0, 2.0, 2.0, 0, None]
        by_shape[sh][0] += 1
        if info[1] < by_shape[sh][2]: by_shape[sh][2] = info[1]
        if info[2] == 0: by_shape[sh][3] += 1
        if r < by_shape[sh][1]:
            by_shape[sh][1] = r
            by_shape[sh][4] = (info, adj, w)

for sh in sorted(by_shape.keys()):
    cnt, min_f8, min_kr, zero_kr, ex = by_shape[sh]
    print(f"Shape {sh}: hits={cnt:4d}, min_F8={min_f8:.4f}, min_KR={min_kr:.4f}, zero_KR_hits={zero_kr}")
    if min_kr < 0.5:
        print(f"  min_KR<1/2 example: {ex[0]}, w={ex[2]}")
