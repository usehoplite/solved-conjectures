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

def eval_f8(adj, w, u_star, B, M):
    n = 8; full = (1 << n) - 1
    np, r2, G = precompute(n, adj)
    W = sum(w)
    def wsum(mask):
        s = 0; x = mask
        while x:
            lsb = x & -x; s += w[lsb.bit_length() - 1]; x ^= lsb
        return s
    best = 0
    # {u*, b}
    for b in B:
        if (r2[u_star] | r2[b]) == full:
            best = max(best, wsum(np[u_star] | np[b]))
    # {m}, {m, b}
    for m in M:
        if r2[m] == full:
            best = max(best, wsum(np[m]))
        for b in B:
            if ((G[m] >> b) & 1) and (r2[m] | r2[b]) == full:
                best = max(best, wsum(np[m] | np[b]))
    # {m1, m2}
    for i in range(len(M)):
        for j in range(i + 1, len(M)):
            m1, m2 = M[i], M[j]
            if ((G[m1] >> m2) & 1) and (r2[m1] | r2[m2]) == full:
                best = max(best, wsum(np[m1] | np[m2]))
    return Fraction(best, W)

rng = random.Random(202612)
for shape in [(3, 2, 2), (4, 1, 2), (3, 1, 3)]:
    nb, na, nm = shape
    B = list(range(1, 1 + nb))
    A = list(range(1 + nb, 1 + nb + na))
    M = list(range(1 + nb + na, 8))
    min_r = Fraction(2)
    best_ex = None
    tested = 0
    for restart in range(100):
        adj = [0] * 8
        for a in A: adj[0] |= (1 << a)
        for m in M: adj[m] |= (1 << 0)
        # B tournament containing C3 on 1,2,3
        adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
        for i in range(nb):
            for j in range(i + 1, nb):
                u, v = B[i], B[j]
                if u <= 3 and v <= 3: continue
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        G = [0] * 8
        for b in B: G[0] |= (1 << b); G[b] |= (1 << 0)
        # Remaining pairs
        pairs = [(u, v) for u in range(1, 8) for v in range(u + 1, 8) if not (u in B and v in B)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if (G[u] & G[v]) == 0 and rng.random() < 0.35:
                G[u] |= (1 << v); G[v] |= (1 << u)
            else:
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        if not is_sc(8, adj): continue
        # check G triangle-free
        np, r2, G_chk = precompute(8, adj)
        tf = True
        for u in range(8):
            for v in range(u + 1, 8):
                if ((G_chk[u] >> v) & 1) and (G_chk[u] & G_chk[v]):
                    tf = False; break
            if not tf: break
        if not tf: continue
        tested += 1
        w = [rng.choice([0, 1, 2, 5]) for _ in range(8)]
        if sum(w) == 0: w[1] = 1
        r = eval_f8(adj, w, 0, B, M)
        # hill-climb on w only (keep shape fixed!)
        for step in range(120):
            cw = list(w)
            idx = rng.randrange(8)
            cw[idx] = max(0, cw[idx] + rng.choice([-3, -1, 1, 3]))
            if sum(cw) == 0: cw[1] = 1
            rc = eval_f8(adj, cw, 0, B, M)
            if rc <= r:
                w, r = cw, rc
        if r < min_r:
            min_r = r
            best_ex = (adj, w)
    print(f"Shape {shape}: tested={tested}, min F_8 = {min_r} ({float(min_r):.4f}), w={best_ex[1] if best_ex else None}")
    if min_r < Fraction(1, 2):
        print(f"  BELOW 1/2! adj={best_ex[0]}")
