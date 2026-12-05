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

rng = random.Random(5555)
delta1_tested = 0
delta1_fails = 0
delta1_nonqk = 0
for trial in range(500):
    nb = rng.randint(2, 6)
    na = rng.randint(1, 4)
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
    pairs = [(u, v) for u in range(1, n) for v in range(u + 1, n) if not (u in B and v in B)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if (G[u] & G[v]) == 0 and rng.random() < 0.35:
            G[u] |= (1 << v); G[v] |= (1 << u)
        else:
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    if not is_sc(n, adj): continue
    np, r2, G_chk = precompute(n, adj)
    assert is_tf(n, G_chk)
    full = (1 << n) - 1
    m_in_r2u = bool((r2[u_star] >> m) & 1)
    H_mask = (1 << m) | sum(1 << b for b in B)
    B_good = []
    B0 = []
    for b in B:
        if (G_chk[m] >> b) & 1:
            B0.append(b)
        if m_in_r2u:
            B_good.append(b)
        else:
            npH = ((1 << b) | (adj[b] & H_mask))
            r2H = npH
            x = npH
            while x:
                lsb = x & -x; r2H |= (adj[lsb.bit_length() - 1] & H_mask); x ^= lsb
            if (r2H >> m) & 1:
                B_good.append(b)
    w = [rng.choice([0, 0, 1, 2, 5]) for _ in range(n)]
    if sum(w) == 0: w[m] = 1
    W = sum(w)
    def wsum(mask):
        s = 0; x = mask
        while x:
            lsb = x & -x; s += w[lsb.bit_length() - 1]; x ^= lsb
        return s
    cands = [((1 << m), np[m], r2[m])]
    for b in B0:
        cands.append(((1 << m) | (1 << b), np[m] | np[b], r2[m] | r2[b]))
    for b in B_good:
        cands.append(((1 << u_star) | (1 << b), np[u_star] | np[b], r2[u_star] | r2[b]))
    best = max(cands, key=lambda item: (wsum(item[1]), bin(item[1]).count('1')))
    delta1_tested += 1
    if best[2] != full:
        delta1_nonqk += 1
    if 2 * wsum(best[1]) < W:
        delta1_fails += 1

print(f"delta^-(D)<=1 Theorem (n=5..12): tested={delta1_tested}, non-QK lex-max={delta1_nonqk}, cov<1/2={delta1_fails}")

for shape in [(3, 2, 2), (4, 1, 2), (3, 1, 3)]:
    nb, na, nm = shape
    B = list(range(1, 1 + nb))
    A = list(range(1 + nb, 1 + nb + na))
    M = list(range(1 + nb + na, 8))
    best_r = 2.0
    best_ex = None
    for restart in range(60):
        adj = [0] * 8
        for a in A: adj[0] |= (1 << a)
        for m in M: adj[m] |= (1 << 0)
        adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
        for i in range(nb):
            for j in range(i + 1, nb):
                u, v = B[i], B[j]
                if u <= 3 and v <= 3: continue
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        G = [0] * 8
        for b in B: G[0] |= (1 << b); G[b] |= (1 << 0)
        pairs = [(u, v) for u in range(1, 8) for v in range(u + 1, 8) if not (u in B and v in B)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if (G[u] & G[v]) == 0 and rng.random() < 0.35:
                G[u] |= (1 << v); G[v] |= (1 << u)
            else:
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        if not is_sc(8, adj): continue
        w = [rng.choice([0, 1, 2, 5]) for _ in range(8)]
        if sum(w) == 0: w[1] = 1
        def eval_f8_float(a_cur, w_cur):
            np, r2, Gc = precompute(8, a_cur)
            full = 255
            W = sum(w_cur)
            def ws(mask):
                s = 0; x = mask
                while x: lsb = x & -x; s += w_cur[lsb.bit_length() - 1]; x ^= lsb
                return s
            b_val = 0
            for b in B:
                if (r2[0] | r2[b]) == full: b_val = max(b_val, ws(np[0] | np[b]))
            for m in M:
                if r2[m] == full: b_val = max(b_val, ws(np[m]))
                for b in B:
                    if ((Gc[m] >> b) & 1) and (r2[m] | r2[b]) == full:
                        b_val = max(b_val, ws(np[m] | np[b]))
            for i in range(len(M)):
                for j in range(i + 1, len(M)):
                    if ((Gc[M[i]] >> M[j]) & 1) and (r2[M[i]] | r2[M[j]]) == full:
                        b_val = max(b_val, ws(np[M[i]] | np[M[j]]))
            return b_val / W
        val = eval_f8_float(adj, w)
        for step in range(250):
            ca = list(adj); cw = list(w)
            if rng.random() < 0.5:
                idx = rng.randrange(8)
                cw[idx] = max(0, cw[idx] + rng.choice([-2, -1, 1, 2]))
                if sum(cw) == 0: cw[1] = 1
            else:
                u, v = rng.sample(range(1, 8), 2)
                if u in B and v in B:
                    if (ca[u] >> v) & 1: ca[u] ^= (1 << v); ca[v] |= (1 << u)
                    else: ca[v] ^= (1 << u); ca[u] |= (1 << v)
                else:
                    ca[u] &= ~(1 << v); ca[v] &= ~(1 << u)
                    s = rng.randrange(3)
                    if s == 1: ca[u] |= (1 << v)
                    elif s == 2: ca[v] |= (1 << u)
                _, _, Gc = precompute(8, ca)
                if not is_tf(8, Gc) or not is_sc(8, ca): continue
            vc = eval_f8_float(ca, cw)
            if vc <= val:
                adj, w, val = ca, cw, vc
        if val < best_r:
            best_r = val
            best_ex = (adj, w)
    print(f"Joint hill-climb Shape {shape}: min F_8 = {best_r:.4f}, w={best_ex[1] if best_ex else None}")
    if best_r < 0.5:
        print(f"  BELOW 1/2! adj={best_ex[0]}")
