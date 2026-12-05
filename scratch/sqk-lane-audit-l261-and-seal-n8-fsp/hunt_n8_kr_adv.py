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

def is_tf_complement(n, adj):
    # check G = D_bar is triangle-free
    G = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                G[u] |= (1 << v)
    for u in range(n):
        for v in range(u + 1, n):
            if (G[u] >> v) & 1:
                if G[u] & G[v]:
                    return False
    return True

def eval_n8_kr(adj, w):
    n = 8; full = (1 << n) - 1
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
    def wsum(mask):
        s = 0; m = mask
        while m:
            lsb = m & -m; s += w[lsb.bit_length() - 1]; m ^= lsb
        return s
    W = sum(w)
    best_key = (-1, -1); best_J = None; best_r2 = 0
    for u in range(n):
        k = (wsum(np[u]), bin(np[u]).count('1'))
        if k > best_key: best_key, best_J, best_r2 = k, (u,), r2[u]
    for u in range(n):
        for v in range(u + 1, n):
            if (G[u] >> v) & 1:
                c = np[u] | np[v]
                k = (wsum(c), bin(c).count('1'))
                if k > best_key: best_key, best_J, best_r2 = k, (u, v), r2[u] | r2[v]
    if best_r2 == full:
        return 2.0, "QK", None
    U = full ^ best_r2
    U_verts = [v for v in range(n) if (U >> v) & 1]
    best_u = max(U_verts, key=lambda u: (wsum(np[u] & U), bin(np[u] & U).count('1')))
    ng = G[best_u]
    best_kr = 0
    kr_qks = 0
    m = ng
    while m:
        lsb = m & -m; b = lsb.bit_length() - 1
        if (r2[best_u] | r2[b]) == full:
            kr_qks += 1
            val = wsum(np[best_u] | np[b])
            if val > best_kr: best_kr = val
        m ^= lsb
    # Also check ALL QKs!
    best_all = 0
    for u in range(n):
        if r2[u] == full:
            val = wsum(np[u])
            if val > best_all: best_all = val
    for u in range(n):
        for v in range(u + 1, n):
            if (G[u] >> v) & 1 and (r2[u] | r2[v]) == full:
                val = wsum(np[u] | np[v])
                if val > best_all: best_all = val
    return best_kr / W, f"u*={best_u},|U|={len(U_verts)},|B|={bin(ng).count('1')},kr_qks={kr_qks},all={best_all/W:.4f}", (best_u, best_J)

rng = random.Random(20261205)
min_kr = 2.0
best_ex = None

for shape in [(3,1,3), (3,2,2), (3,3,1), (4,1,2), (4,2,1), (5,1,1)]:
    nb, na, nm = shape
    B = list(range(1, 1 + nb))
    A = list(range(1 + nb, 1 + nb + na))
    M = list(range(1 + nb + na, 8))
    shape_min = 2.0
    shape_ex = None
    for restart in range(60):
        adj = [0] * 8
        for a in A: adj[0] |= (1 << a)
        for m in M: adj[m] |= (1 << 0)
        adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
        if nm == 3:
            # make M a C3!
            adj[M[0]] |= (1 << M[1]); adj[M[1]] |= (1 << M[2]); adj[M[2]] |= (1 << M[0])
        for i in range(len(B)):
            for j in range(i + 1, len(B)):
                u, v = B[i], B[j]
                if u <= 3 and v <= 3: continue
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        G = [0] * 8
        for b in B: G[0] |= (1 << b); G[b] |= (1 << 0)
        pairs = [(u, v) for u in range(1, 8) for v in range(u + 1, 8)
                 if not (u in B and v in B) and not (nm == 3 and u in M and v in M)]
        rng.shuffle(pairs)
        for u, v in pairs:
            can_ne = ((G[u] & G[v]) == 0)
            if can_ne and rng.random() < 0.35:
                G[u] |= (1 << v); G[v] |= (1 << u)
            else:
                if u in B and v in A and rng.random() < 0.85: adj[v] |= (1 << u)
                elif u in A and v in B and rng.random() < 0.85: adj[u] |= (1 << v)
                elif rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        if not is_sc(8, adj): continue
        w = [0] + [rng.randint(1, 6) for _ in range(7)]
        val, info, meta = eval_n8_kr(adj, w)
        # hill-climb on w and adj!
        for step in range(200):
            cand_adj = list(adj); cand_w = list(w)
            if rng.random() < 0.55:
                idx = rng.randrange(8)
                cand_w[idx] = max(0, cand_w[idx] + rng.choice([-2, -1, 1, 2]))
                if sum(cand_w) == 0: cand_w[1] = 1
            else:
                u, v = rng.sample(range(8), 2)
                cand_adj[u] &= ~(1 << v); cand_adj[v] &= ~(1 << u)
                s = rng.randrange(3)
                if s == 1: cand_adj[u] |= (1 << v)
                elif s == 2: cand_adj[v] |= (1 << u)
                if not is_tf_complement(8, cand_adj) or not is_sc(8, cand_adj):
                    continue
            vc, ic, mc = eval_n8_kr(cand_adj, cand_w)
            if vc <= val:
                adj, w, val, info, meta = cand_adj, cand_w, vc, ic, mc
        if val < shape_min:
            shape_min, shape_ex = val, (info, adj, w, meta)
    print(f"Shape {shape}: min KR = {shape_min:.4f}, {shape_ex[0] if shape_ex else 'none'}")
    if shape_ex and shape_min < 0.5:
        print(f"  KR < 1/2 witness: w={shape_ex[2]}, meta={shape_ex[3]}, adj={shape_ex[1]}")
