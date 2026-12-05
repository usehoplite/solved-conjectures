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
        while m: lsb = m & -m; x |= adj[lsb.bit_length() - 1]; m ^= lsb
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

def exact_wlqk_from_list(n, qks):
    m = len(qks)
    if m == 0: return Fraction(0)
    cols = n + m
    T = []
    for j, (_, nplus) in enumerate(qks):
        row = [Fraction(1) if ((nplus >> i) & 1) else Fraction(0) for i in range(n)]
        row += [Fraction(1) if k == j else Fraction(0) for k in range(m)]
        row.append(Fraction(1))
        T.append(row)
    T.append([Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)])
    basis = [n + j for j in range(m)]
    while True:
        enter = -1
        for c in range(cols):
            if T[m][c] < 0: enter = c; break
        if enter == -1: break
        leave = -1; best_r = None
        for r in range(m):
            if T[r][enter] > 0:
                ratio = T[r][cols] / T[r][enter]
                if best_r is None or ratio < best_r or (ratio == best_r and basis[r] < basis[leave]):
                    best_r, leave = ratio, r
        if leave == -1: return Fraction(0)
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(m + 1):
            if r != leave and T[r][enter] != 0:
                fac = T[r][enter]
                T[r] = [T[r][c] - fac * T[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    return Fraction(1) / T[m][cols]

def all_qks(n, adj):
    full = (1 << n) - 1
    np, r2, G = precompute(n, adj)
    qks = []
    for v in range(n):
        if r2[v] == full: qks.append(((v,), np[v]))
    for u in range(n):
        for v in range(u + 1, n):
            if ((G[u] >> v) & 1) and (r2[u] | r2[v]) == full:
                qks.append(((u, v), np[u] | np[v]))
    return qks

# Test Shape (3, 1, 3) Subcase 2b: u*=0, B={1,2,3} C3, q=4 (0->4->B, 4 not-> M), M={5,6,7} -> 0
# Force b3=3 -> m1=5 ONLY, P1={0,1} NOT a QK, and at least one of P2, P3 IS a QK!
rng = random.Random(7777)
s313_tested = 0; s313_min_lp = Fraction(2); s313_two_qk_cover = 0
for trial in range(1000):
    adj = [0] * 8
    adj[0] |= (1 << 4)
    adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
    for b in [1, 2, 3]: adj[4] |= (1 << b)
    for m in [5, 6, 7]: adj[m] |= (1 << 0)
    adj[3] |= (1 << 5) # b3 -> m1
    G = [0] * 8
    for b in [1, 2, 3]: G[0] |= (1 << b); G[b] |= (1 << 0)
    # m1=5 has no arc from 1, 2
    for b in [1, 2]:
        if rng.random() < 0.5: adj[5] |= (1 << b)
        else: G[5] |= (1 << b); G[b] |= (1 << 5)
    # other pairs: (4, M) only <- or non-edge; (B, {6,7}); (M, M)
    pairs = [(4, m) for m in [5, 6, 7]] + [(b, m) for b in [1, 2, 3] for m in [6, 7]] + [(5, 6), (5, 7), (6, 7)]
    rng.shuffle(pairs)
    for u, v in pairs:
        can_ne = ((G[u] & G[v]) == 0)
        if u == 4:
            if can_ne and rng.random() < 0.4: G[u] |= (1 << v); G[v] |= (1 << u)
            else: adj[v] |= (1 << u)
        else:
            if can_ne and rng.random() < 0.35: G[u] |= (1 << v); G[v] |= (1 << u)
            elif rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    if not is_sc(8, adj): continue
    np, r2, Gc = precompute(8, adj)
    if not is_tf(8, Gc): continue
    # check every m in {5,6,7} has in-neighbor in B
    if not all(any((adj[b] >> m) & 1 for b in [1, 2, 3]) for m in [5, 6, 7]): continue
    # check P1 not QK, at least one of P2, P3 is QK
    if (r2[0] | r2[1]) == 255: continue
    if (r2[0] | r2[2]) != 255 and (r2[0] | r2[3]) != 255: continue
    s313_tested += 1
    qks = all_qks(8, adj)
    t = exact_wlqk_from_list(8, qks)
    if t < s313_min_lp: s313_min_lp = t
    # check if there exist TWO QKs covering all 8 vertices (Strong-P / 2-QK cover!)
    has2 = any((qks[i][1] | qks[j][1]) == 255 for i in range(len(qks)) for j in range(i, len(qks)))
    if has2: s313_two_qk_cover += 1

print(f"Shape (3,1,3) Subcase 2b: tested={s313_tested}, 2-QK full cover={s313_two_qk_cover}/{s313_tested}, min exact LP={s313_min_lp}")

# Test Shape (4, 1, 2): u*=0, B={1,2,3,4} (score 1,1,2,2 or 0,2,2,2), q=5 (0->5->B, 5 not-> M), M={6,7} -> 0
s412_tested = 0; s412_min_lp = Fraction(2); s412_two_qk_cover = 0
for trial in range(1000):
    adj = [0] * 8
    adj[0] |= (1 << 5)
    # B = {1,2,3,4}: C3 on 1,2,3; 4 either beaten by 1,2,3 (0,2,2,2) or beaten by 1,2 and beats 3 (1,1,2,2)
    adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
    adj[1] |= (1 << 4); adj[2] |= (1 << 4)
    if rng.random() < 0.5: adj[3] |= (1 << 4)
    else: adj[4] |= (1 << 3)
    for b in [1, 2, 3, 4]: adj[5] |= (1 << b)
    for m in [6, 7]: adj[m] |= (1 << 0)
    G = [0] * 8
    for b in [1, 2, 3, 4]: G[0] |= (1 << b); G[b] |= (1 << 0)
    pairs = [(5, 6), (5, 7), (6, 7)] + [(b, m) for b in [1, 2, 3, 4] for m in [6, 7]]
    rng.shuffle(pairs)
    for u, v in pairs:
        can_ne = ((G[u] & G[v]) == 0)
        if u == 5:
            if can_ne and rng.random() < 0.4: G[u] |= (1 << v); G[v] |= (1 << u)
            else: adj[v] |= (1 << u)
        else:
            if can_ne and rng.random() < 0.35: G[u] |= (1 << v); G[v] |= (1 << u)
            elif rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    if not is_sc(8, adj): continue
    np, r2, Gc = precompute(8, adj)
    if not is_tf(8, Gc): continue
    if not all(any((adj[b] >> m) & 1 for b in [1, 2, 3, 4]) for m in [6, 7]): continue
    s412_tested += 1
    qks = all_qks(8, adj)
    t = exact_wlqk_from_list(8, qks)
    if t < s412_min_lp: s412_min_lp = t
    has2 = any((qks[i][1] | qks[j][1]) == 255 for i in range(len(qks)) for j in range(i, len(qks)))
    if has2: s412_two_qk_cover += 1

print(f"Shape (4,1,2): tested={s412_tested}, 2-QK full cover={s412_two_qk_cover}/{s412_tested}, min exact LP={s412_min_lp}")
