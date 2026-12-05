import random

def in_masks(n, adj):
    inm = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            inm[v] |= (1 << u)
            m ^= lsb
    return inm

def solve_bp_lp(nP, b_cnt, adjP):
    # B_P = 0..b_cnt-1 (semicomplete), K_P = b_cnt..nP-1 (alpha<=2),
    # every b in B_P is adj to every k in K_P, V\N[b] = {v*} for all b in B_P.
    inm = in_masks(nP, adjP)
    und = [adjP[u] | inm[u] for u in range(nP)]
    qks = []
    for i in range(b_cnt):
        qks.append((1, (1 << i) | adjP[i]))
    for k in range(b_cnt, nP):
        qks.append((0, (1 << k) | adjP[k]))
    for a in range(b_cnt, nP):
        for b in range(a + 1, nP):
            if not ((und[a] >> b) & 1):
                qks.append((0, (1 << a) | (1 << b) | adjP[a] | adjP[b]))
    m = len(qks)
    rows = nP + 2
    cols = m
    W = cols + rows
    T = [[0.0] * (W + 1) for _ in range(rows + 1)]
    C0 = [1.0 if ((qks[0][1] >> v) & 1) else 0.0 for v in range(nP)] + [1.0 - qks[0][0]]
    for r in range(nP + 1):
        T[r][W] = C0[r]
        T[r][cols - 1] = 1.0
        for j in range(1, m):
            cj = (1.0 if ((qks[j][1] >> r) & 1) else 0.0) if r < nP else (1.0 - qks[j][0])
            T[r][j - 1] = -(cj - C0[r])
        T[r][cols + r] = 1.0
    for j in range(1, m):
        T[nP + 1][j - 1] = 1.0
    T[nP + 1][cols + nP + 1] = 1.0
    T[nP + 1][W] = 1.0
    T[rows][cols - 1] = -1.0
    EPS = 1e-11
    for _ in range(800):
        ent = -1
        best = -EPS
        for c in range(W):
            if T[rows][c] < best:
                best = T[rows][c]
                ent = c
        if ent == -1: break
        lv = -1
        br = 1e30
        for r in range(rows):
            if T[r][ent] > EPS:
                ratio = T[r][W] / T[r][ent]
                if ratio < br - 1e-12:
                    br = ratio
                    lv = r
        if lv == -1: break
        piv = T[lv][ent]
        rlv = T[lv]
        for c in range(W + 1): rlv[c] /= piv
        for r in range(rows + 1):
            if r == lv: continue
            fac = T[r][ent]
            if abs(fac) > 1e-15:
                rr = T[r]
                for c in range(W + 1): rr[c] -= fac * rlv[c]
    dual = [T[rows][cols + r] for r in range(nP + 1)]
    return T[rows][W], dual

random.seed(7)
for b_cnt in [3, 4, 5]:
    tested = 0
    fails = 0
    min_t = 1.0
    best_fail = None
    for trial in range(4000):
        nP = b_cnt + random.randint(2, 5)
        adjP = [0] * nP
        # random tournament on 0..b_cnt-1
        for a in range(b_cnt):
            for b in range(a + 1, b_cnt):
                if random.random() < 0.5: adjP[a] |= (1 << b)
                else: adjP[b] |= (1 << a)
        # every k in b_cnt..nP-1 adj to every b in 0..b_cnt-1 (skew toward b->k to stress test!)
        p_bk = random.choice([0.5, 0.7, 0.8])
        for k in range(b_cnt, nP):
            for b in range(b_cnt):
                if random.random() < p_bk: adjP[b] |= (1 << k)
                else: adjP[k] |= (1 << b)
        # alpha<=2 on K_P: 2 cliques + cross edges
        k_verts = list(range(b_cnt, nP))
        mid = len(k_verts) // 2
        c1, c2 = k_verts[:mid], k_verts[mid:]
        for cl in (c1, c2):
            for i in range(len(cl)):
                for j in range(i + 1, len(cl)):
                    if random.random() < 0.5: adjP[cl[i]] |= (1 << cl[j])
                    else: adjP[cl[j]] |= (1 << cl[i])
        for a in c1:
            for b in c2:
                r = random.random()
                if r < 0.35: adjP[a] |= (1 << b)
                elif r < 0.70: adjP[b] |= (1 << a)
        # require every b in 0..b_cnt-1 has at least 1 in-neighbor in K_P
        inm = in_masks(nP, adjP)
        kp_mask = ((1 << nP) - 1) ^ ((1 << b_cnt) - 1)
        if any((inm[b] & kp_mask) == 0 for b in range(b_cnt)):
            continue
        tested += 1
        t, dual = solve_bp_lp(nP, b_cnt, adjP)
        if t < min_t:
            min_t = t
            best_fail = (nP, adjP, t, dual)
        if t < 0.5 - 1e-7:
            fails += 1
    print(f"b_cnt={b_cnt}: tested={tested}, fails={fails}, min_t={min_t:.6f}")
    if best_fail and best_fail[2] < 0.5 - 1e-7:
        nP, adjP, t, dual = best_fail
        print(f"  FAIL WITNESS: nP={nP}, t={t:.6f}, dual={[round(x,4) for x in dual]}, adjP={adjP}")
