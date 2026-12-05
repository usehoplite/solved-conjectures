import random
from fractions import Fraction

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

# --- PART 1: Pure algebraic C_3 obstruction WITH in-neighbors in K_P for every b_i ---
def solve_c3_lp(nP, adjP):
    inm = in_masks(nP, adjP)
    und = [adjP[u] | inm[u] for u in range(nP)]
    qks = []
    for i in range(3):
        qks.append((1, (1 << i) | adjP[i]))
    for k in range(3, nP):
        qks.append((0, (1 << k) | adjP[k]))
    for a in range(3, nP):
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
    for _ in range(500):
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
    # Also extract dual weights from row `rows` at slack cols `cols .. cols + nP`!
    dual = [T[rows][cols + r] for r in range(nP + 1)]
    return T[rows][W], dual

random.seed(99)
min_t_strict = 1.0
strict_fail = None
strict_fails = 0
for trial in range(5000):
    nP = random.randint(6, 9)
    adjP = [0] * nP
    adjP[0] |= (1 << 1)
    adjP[1] |= (1 << 2)
    adjP[2] |= (1 << 0)
    for k in range(3, nP):
        for b in range(3):
            if random.random() < 0.5: adjP[b] |= (1 << k)
            else: adjP[k] |= (1 << b)
    for a in range(3, nP):
        for b in range(a + 1, nP):
            if random.random() < 0.5: adjP[a] |= (1 << b)
            else: adjP[b] |= (1 << a)
    # Require EVERY b in {0,1,2} has at least 1 in-neighbor in K_P = 3..nP-1
    inm = in_masks(nP, adjP)
    kp_mask = ((1 << nP) - 1) ^ 7
    if any((inm[b] & kp_mask) == 0 for b in range(3)):
        continue
    t, dual = solve_c3_lp(nP, adjP)
    if t < 0.5 - 1e-7:
        strict_fails += 1
        if t < min_t_strict:
            min_t_strict = t
            strict_fail = (nP, adjP, t, dual)

print(f"[T2.2 STRICT C_3 OBSTRUCTION (every b_i has in-neighbor in K_P)]")
print(f"  Fails: {strict_fails}, min t = {min_t_strict:.6f}")
if strict_fail:
    nP, adjP, t, dual = strict_fail
    print(f"  nP={nP}, t={t:.6f}")
    print(f"  dual w(0..nP-1), wM = {[round(x, 4) for x in dual]}")
    print(f"  adjP = {adjP}")

# --- PART 2: Target 3 ---
# Implement exact detectors for GID, GNID, Thm C, Thm C-Swap, U**_peel on Delta^- <= 3 SC digraphs!
def is_sc(n, adj):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                m ^= lsb
        if vis != (1 << n) - 1:
            return False
    return True

def has_gid(n, adj):
    inm = in_masks(n, adj)
    for z in range(n):
        for u in range(n):
            if z != u and ((adj[z] >> u) & 1) and (inm[z] & ~inm[u]) == 0:
                return True
    return False

def has_gnid(n, adj):
    inm = in_masks(n, adj)
    und = [adj[u] | inm[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and not ((und[u] >> v) & 1):
                if (inm[u] & ~inm[v]) == 0 and (und[v] & ~und[u]) == 0:
                    return True
    return False

def peel_sets(n, adj, u):
    all_v = (1 << n) - 1
    inm = in_masks(n, adj)
    Hu = all_v ^ ((1 << u) | adj[u])
    Ru = inm[u] & Hu
    # S0 = sources of Hu
    S0 = 0
    m = Hu
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if (inm[v] & Hu) == 0:
            S0 |= lsb
        m ^= lsb
    # N^+_{Hu}(S0)
    N_S0 = 0
    m = S0
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        N_S0 |= (adj[v] & Hu)
        m ^= lsb
    Hp = Hu ^ S0
    # S1 = sources of Hp = Hu - S0
    S1 = 0
    m = Hp
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if (inm[v] & Hp) == 0:
            S1 |= lsb
        m ^= lsb
    N_S1 = 0
    m = S1
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        N_S1 |= (adj[v] & Hp)
        m ^= lsb
    return Hu, Ru, S0, N_S0, Hp, S1, N_S1

def reach2_mask(n, adj, S):
    r1 = S
    m = S
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        r1 |= adj[v]
        m ^= lsb
    r2 = r1
    m = r1
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        r2 |= adj[v]
        m ^= lsb
    return r2

def has_thm_c(n, adj):
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if Ru != 0 and (Ru & S0) != 0 and (Ru & ~(S0 | N_S1)) == 0:
            return True
    return False

def has_thm_c_swap(n, adj):
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if Ru != 0 and (Ru & ~N_S0) == 0 and (Ru & S1) != 0:
            r2 = reach2_mask(n, adj, S1)
            if (S0 & ~r2) == 0:
                return True
    return False

def has_u_star_star_peel_not_indep(n, adj):
    # U**_peel: u such that Ru <= N_S0 cap N_S1 (or Ru == 0, which doesn't happen in SC unless digon all)
    # Actually U**_peel is an independent set in any minimal CE, so if U**_peel has an arc, it reduces!
    Uss = []
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if (Ru & ~(N_S0 & N_S1)) == 0:
            Uss.append(u)
    for i in range(len(Uss)):
        for j in range(i + 1, len(Uss)):
            a, b = Uss[i], Uss[j]
            if ((adj[a] >> b) & 1) or ((adj[b] >> a) & 1):
                return True
    return False

# Sample random Delta^- <= 3 SC digraphs on n = 6, 7 and inspect escapers!
for n in [6, 7]:
    sc_cnt = 0
    esc_cnt = 0
    escapers = []
    for trial in range(40000):
        adj = [0] * n
        # Give each vertex random in-degree 1..3
        for v in range(n):
            d = random.randint(1, min(3, n - 1))
            ins = random.sample([x for x in range(n) if x != v], d)
            for x in ins:
                adj[x] |= (1 << v)
        if not is_sc(n, adj):
            continue
        sc_cnt += 1
        if has_gid(n, adj) or has_gnid(n, adj) or has_thm_c(n, adj) or has_thm_c_swap(n, adj) or has_u_star_star_peel_not_indep(n, adj):
            continue
        esc_cnt += 1
        if len(escapers) < 5:
            escapers.append(adj)
    print(f"\n[T3 n={n} Delta^-<=3 SC] sc={sc_cnt}, escapers(GID+GNID+C+CSwap+U**)={esc_cnt} ({100.0*esc_cnt/max(1,sc_cnt):.2f}%)")
    for idx, adj in enumerate(escapers[:3]):
        inm = in_masks(n, adj)
        dins = [x.bit_count() for x in inm]
        douts = [x.bit_count() for x in adj]
        # Check peel_sets for u=0
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, 0)
        print(f"  esc {idx}: din={dins}, dout={douts}, u=0: |Hu|={Hu.bit_count()}, |Ru|={Ru.bit_count()}, |S0|={S0.bit_count()}, |S1|={S1.bit_count()}, Ru&S0={(Ru&S0).bit_count()}, Ru&S1={(Ru&S1).bit_count()}")
