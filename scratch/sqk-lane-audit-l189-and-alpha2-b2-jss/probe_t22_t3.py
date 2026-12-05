import random
from fractions import Fraction

# --- PART A: Target 2.2 ---
# Check if an ACTUAL alpha<=2, delta^->=2, SC, semicomplete-B, no-GID, no-GNID digraph D
# can have a one-way C_3 B_0 = {b0, b1, b2} <= B with V \ N[bi] = {v*} for ALL i in {0,1,2}!
def kings_and_U(n, adj):
    all_v = (1 << n) - 1
    U, K = [], []
    for u in range(n):
        r2 = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r2 |= adj[v]
            m ^= lsb
        uncov = all_v ^ r2
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U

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

def is_alpha_le_2(n, adj):
    inm = in_masks(n, adj)
    und = [adj[u] | inm[u] for u in range(n)]
    all_v = (1 << n) - 1
    for a in range(n):
        non_a = all_v ^ und[a] ^ (1 << a)
        m = non_a >> (a + 1)
        while m:
            lsb = m & -m
            b = a + 1 + lsb.bit_length() - 1
            non_ab = non_a & (all_v ^ und[b] ^ (1 << b))
            if non_ab >> (b + 1):
                return False
            m ^= lsb
    return True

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
                return (z, u)
    return None

def has_gnid(n, adj):
    inm = in_masks(n, adj)
    und = [adj[u] | inm[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and not ((und[u] >> v) & 1):
                if (inm[u] & ~inm[v]) == 0 and (und[v] & ~und[u]) == 0:
                    return (u, v)
    return None

# Search for n=7..10 digraph where 0->1->2->0 is one-way C_3 in B, v*=3 is non-adj to {0,1,2} and adj to 4..n-1,
# and every k in 4..n-1 is adj to {0,1,2}.
random.seed(123)
c3_vstar_witness = None
for trial in range(100000):
    n = random.randint(7, 10)
    adj = [0] * n
    # 0->1->2->0
    adj[0] |= (1 << 1)
    adj[1] |= (1 << 2)
    adj[2] |= (1 << 0)
    # 3 is v*, non-adj to 0,1,2. For alpha<=2, 4..n-1 must be a clique (semicomplete)!
    #Wait: 3 is non-adj to 0,1,2, and 0,1,2 is a clique, so no indep triple involving {3, bi, bj}.
    # Any x,y in 4..n-1 can be non-adj as long as x or y is adj to 3! Since 0,1,2 are adj to all 4..n-1,
    # if 3 is adj to all 4..n-1, then 4..n-1 just needs alpha(D[4..n-1])<=2!
    for x in range(4, n):
        # edge between 3 and x
        r = random.random()
        if r < 0.45: adj[3] |= (1 << x)
        elif r < 0.90: adj[x] |= (1 << 3)
        else: adj[3] |= (1 << x); adj[x] |= (1 << 3)
        # edges between {0,1,2} and x
        for b in range(3):
            r = random.random()
            if r < 0.48: adj[b] |= (1 << x)
            elif r < 0.96: adj[x] |= (1 << b)
            else: adj[b] |= (1 << x); adj[x] |= (1 << b)
    for x in range(4, n):
        for y in range(x + 1, n):
            r = random.random()
            if r < 0.48: adj[x] |= (1 << y)
            elif r < 0.96: adj[y] |= (1 << x)
            else: adj[x] |= (1 << y); adj[y] |= (1 << x)
    inm = in_masks(n, adj)
    if min(x.bit_count() for x in inm) < 2:
        continue
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if U[v] != 0]
    if B != [0, 1, 2]:
        continue
    if not is_sc(n, adj):
        continue
    if has_gid(n, adj) or has_gnid(n, adj):
        continue
    c3_vstar_witness = (n, adj, K, U)
    break

if c3_vstar_witness:
    n, adj, K, U = c3_vstar_witness
    print(f"[T2.2 WITNESS] Found n={n} SC, alpha<=2, delta^->=2, no-GID, no-GNID, B=[0,1,2] one-way C_3, V\\N[bi]={{3}} for all i!")
    for b in range(3):
        u_list = [v for v in range(n) if (U[b] >> v) & 1]
        print(f"  b={b}: U(b)={u_list}, N^+(b)={[v for v in range(n) if (adj[b]>>v)&1]}")
else:
    print("[T2.2] No witness found in 100k trials")

# Also test the PURE ALGEBRAIC question for Target 2.2:
# Suppose B_P = {0,1,2} (one-way C_3), M = {v*} (weight wM), K_P = {3..k-1} (tournament/semicomplete or alpha<=2),
# and V\N[bi] = {v*} for i=0,1,2.
# Can there exist weights w>=0 on P = B_P U K_P and wM > 0 such that:
#  - for all I indep in K_P: w(N+[I] cap P) < (w(P) - wM) / 2
#  - for all i in {0,1,2}: w(N+[i] cap P) < (w(P) + wM) / 2   (assuming v* has no arcs into P!)
# Wait: what if we test if ANY digraph on P = {0,1,2} U K_P (with 0->1->2->0 and every k in K_P adj to 0,1,2)
# admits such weights w, wM?!
# Notice that's an LP! Maximize eps s.t. w(P)=1, wM >= 0,
#   w(N+[I] cap P) <= (1 - wM)/2 - eps for all I indep in K_P,
#   w(N+[i] cap P) <= (1 + wM)/2 - eps for i=0,1,2!
def solve_c3_farkas_lp(nP, adjP):
    # P = 0..nP-1, B_P = {0,1,2}, K_P = 3..nP-1
    # Check if there exists w_0..w_{nP-1} >= 0, wM >= 0, sum w_i = 1, s.t.
    #   for all I indep in K_P: sum_{v in N+[I]} w_v + 0.5*wM < 0.5
    #   for i in 0,1,2: sum_{v in N+[i]} w_v - 0.5*wM < 0.5
    # Equivalently, by duality, NO such (w, wM) exists iff there is a probability dist over
    # {I indep in K_P} U {{0}, {1}, {2}} (wait: with total weight on {0,1,2} <= 1/2!)
    # such that every v in P is covered with prob >= 1/2!
    # WHOA!! CHECK THAT DUALITY!!
    # Dual of (exists w>=0, wM>=0, sum w=1, A w + c wM < 1/2):
    # Exists p >= 0, sum p = 1, s.t.:
    #   for each v in P: sum_j p_j 1[v in N+[Q_j]] >= 1/2
    #   AND sum_j p_j c_j >= 0  (where c_j = +1/2 for I in K_P, c_j = -1/2 for i in {0,1,2})
    #   i.e., sum_{i in {0,1,2}} p_i <= 1/2 !!
    # WAIT A SECOND!! THAT'S LITERALLY:
    #   Pr[v in N+[Q]] >= 1/2 for all v in P, AND Pr[Q in {0,1,2}] <= 1/2 (i.e. Pr[v* in Q] <= 1/2)!!
    inm = in_masks(nP, adjP)
    und = [adjP[u] | inm[u] for u in range(nP)]
    qks = []
    # i in 0,1,2 (these have v* in Q, so cost = 1)
    for i in range(3):
        qks.append((1, (1 << i) | adjP[i]))
    # indep sets in K_P = 3..nP-1 (cost = 0)
    for k in range(3, nP):
        qks.append((0, (1 << k) | adjP[k]))
    for a in range(3, nP):
        for b in range(a + 1, nP):
            if not ((und[a] >> b) & 1):
                qks.append((0, (1 << a) | (1 << b) | adjP[a] | adjP[b]))
    # Maximize t s.t. sum p_j = 1, p_j >= 0,
    #   for each v in 0..nP-1: sum_j p_j 1[v in N+[Q_j]] >= t
    #   AND sum_j p_j (1 - cost_j) >= t   (i.e. Pr[v* not in Q] >= t)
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
    return T[rows][W]

# Test 2000 random P = {0,1,2} (one-way C3) U K_P (tournament or alpha<=2) where all k in K_P are adj to 0,1,2!
min_t = 1.0
fails = 0
best_fail = None
for trial in range(3000):
    nP = random.randint(4, 9)
    adjP = [0] * nP
    adjP[0] |= (1 << 1)
    adjP[1] |= (1 << 2)
    adjP[2] |= (1 << 0)
    # every k in 3..nP-1 adj to 0,1,2
    for k in range(3, nP):
        for b in range(3):
            if random.random() < 0.5: adjP[b] |= (1 << k)
            else: adjP[k] |= (1 << b)
    # K_P tournament (or alpha<=2)
    for a in range(3, nP):
        for b in range(a + 1, nP):
            if random.random() < 0.5: adjP[a] |= (1 << b)
            else: adjP[b] |= (1 << a)
    t = solve_c3_farkas_lp(nP, adjP)
    if t < min_t:
        min_t = t
        best_fail = (nP, adjP, t)
    if t < 0.5 - 1e-7:
        fails += 1

print(f"\n[T2.2 PURE ALGEBRAIC C_3 OBSTRUCTION TEST] 3000 random P=C_3 U K_P (all adj to C_3):")
print(f"  Fails (t < 1/2): {fails} / 3000, min t = {min_t:.6f}")
if best_fail and best_fail[2] < 0.5 - 1e-7:
    nP, adjP, t = best_fail
    print(f"  OBSTRUCTION WITNESS FOUND! nP={nP}, t={t:.6f}, adjP={adjP}")
