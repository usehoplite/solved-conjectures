import random
from itertools import combinations

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj

def compute_ASU(n, adj, radj, u):
    A = {u} | adj[u]
    S = {x for x in range(n) if x not in A and radj[x].issubset(A)}
    U = {x for x in range(n) if x not in (A | S) and radj[x].issubset(A | S)}
    return A, S, U, len(S) - len(U)

def is_indep_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        if adj[u] & Q:
            return False
    cov1 = set(Q)
    for u in Q:
        cov1 |= adj[u]
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= adj[u]
    return len(cov2) == n

def two_covered(n, adj, S):
    c1 = set(S)
    for u in S:
        c1 |= adj[u]
    c2 = set(c1)
    for u in c1:
        c2 |= adj[u]
    return c2

def nif_peel(n, adj, B):
    rem = set(range(n)) - set(B)
    I, J, W = set(), set(), set()
    while True:
        in_deg = {u: 0 for u in rem}
        for u in rem:
            for v in adj[u]:
                if v in rem:
                    in_deg[v] += 1
        srcs = [u for u in rem if in_deg[u] == 0]
        if not srcs:
            break
        non_iso = [u for u in srcs if any(v in rem for v in adj[u])]
        if non_iso:
            w = min(non_iso)
            I.add(w)
            out_w = {v for v in adj[w] if v in rem}
            J |= out_w
            rem -= ({w} | out_w)
        else:
            for w in srcs:
                W.add(w)
                rem.remove(w)
            break
    return I, J, W, rem

def find_worst_small_qk_sub(n, adj, radj, R, v):
    """Find a small QK of D[R] (|Q|<=|R|//2), adversarially preferring largest |Q| and hitting N^-(v)."""
    R = sorted(R)
    m = len(R)
    if m == 0:
        return set()
    idx = {u: i for i, u in enumerate(R)}
    sub_adj = [set() for _ in range(m)]
    for i, u in enumerate(R):
        for w in adj[u]:
            if w in idx:
                sub_adj[i].add(idx[w])
    best = None
    best_score = (-1, -1)
    if m <= 12:
        for sz in range(m // 2, 0, -1):
            for comb in combinations(range(m), sz):
                if is_indep_qk(m, sub_adj, comb):
                    Q = {R[i] for i in comb}
                    hits = 1 if (Q & radj[v]) else 0
                    score = (sz, hits)
                    if score > best_score:
                        best_score = score
                        best = Q
                        if hits == 1 and sz == m // 2:
                            return best
        return best
    return None

# Constructive test: Can we build a sink-free SF digraph with:
# - v = 0, d^+(0) = 1 (0 -> 1), S_0 = {2_0, ..., 2_{p-1}}, U_0 = empty (by having R -> 3!)
# Wait: if R -> 3, then 3 is NOT in U_0, so f(0) = p!
# Let's test!
# Vertices:
# 0: v
# 1: y
# 2..p+1: S_0 = {2_0..2_{p-1}}, with 1 -> 2_j -> 3
# p+2: 3 (out-neighbor of all 2_j)
# p+3..2p+2: S_new = {4_0..4_{p-1}}, with 3 -> 4_j
# 2p+3..3p+2: W_cross = {w_0..w_{p-1}}, with 1 -> w_j, 4_j -> w_j, w_j -> 0
# 3p+3..3p+5: R = {r0, r1, r2} (3-cycle), with r0,r1,r2 -> 0, and r0 -> 3 (so 3 not in U_0 and not in S_1!)
# Wait: if r0 -> 3, is 4_j still in S_{2_0}? YES! Because N^-(4_j) = {3} subset A_{2_0} = {2_0, 3}!
# Wait: what about f(r0), f(r1), f(r2)? Let's check!

def make_Mk(p, extra_arcs=()):
    n = 3 * p + 6
    adj = [set() for _ in range(n)]
    adj[0].add(1)
    for j in range(p):
        adj[1].add(2 + j)
        adj[2 + j].add(p + 2)
        adj[p + 2].add(p + 3 + j)
        w = 2 * p + 3 + j
        adj[1].add(w)
        adj[p + 3 + j].add(w)
        adj[w].add(0)
    r0, r1, r2 = 3 * p + 3, 3 * p + 4, 3 * p + 5
    adj[r0].add(r1); adj[r1].add(r2); adj[r2].add(r0)
    for r in (r0, r1, r2):
        adj[r].add(0)
    for u, w in extra_arcs:
        adj[u].add(w)
    return n, adj

for p in [2, 3, 4]:
    r0, r1, r2 = 3 * p + 3, 3 * p + 4, 3 * p + 5
    # Add r0 -> 3 so 3 not in S_1 and 3 not in U_0
    # Wait: also w_j -> 0 makes S_{w_j} = {1}, U_{w_j} = {2_0..2_{p-1}, w_...}!
    # To stop 1 from being in S_{w_j}, add r1 -> 1! (Does r1 -> 1 break S_0? No, 1 in A_0! Does it break anything? No!)
    # To stop 0 from being in S_x, 0 already has in-neighbors r0,r1,r2,w_j!
    extra = [(r0, p + 2), (r1, 1), (r2, 1)]
    n, adj = make_Mk(p, extra)
    radj = in_adj(n, adj)
    fvals = [compute_ASU(n, adj, radj, u)[3] for u in range(n)]
    print(f"\n=== M_{p} (n={n}) ===")
    print(f"min f = {min(fvals)}, f(0)={fvals[0]}, f(2_0)={fvals[2]}, fvals[:8]={fvals[:8]}, f(R)={fvals[-3:]}")
    # Check ALL vertices with f < f(0)
    lower = [(u, fvals[u]) for u in range(n) if fvals[u] < fvals[0]]
    print(f"vertices with f < f(0): {lower}")

# WAIT A SECOND! In M_p, f(r0) or f(w_j) or f(1) or f(4_j) might be 0 while f(0) = p!
# Let's check what makes f(0) a GLOBAL minimizer AND still breaks keep_Snew / selective_Snew!
# Wait: if f(u) = 0 for some u (because S_u = empty!), then min f <= 0!
# AND remember: for keep_Snew (Lift 2, seed S_v), we proved:
#   2|Q_2'| - n <= f(v) - d^+(v) + 1!
# WAIT A SECOND!!
# IF min_u f(u) <= 0, THEN AT ANY GLOBAL MINIMIZER v OF f:
#   f(v) <= 0  ==>  2|Q_2'| - n <= 0 - d^+(v) + 1 = 1 - d^+(v) <= 0  ==>  2|Q_2'| <= n!!
# HOLD EVERYTHING!! STOP!! READ THAT AGAIN!!
print("\nCheck: if f(v) <= d^+(v) - 1, then Seed-S_v lift ALREADY gives 2|Q_2'| <= n!")
print("So to break Seed-S_v lift at a GLOBAL minimizer v of f, we MUST have f(u) >= d^+(v) >= 1 for EVERY non-sink u!")

# Let's check: CAN a sink-free SF digraph have f(u) >= 1 for EVERY u?
# We know C_3 has f(u) = 1 for every u!
# What about a sink-free SF digraph with f(u) >= 2 for EVERY u?
# Let's search!
rng = random.Random(123)
max_min_f = -999
best_g = None
for n in range(3, 15):
    for trial in range(500):
        adj = [set() for _ in range(n)]
        for i in range(n):
            adj[i].add((i + 1) % n)
        p = rng.uniform(0.05, 0.4)
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u].add(v)
        radj = in_adj(n, adj)
        mf = min(compute_ASU(n, adj, radj, u)[3] for u in range(n))
        if mf > max_min_f:
            max_min_f = mf
            best_g = (n, [sorted(a) for a in adj])
print(f"Max over 6000 random sink-free SF digraphs of min_u f(u): {max_min_f}, example n={best_g[0]}")
