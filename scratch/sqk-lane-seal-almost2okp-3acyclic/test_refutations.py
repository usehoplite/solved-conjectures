import sys
sys.path.append("scratch/sqk-lane-seal-almost2okp-3acyclic")
from audit_thm12 import two_set_2okp, is_qk, peel_sf, ok_acyclic

def eval_3perm_k3(n, adj, A):
    res = []
    for p in range(3):
        p0, p1, p2 = (p+1)%3, (p+2)%3, p
        K3 = ok_acyclic(n, adj, A[p2])
        NpK3 = set(K3)
        for u in K3: NpK3 |= adj[u]
        R = set(range(n)) - NpK3
        I_R, S_iso, R_sf = peel_sf(n, adj, R)
        Q1, Q2 = two_set_2okp(n, adj, R_sf, A[p0], A[p1])
        pb = 999
        for Q in (Q1, Q2):
            B = I_R | Q
            K, W = set(K3), set()
            while True:
                NpBW = set()
                for u in (B | W): NpBW |= adj[u]
                K_new = K - NpBW
                KBW = K_new | B | W
                r1 = set(KBW)
                for u in KBW: r1 |= adj[u]
                r2 = set(r1)
                for u in r1: r2 |= adj[u]
                W_new = W | (S_iso - r2)
                if K_new == K and W_new == W: break
                K, W = K_new, W_new
            QK = K | B | W
            assert is_qk(n, adj, QK)
            pb = min(pb, len(QK))
        res.append(pb)
    return res

# 1. Sink-free 3-colorable F3_sf(m): add u -> y_p for every u in U_p!
print("=== 1. SINK-FREE 3-colorable F3_sf(m) ===")
for m in [5, 6]:
    n = 12 + 3 * m
    adj = [set() for _ in range(n)]
    A = [set(), set(), set()]
    for p in range(3):
        xp, yp, ap, bp = p, 3+p, 6+p, 9+p
        A[p].add(xp); A[(p+1)%3].add(yp); A[(p+1)%3].add(ap); A[(p+2)%3].add(bp)
        adj[xp].add(yp)
        adj[ap].add(bp); adj[bp].add(ap)
        adj[ap].add(xp); adj[bp].add(xp)
        for j in range(m):
            u = 12 + p*m + j
            A[(p+2)%3].add(u)
            adj[yp].add(u)
            adj[u].add(yp) # makes it sink-free!
    # Check source-free, sink-free, 3-colorable (each A[p] independent!)
    assert all(any(v in adj[u] for u in range(n)) for v in range(n))
    assert all(len(adj[u]) > 0 for u in range(n))
    for p in range(3):
        assert all(not (adj[u] & A[p]) for u in A[p])
    res = eval_3perm_k3(n, adj, A)
    print(f"F3_sf({m}): n={n}, half={n//2}, 3-perm={res}, true QK {{3,4,5,6,7,8}} valid={is_qk(n, adj, {3,4,5,6,7,8})} (size 6)")

# 2. Oriented (0 digons!) 3-acyclic F3_ori(m): replace a_p <-> b_p with C3: a_p -> b_p -> c_p -> a_p
# with a_p -> x_p and c_p -> x_p (so Q1={a_p} and Q2={c_p} BOTH hit N^-(x_p)!)
print("=== 2. ORIENTED (0 digons) 3-acyclic F3_ori(m) ===")
for m in [5, 6, 7]:
    n = 15 + 3 * m
    adj = [set() for _ in range(n)]
    A = [set(), set(), set()]
    for p in range(3):
        xp, yp, ap, bp, cp = p, 3+p, 6+p, 9+p, 12+p
        A[p].add(xp)
        A[(p+1)%3].add(yp)
        A[(p+1)%3].add(ap); A[(p+1)%3].add(bp) # ap -> bp is acyclic!
        A[(p+2)%3].add(cp)
        adj[xp].add(yp)
        adj[ap].add(bp); adj[bp].add(cp); adj[cp].add(ap)
        adj[ap].add(xp); adj[cp].add(xp)
        for j in range(m):
            u = 15 + p*m + j
            A[(p+2)%3].add(u)
            adj[yp].add(u)
    # Check oriented (0 digons), source-free, 3-acyclic!
    for u in range(n):
        for v in adj[u]:
            assert u not in adj[v], f"digon ({u},{v})"
    assert all(any(v in adj[u] for u in range(n)) for v in range(n))
    for p in range(3):
        assert ok_acyclic(n, adj, A[p]) is not None
    res = eval_3perm_k3(n, adj, A)
    print(f"F3_ori({m}): n={n}, half={n//2}, 3-perm={res}, true QK {{3,4,5,6,7,8}} valid={is_qk(n, adj, {3,4,5,6,7,8})} (size 6)")
