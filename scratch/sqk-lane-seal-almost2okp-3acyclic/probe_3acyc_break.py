import sys
sys.path.append("scratch/sqk-lane-seal-almost2okp-3acyclic")
from audit_thm12 import two_set_2okp, is_qk, peel_sf, ok_acyclic

# Test 3-fold symmetric sink-rich 3-acyclic digraph against 3-perm Iterative K3-Peeling!
# Idea: 3 copies of a core C_p (p=0,1,2) + x_p in A_p, y_p in A_{p+1}, U_p (size m) in A_{p+2}
# where x_p -> y_p -> U_p, AND in R_p = D - N^+[K_p], BOTH B1 and B2 hit N^-(x_p)!
# Wait: U_p is in A_{p+2}, so for permutation p, U_p is in S_iso(R_p) (if U_p are sinks),
# AND for permutation (p+2)%3, U_p is in K_{p+2} (sinks with d^+=0, so |K_{p+2}| >= m while |N^+(K_{p+2})| is small!!)!
# LET'S TEST THIS!
def test_3sym(m):
    # Vertices:
    # For each p in {0,1,2}:
    #   c_{p,0}, c_{p,1} (2-cycle: c_{p,0} <-> c_{p,1}, with c_{p,0} in A_p, c_{p,1} in A_{p+1})
    #   Wait: make a single 3-fold symmetric core on 6 vertices:
    #   0,1,2 in A0,A1,A2 respectively (say x_p = p)
    #   3,4,5 in A1,A2,A0 respectively (say y_p = 3+p, with x_p -> y_p)
    #   6..6+3m-1: U_p = {6+p*m .. 6+(p+1)*m-1} in A_{(p+2)%3}, with y_p -> U_p!
    #   Also add arcs from core to x_p so x_p is hit by BOTH Q1, Q2!
    #   To make x_p hit by BOTH Q1, Q2, add a small C2 for each p: a_p <-> b_p with a_p -> x_p, b_p -> x_p!
    #   Put a_p in A_{(p+1)%3}, b_p in A_{(p+2)%3}!
    n = 12 + 3 * m
    adj = [set() for _ in range(n)]
    A = [set(), set(), set()]
    for p in range(3):
        xp = p
        yp = 3 + p
        ap = 6 + p
        bp = 9 + p
        A[p].add(xp)
        A[(p+1)%3].add(yp)
        A[(p+1)%3].add(ap)
        A[(p+2)%3].add(bp)
        adj[xp].add(yp)
        adj[ap].add(bp); adj[bp].add(ap)
        adj[ap].add(xp); adj[bp].add(xp)
        # make yp not a source if needed (xp -> yp already!)
        for j in range(m):
            u = 12 + p * m + j
            A[(p+2)%3].add(u)
            adj[yp].add(u)
    # Check A[0], A[1], A[2] are acyclic!
    for p in range(3):
        assert ok_acyclic(n, adj, A[p]) is not None
    # Check source-free!
    has_in = set()
    for u in range(n): has_in |= adj[u]
    assert len(has_in) == n

    # Run 3-perm Iterative K3-Peeling!
    best = 999
    res_per_perm = []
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
            K = set(K3)
            W = set()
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
                if K_new == K and W_new == W:
                    break
                K, W = K_new, W_new
            QK = K | B | W
            assert is_qk(n, adj, QK)
            pb = min(pb, len(QK))
        res_per_perm.append(pb)
        best = min(best, pb)
    print(f"m={m}, n={n}, half={n//2}, 3-perm sizes={res_per_perm}, best={best}")

for m in [2, 3, 5, 8]:
    test_3sym(m)
