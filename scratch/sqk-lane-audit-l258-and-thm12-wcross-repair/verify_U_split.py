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

def build_U_split(p, extra_snew=1):
    # 0: v
    # 1: 1a (cross hub: 0 -> 1a -> w_j, 1a -> 3)
    # 2: 1b (S0 hub: 0 -> 1b -> 2_j, 4_j -> 1b, 3 -> 1b)
    # 3 .. p+2: S_0 = 2_0 .. 2_{p-1}
    # p+3: 3 (out-neighbor of all 2_j)
    # p+4 .. 2p+3+extra_snew: S_new = 4_0 .. 4_{p-1+extra_snew}
    # next p: W_cross = w_0 .. w_{p-1}
    # last 4: R = r0, r1, r2, r3 (C_4, NO in-arcs from outside R)
    v, y_a, y_b = 0, 1, 2
    s0_start = 3
    u3 = p + 3
    snew_start = p + 4
    snew_size = p + extra_snew
    w_start = snew_start + snew_size
    r_start = w_start + p
    n = r_start + 4

    adj = [set() for _ in range(n)]
    adj[v].add(y_a)
    adj[v].add(y_b)
    adj[y_a].add(u3)  # f(1a) >= |S_new|
    adj[y_b].add(u3)  # f(1b) >= |S_new|
    adj[u3].add(y_b)  # f(3) >= |S_0|

    for j in range(p):
        s = s0_start + j
        adj[y_b].add(s)
        adj[s].add(u3)
        w = w_start + j
        adj[y_a].add(w)
        adj[snew_start + j].add(w)
        adj[w].add(v)
        adj[w].add(u3)
    for j in range(snew_size):
        adj[u3].add(snew_start + j)
        adj[snew_start + j].add(y_b)
    r0, r1, r2, r3 = r_start, r_start + 1, r_start + 2, r_start + 3
    adj[r0].add(r1); adj[r1].add(r2); adj[r2].add(r3); adj[r3].add(r0)
    for r in (r0, r1, r2, r3):
        adj[r].add(v)
        adj[r].add(u3)
    return n, adj, (s0_start, u3, snew_start, snew_size, w_start, r_start)

for p in [6, 7]:
    for extra in [1, 2]:
        n, adj, meta = build_U_split(p, extra_snew=extra)
        s0_start, u3, snew_start, snew_size, w_start, r_start = meta
        radj = in_adj(n, adj)
        fvals = [compute_ASU(n, adj, radj, u)[3] for u in range(n)]
        min_f = min(fvals)
        if fvals[0] == min_f and 2 * (2 * p + 2) > n:
            print(f"\n=== FOUND U_split(p={p}, extra={extra}, n={n}) ===")
            print(f"SF={all(len(radj[u])>0 for u in range(n))}, sink_free={all(len(adj[u])>0 for u in range(n))}")
            print(f"min_f={min_f}, f(0)={fvals[0]}, f(1a)={fvals[1]}, f(1b)={fvals[2]}, f(2_0)={fvals[s0_start]}, f(3)={fvals[u3]}, f(4_0)={fvals[snew_start]}, f(w_0)={fvals[w_start]}, f(R)={[fvals[r_start+i] for i in range(4)]}")
            Av, Sv, Uv, fv = compute_ASU(n, adj, radj, 0)
            As1, Ss1, Us1, fs1 = compute_ASU(n, adj, radj, s0_start)
            S_both = Sv & Ss1
            S_new = Ss1 - (Av | Sv)
            print(f"|S_0|={len(Sv)}, |U_0|={len(Uv)}, |S_both|={len(S_both)}, |S_new|={len(S_new)}, |U_s1|={len(Us1)}")
            C = Sv
            B_keep = Av | As1 | C | set().union(*(adj[u] for u in C))
            B_del = B_keep | S_new
            for name, B in [("delete_Snew", B_del), ("keep_Snew", B_keep)]:
                I, J, W, R = nif_peel(n, adj, B)
                QR = {r_start, r_start + 2}
                Q_base = C | I | QR
                cov = two_covered(n, adj, Q_base)
                W_bad = {w for w in W if w not in cov}
                Q = Q_base | W_bad
                print(f"  {name}: |Q|={len(Q)}, 2|Q|-n={2*len(Q)-n}, ok={is_indep_qk(n,adj,Q)}, |I|={len(I)}, |W_bad|={len(W_bad)}, R={sorted(R)}")
            # Verify NO vertex outside {0, 1a, 3, 4_j, w_j} can 2-cover w_j!
            # Wait: 0 is forbidden by R -> 0; 1b is forbidden by 1b -> S_0; 3 is forbidden by S_0 -> 3!
            # WHAT ABOUT 1a?! Can 1a be in Q?!
            # CHECK!! 1a -> 3 (ok), 1a -> w_j (ok), 0 -> 1a (0 not in Q!).
            # Is 1a adjacent to S_0?! NO!!
            # OOPS! Check if 1a can be in Q!
            print(f"  WAIT: is 1a adjacent to S_0? {bool((adj[1] | radj[1]) & Sv)}")
            # If we add 1a -> 2_0 (just ONE vertex of S_0!), does it break ANYTHING?
            # N^-(2_0) = {1a, 1b} subset A_0 -> STILL in S_0!
            # And 1a -> 2_0 FORBIDS 1a from ANY QK containing S_0!
            # Check f(4_j) if 1a -> 2_0: 2_0 would NOT be in S_{4_j} (only p-1 vertices in S_{4_j})!
            # Easy: add 1 extra vertex to S_0? No, just check!
            break
