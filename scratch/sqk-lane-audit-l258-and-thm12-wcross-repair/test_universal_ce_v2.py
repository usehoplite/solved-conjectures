from collections import deque

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj

def is_sc(n, adj):
    for s in range(n):
        vis = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v); q.append(v)
        if len(vis) != n: return False
    return True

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

def build_universal_ce(p):
    # Indices:
    # 0: v
    # 1: y
    # 2 .. p+1: S_0 = 2_0 .. 2_{p-1}
    # p+2: 3
    # p+3 .. 2p+3: S_new = 4_0 .. 4_p (size p+1!)
    # 2p+4 .. 3p+3: W_cross = w_0 .. w_{p-1} (size p)
    # 3p+4 .. 3p+7: R = r0, r1, r2, r3 (C_4)
    n = 3 * p + 8
    adj = [set() for _ in range(n)]
    adj[0].add(1)
    for j in range(p):
        adj[1].add(2 + j)
        adj[2 + j].add(p + 2)
        adj[p + 2].add(p + 3 + j)
        w = 2 * p + 4 + j
        adj[1].add(w)
        adj[p + 3 + j].add(w)
        adj[w].add(0)
        adj[w].add(p + 2)
        adj[p + 3 + j].add(1)
    # Extra vertex 4_p = 2p+3:
    adj[p + 2].add(2 * p + 3)
    adj[2 * p + 3].add(1)
    r0, r1, r2, r3 = 3 * p + 4, 3 * p + 5, 3 * p + 6, 3 * p + 7
    adj[r0].add(r1); adj[r1].add(r2); adj[r2].add(r3); adj[r3].add(r0)
    for r in (r0, r1, r2, r3):
        adj[r].add(0)
        adj[r].add(p + 2)
        adj[1].add(r)
    adj[1].add(p + 2)
    adj[p + 2].add(1)
    return n, adj

for p in [5, 6]:
    n, adj = build_universal_ce(p)
    radj = in_adj(n, adj)
    print(f"\n=== Universal Repair CE U_{p} (n={n}) ===")
    print(f"SF={all(len(radj[u])>0 for u in range(n))}, sink_free={all(len(adj[u])>0 for u in range(n))}, SC={is_sc(n,adj)}")
    fvals = [compute_ASU(n, adj, radj, u)[3] for u in range(n)]
    min_f = min(fvals)
    print(f"min_f={min_f}, f(0)={fvals[0]}, f(2_0)={fvals[2]}, IS 0 A GLOBAL MINIMIZER? {fvals[0] == min_f}")
    print(f"min_u(f(u) - d^+(u)) = {min(fvals[u] - len(adj[u]) for u in range(n))}")
    Av, Sv, Uv, fv = compute_ASU(n, adj, radj, 0)
    As1, Ss1, Us1, fs1 = compute_ASU(n, adj, radj, 2)
    S_both = Sv & Ss1
    S_new = Ss1 - (Av | Sv)
    C = Sv
    B_keep = Av | As1 | C | set().union(*(adj[u] for u in C))
    B_del = B_keep | S_new
    for name, B in [("delete_Snew", B_del), ("keep_Snew", B_keep)]:
        I, J, W, R = nif_peel(n, adj, B)
        QR = {3 * p + 4, 3 * p + 6} # {r0, r2} small QK of C_4
        Q_base = C | I | QR
        cov = two_covered(n, adj, Q_base)
        W_bad = {w for w in W if w not in cov}
        Q = Q_base | W_bad
        ok = is_indep_qk(n, adj, Q)
        print(f"  {name}: |Q|={len(Q)}, 2|Q|-n={2*len(Q)-n}, ok={ok}, |I|={len(I)}, |W_bad|={len(W_bad)}, R={sorted(R)}")
    # Also verify: what is the MINIMUM size of ANY independent QK of U_p containing S_0?
    # Notice: R = {r0,r1,r2,r3} has NO in-arcs from outside R except from 1.
    # Since S_0 subset Q and 1 -> S_0, 1 is NOT in Q!
    # And 0 -> 1 -> R, so if 0 is NOT in Q, then R is at dist >= 3 from S_0, 4_j, w_j!
    # Wait: what if 0 IS in Q?!
    # If 0 IS in Q, then 0 -> 1 -> R 2-COVERS R!! So we wouldn't need Q cap R != empty!
    # CHECK: is {0} U S_0 a QK? Let's check!
    print(f"  Check Q = {{0}} U S_0 U {{4_0}}: is_indep_qk = {is_indep_qk(n, adj, {0} | Sv | {p+3})}")
    print(f"  Check Q = {{0}} U S_0: is_indep_qk = {is_indep_qk(n, adj, {0} | Sv)}")
