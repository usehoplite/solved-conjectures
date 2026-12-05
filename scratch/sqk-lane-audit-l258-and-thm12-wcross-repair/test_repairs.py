from collections import deque

def make_Gp(p):
    """
    Construct G_p of order n = 3p + 3:
    0 -> 1
    1 -> 2_j (j=0..p-1)
    2_j -> 3 (j=0..p-1)
    3 -> 4_j (j=0..p-1)
    4_0 -> 5 -> 0
    For j=1..p-1: 1 -> w_j, 4_j -> w_j, w_j -> 0
    """
    # Indices:
    # 0: v
    # 1: y
    # 2 .. p+1: 2_0 .. 2_{p-1}
    # p+2: 3
    # p+3 .. 2p+2: 4_0 .. 4_{p-1}
    # 2p+3: 5
    # 2p+4 .. 3p+2: w_1 .. w_{p-1}
    n = 3 * p + 3
    adj = [set() for _ in range(n)]
    adj[0].add(1)
    for j in range(p):
        adj[1].add(2 + j)
        adj[2 + j].add(p + 2)
        adj[p + 2].add(p + 3 + j)
    adj[p + 3].add(2 * p + 3) # 4_0 -> 5
    adj[2 * p + 3].add(0)     # 5 -> 0
    for j in range(1, p):
        w = 2 * p + 3 + j
        adj[1].add(w)
        adj[p + 3 + j].add(w)
        adj[w].add(0)
    return n, adj

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj

def compute_ASU(n, adj, u):
    radj = in_adj(n, adj)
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

for p in [2, 3, 4]:
    n, adj = make_Gp(p)
    print(f"\n=== G_{p} (n={n}) ===")
    fvals = []
    for u in range(n):
        A, S, U, f = compute_ASU(n, adj, u)
        fvals.append((u, f, len(S), len(U)))
    min_f = min(x[1] for x in fvals)
    print(f"min f = {min_f}, minimizers = {[x[0] for x in fvals if x[1] == min_f]}")
    print(f"f(0)={fvals[0][1]} (|S|={fvals[0][2]},|U|={fvals[0][3]}), f(2_0)={fvals[2][1]} (|S|={fvals[2][2]},|U|={fvals[2][3]})")
    for u, f, ls, lu in fvals[:6]:
        print(f"  u={u}: f={f} (|S|={ls}, |U|={lu})")
    # Check if there is ANY independent QK Q of G_p with |Q| <= n//2 containing S_0 = {2..p+1}
    S0 = set(range(2, p + 2))
    found = []
    if n <= 15:
        # Fix S0 in Q, branch on remaining vertices not adjacent to S0
        radj = in_adj(n, adj)
        forb = set(S0)
        for u in S0:
            forb |= adj[u] | radj[u]
        free = [u for u in range(n) if u not in forb]
        for mask in range(1 << len(free)):
            Q = set(S0) | {free[i] for i in range(len(free)) if (mask >> i) & 1}
            if len(Q) <= n // 2 and is_indep_qk(n, adj, Q):
                found.append(sorted(Q))
        print(f"Small QKs (|Q|<={n//2}) containing S_0={sorted(S0)}: {found}")
    # Also check QKs containing 2_0 (s1) and NOT containing 0 (Case 1)
    # Wait: in general, what is min |Q| containing S_0?
    if n <= 15:
        min_sz = n + 1
        min_q = None
        for mask in range(1 << len(free)):
            Q = set(S0) | {free[i] for i in range(len(free)) if (mask >> i) & 1}
            if is_indep_qk(n, adj, Q) and len(Q) < min_sz:
                min_sz = len(Q)
                min_q = sorted(Q)
        print(f"Min QK containing S_0: size={min_sz} (vs n/2={n/2}), Q={min_q}")
