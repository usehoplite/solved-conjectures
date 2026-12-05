import random

def max_indep_size(n, adj):
    und = [0] * n
    for u in range(n):
        for v in adj[u]:
            und[u] |= (1 << v); und[v] |= (1 << u)
    best = 0
    def dfs(start, sz, forb):
        nonlocal best
        if sz > best: best = sz
        for u in range(start, n):
            if not ((forb >> u) & 1):
                dfs(u + 1, sz + 1, forb | (1 << u) | und[u])
    dfs(0, 0, 0)
    return best

# Test: Is there ALWAYS a QK Q of D with w(N^+[Q]) >= W/2 via:
# Strategy A: Pick u maximizing w(N^+[u]) + (1/2)w(M(u))? Wait: let's test if {u, k_u} or a QK in R_u works!
# Strategy B: Induct by deleting N^+[u] for the vertex u with MINIMUM w(N^+(u)) - w(u)?
# Strategy C: Find a vertex u with NO unreached vertices, OR pick a king of the unreached set R_u!

def test_strategies():
    random.seed(42)
    # Strategy: Given D (alpha<=2) and w>0:
    # Let K = {u : {u} is a QK (king) of D}.
    # Wait: what if we delete N^+[x] for x minimizing w(N^+[x])?
    # Or what if we pick u maximizing w(N^+[u]) among K? No, K can be empty (C4, C5).
    # What if we pick ANY independent QK Q of D, or check:
    # CLAIM (Chvatal-Lovasz / Bondy): Pick a vertex u in V.
    # Wait: if we orient every non-edge of D arbitrarily to get a semicomplete digraph T >= D?!
    # STOP! In T >= D, pick a king k of T with w(N^+_T[k]) >= W/2!
    # In D, k might not have arcs to M_D(k)!
    # SO ORIENT EVERY NON-EDGE {u, v} IN D FROM THE LOWER-WEIGHT... NO:
    # In T, N^+_T[k] = N^+_D[k] U (out-neighbors of k in M_D(k))!
    # WAIT A SECOND!! If we orient all non-edges of D to form a semicomplete T:
    # NO, {k, k_M} where k_M is a king of D[M_D(k)] has:
    # N^+_D[{k, k_M}] >= N^+_D[k] U N^+_{D[M_D(k)]}[k_M]!
    # What if k is NOT a QK of D even with k_M? Because some b in B_D(k) is not 2-reached!
    # Let's test on 1000 graphs: if S(u) = {u, k_u} is NOT a QK, then R = V \ (N^+[S(u)] U N^{+2}(S(u))) <= B_D(u).
    # Is R ALWAYS a subset of B_D(u)? YES!
    # And what is D[R]? Let Q_R be a QK of D[R] with w(N^+_{D[R]}[Q_R]) >= w(R)/2!
    # Does Q_R ALWAYS 2-reach ALL of D, OR does Q_R U {something} work?
    fails_QR_is_qk = 0
    fails_QR_half = 0
    total_not_qk = 0
    for trial in range(2000):
        n = random.randint(4, 10)
        adj = [set() for _ in range(n)]
        k = random.randint(1, n - 1)
        for grp in [range(0, k), range(k, n)]:
            for u in grp:
                for v in grp:
                    if u < v:
                        if random.random() < 0.5: adj[u].add(v)
                        else: adj[v].add(u)
        p = random.uniform(0.0, 0.35)
        for u in range(k):
            for v in range(k, n):
                if random.random() < p: adj[u].add(v)
                if random.random() < p: adj[v].add(u)
        if max_indep_size(n, adj) > 2:
            continue
        w = [random.randint(1, 20) for _ in range(n)]
        W = sum(w)
        def N1(S):
            r = set(S)
            for u in S: r |= adj[u]
            return r
        def N2(S):
            r1 = N1(S)
            r2 = set(r1)
            for u in r1: r2 |= adj[u]
            return r2
        # Find u maximizing w(N^+[u]) + (1/2)w(M(u))
        radj = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]: radj[v].add(u)
        def get_M(u):
            return set(range(n)) - ({u} | adj[u] | radj[u])
        # Pick u maximizing (2*w(N^+[u]) + w(M(u)), len(adj[u]))
        u = max(range(n), key=lambda x: (2 * sum(w[y] for y in ({x} | adj[x])) + sum(w[y] for y in get_M(x)), len(adj[x])))
        Mu = get_M(u)
        if Mu:
            km = max(Mu, key=lambda x: (sum(w[y] for y in ({x} | (adj[x] & Mu))), len(adj[x] & Mu)))
            Su = {u, km}
        else:
            Su = {u}
        R = set(range(n)) - N2(Su)
        if R:
            total_not_qk += 1
            # Check if every b in R has b -> u and b -> N^+(u)? No, b could be non-adj to some y in N^+(u).
            # Check what QKs of D have w(N^+[Q]) >= W/2 and intersect R!
            # Actually check if SOME vertex r in R has S(r) beating u!
            r_beats = False
            for r in R:
                Mr = get_M(r)
                if 2 * sum(w[y] for y in ({r} | adj[r])) + sum(w[y] for y in Mr) > 2 * sum(w[y] for y in ({u} | adj[u])) + sum(w[y] for y in Mu):
                    r_beats = True
            if not r_beats:
                fails_QR_is_qk += 1
    print(f"total_not_qk={total_not_qk}, fails_r_beats={fails_QR_is_qk}")

test_strategies()
