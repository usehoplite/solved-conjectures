import random

def out_cl(out, S):
    res = S; m = S
    while m:
        b = m & -m; u = b.bit_length() - 1; m ^= b; res |= out[u]
    return res

def is_indep(out, S):
    m = S
    while m:
        b = m & -m; u = b.bit_length() - 1; m ^= b
        if out[u] & S: return False
    return True

def is_qk_in(out, S, mask):
    if (S & mask) != S or not is_indep(out, S): return False
    n1 = (S | out_cl(out, S)) & mask
    n2 = (n1 | out_cl(out, n1)) & mask
    return n2 == mask

def is_in_QB(out, S, mask, B):
    if (S & mask) != S or not is_indep(out, S): return False
    if is_qk_in(out, S, mask): return True
    if (S & B) == 0: return False
    n1 = (S | out_cl(out, S)) & mask
    n2 = (n1 | out_cl(out, n1)) & mask
    return (B & ~n2) == 0

def cl_qk(out, mask):
    # Chvatal-Lovasz QK on induced subdigraph mask
    if mask == 0: return 0
    lsb = mask & -mask
    u = lsb.bit_length() - 1
    rem = mask & ~(lsb | (out[u] & mask))
    Q = cl_qk(out, rem)
    if (out_cl(out, Q) & lsb) == 0:
        Q |= lsb
    return Q

def targeted_qk(out, mask, x):
    # Returns S in Q(G[mask]) with x in N^+[S]
    n1x = ((1 << x) | out[x]) & mask
    rem = mask & ~n1x
    Q = cl_qk(out, rem)
    if (out_cl(out, Q) & (1 << x)) != 0:
        return Q
    return Q | (1 << x)

def find_qk_in_side(n, out, side_mask, full_mask):
    # Returns a QK of G[full_mask] contained in side_mask, or None
    in_adj = [0]*n
    for u in range(n):
        if not ((side_mask >> u) & 1): continue
        for v in range(n):
            if ((side_mask >> v) & 1) and ((out[u] >> v) & 1):
                in_adj[v] |= (1 << u)
    reach2 = [0]*n
    for u in range(n):
        if not ((side_mask >> u) & 1): continue
        n1 = ((1 << u) | out[u]) & full_mask
        reach2[u] = (n1 | out_cl(out, n1)) & full_mask
    found = None
    def dfs(S, cand, n2m):
        nonlocal found
        if found is not None: return
        if n2m == full_mask: found = S; return
        c = cand
        while c:
            b = c & -c; u = b.bit_length() - 1; c ^= b
            dfs(S | (1 << u), c & ~(out[u] | in_adj[u]), n2m | reach2[u])
            if found is not None: return
    dfs(0, side_mask, 0)
    return found

def get_cograph_split(n, out, mask):
    # Returns ("union", A, C) or ("join", A, C) for |mask| >= 2
    verts = [i for i in range(n) if (mask >> i) & 1]
    # Check connected components of underlying undirected graph
    vis = set()
    q = [verts[0]]; vis.add(verts[0])
    while q:
        u = q.pop()
        for v in verts:
            if v not in vis and (((out[u] >> v) & 1) or ((out[v] >> u) & 1)):
                vis.add(v); q.append(v)
    if len(vis) < len(verts):
        A = sum(1 << u for u in vis)
        return ("union", A, mask & ~A)
    # Otherwise connected -> complement is disconnected!
    vis = set()
    q = [verts[0]]; vis.add(verts[0])
    while q:
        u = q.pop()
        for v in verts:
            if v not in vis and not (((out[u] >> v) & 1) or ((out[v] >> u) & 1)):
                vis.add(v); q.append(v)
    assert len(vis) < len(verts), "Not a cograph!"
    A = sum(1 << u for u in vis)
    return ("join", A, mask & ~A)

def solve_thm2(n, out, mask, B):
    # Constructively returns (Q1, Q2) disjoint in Q_B(G[mask]) following our exact proof!
    assert (B & mask) == B
    kind, A, C = get_cograph_split(n, out, mask)
    if kind == "union":
        BA, BC = B & A, B & C
        if BA == 0 and BC == 0:
            Q1A, Q2A = solve_thm2(n, out, A, 0)
            Q1C, Q2C = solve_thm2(n, out, C, 0)
            return (Q1A | Q1C, Q2A | Q2C)
        elif BA != 0 and BC == 0:
            Q1A, Q2A = solve_thm2(n, out, A, BA)
            QC = cl_qk(out, C)
            h1, h2 = (Q1A & BA) != 0, (Q2A & BA) != 0
            if h1 and h2: return (Q1A, Q2A)
            elif h1 and not h2: return (Q1A, Q2A | QC)
            elif not h1 and h2: return (Q1A | QC, Q2A)
            else:
                QB = cl_qk(out, BA)
                return (QB, Q1A | QC)
        elif BA == 0 and BC != 0:
            Q1C, Q2C = solve_thm2(n, out, C, BC)
            QA = cl_qk(out, A)
            h1, h2 = (Q1C & BC) != 0, (Q2C & BC) != 0
            if h1 and h2: return (Q1C, Q2C)
            elif h1 and not h2: return (Q1C, Q2C | QA)
            elif not h1 and h2: return (Q1C | QA, Q2C)
            else:
                QB = cl_qk(out, BC)
                return (QB, Q1C | QA)
        else:
            Q1A, Q2A = solve_thm2(n, out, A, BA)
            Q1C, Q2C = solve_thm2(n, out, C, BC)
            return (Q1A | Q1C, Q2A | Q2C)
    else:
        # Complete join G = A v C
        qA = find_qk_in_side(n, out, A, mask)
        qC = find_qk_in_side(n, out, C, mask)
        if qA is not None and qC is not None:
            return (qA, qC)
        if qC is None:
            A, C = C, A
        # Now NO QK in A, all QKs in C!
        # Compute A-twin classes of C
        in_A = [0]*n
        for u in range(n):
            if not ((A >> u) & 1): continue
            for v in range(n):
                if ((C >> v) & 1) and ((out[u] >> v) & 1): in_A[v] |= (1 << u)
        c_verts = [i for i in range(n) if (C >> i) & 1]
        def g2(u, v): return u != v and ((out[u] & in_A[v] & A) != 0)
        classes = []
        vis = set()
        for u in c_verts:
            if u in vis: continue
            mem = [u]; vis.add(u)
            for v in c_verts:
                if v not in vis and not g2(u, v) and not g2(v, u):
                    mem.append(v); vis.add(v)
            classes.append(mem)
        max_classes = [mem for i, mem in enumerate(classes) if all(g2(mem[0], classes[j][0]) for j in range(len(classes)) if j != i)]
        if len(max_classes) >= 2:
            # Theorem 2B guarantees >= 2 good classes in max_classes!
            good = []
            for mem in max_classes:
                u = mem[0]
                n1u = out[u] & A
                n2u = (n1u | out_cl(out, n1u)) & A
                if n2u == A:
                    good.append(sum(1 << v for v in mem))
            assert len(good) >= 2, f"Theorem 2B violated! len(good)={len(good)}"
            return (cl_qk(out, good[0]), cl_qk(out, good[1]))
        else:
            assert len(max_classes) == 1
            Kstar = sum(1 << v for v in max_classes[0])
            Bprime = B & Kstar
            if Bprime != 0:
                return solve_thm2(n, out, C, Bprime)
            elif B != 0:
                return (cl_qk(out, Kstar), cl_qk(out, B))
            else:
                return solve_thm2(n, out, C, Kstar)

def random_cograph_undir(n, rng):
    if n == 1: return [0]
    k = rng.randint(1, n-1)
    g1 = random_cograph_undir(k, rng)
    g2 = random_cograph_undir(n-k, rng)
    join = rng.choice([True, False])
    adj = [0]*n
    for i in range(k): adj[i] = g1[i]
    for j in range(n-k): adj[k+j] = g2[j] << k
    if join:
        m1 = (1 << k) - 1; m2 = ((1 << (n-k)) - 1) << k
        for i in range(k): adj[i] |= m2
        for j in range(k, n): adj[j] |= m1
    return adj

# 1. Test on the exact n=9 counterexample to Strong Thm 2C!
n9 = 9
arcs9 = [(0,1),(0,3),(0,4),(0,5),(1,8),(2,0),(2,3),(2,5),(2,8),(3,4),(3,8),(4,2),(4,5),(4,8),(5,3),(6,7),(8,0),(8,5),(8,6),(8,7)]
out9 = [0]*9
for u, v in arcs9: out9[u] |= (1 << v)
B9 = sum(1 << i for i in [1,2,3,5,6,7])
q1, q2 = solve_thm2(9, out9, (1<<9)-1, B9)
assert (q1 & q2) == 0 and is_in_QB(out9, q1, (1<<9)-1, B9) and is_in_QB(out9, q2, (1<<9)-1, B9)
print(f"PASS n=9 Strong-2C counterexample: disjoint Q1={[i for i in range(9) if (q1>>i)&1]}, Q2={[i for i in range(9) if (q2>>i)&1]}")

# 2. Test on 15,000 random cographs (including digons!) for both B=0 (source-free) and random B (with sources)!
rng = random.Random(2026)
sf_tested = 0
B_tested = 0
for trial in range(15000):
    n = rng.randint(2, 9)
    adj = random_cograph_undir(n, rng)
    out = [0]*n; indeg = [0]*n
    digons = (trial % 2 == 1)
    for i in range(n):
        for j in range(i+1, n):
            if (adj[i] >> j) & 1:
                r = rng.random()
                if r < 0.45: out[i] |= 1<<j; indeg[j] += 1
                elif r < 0.9 or not digons: out[j] |= 1<<i; indeg[i] += 1
                else: out[i] |= 1<<j; out[j] |= 1<<i; indeg[i] += 1; indeg[j] += 1
    full = (1 << n) - 1
    non_src = [i for i in range(n) if indeg[i] > 0]
    if len(non_src) == n:
        sf_tested += 1
        q1, q2 = solve_thm2(n, out, full, 0)
        assert (q1 & q2) == 0 and is_qk_in(out, q1, full) and is_qk_in(out, q2, full)
    if non_src:
        B_tested += 1
        k = rng.randint(1, len(non_src))
        B = sum(1 << u for u in rng.sample(non_src, k))
        q1, q2 = solve_thm2(n, out, full, B)
        assert (q1 & q2) == 0 and is_in_QB(out, q1, full, B) and is_in_QB(out, q2, full, B)

print(f"PASS ALL! source-free cographs verified: {sf_tested}, general (G, B) cographs verified: {B_tested} (0 failures!)")
