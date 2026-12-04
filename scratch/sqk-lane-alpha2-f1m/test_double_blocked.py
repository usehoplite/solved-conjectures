from fractions import Fraction

def test_digraph(name, n, edges, f_num, f_den):
    out = [0] * n
    in_adj = [0] * n
    for u, v in edges:
        if u != v:
            out[u] |= 1 << v
            in_adj[v] |= 1 << u
    all_m = (1 << n) - 1
    def nplus(m):
        r = m
        for u in range(n):
            if m & (1 << u): r |= out[u]
        return r
    def is_qk_sub(m, sub):
        if (m & sub) != m: return False
        for u in range(n):
            if (m & (1 << u)) and (out[u] & m): return False
        d1 = m
        for u in range(n):
            if m & (1 << u): d1 |= (out[u] & sub)
        d2 = d1
        for u in range(n):
            if d1 & (1 << u): d2 |= (out[u] & sub)
        return d2 == sub
    def qks_sub(sub):
        verts = [i for i in range(n) if sub & (1 << i)]
        if not verts: return [0]
        res = []
        def dfs(idx, cur, forb):
            if idx == len(verts):
                if cur and is_qk_sub(cur, sub): res.append(cur)
                return
            v = verts[idx]
            dfs(idx + 1, cur, forb)
            if not (forb & (1 << v)):
                dfs(idx + 1, cur | (1 << v), forb | out[v] | in_adj[v])
        dfs(0, 0, 0)
        return res
    f1m = set()
    for v in range(n):
        mv = all_m & ~(out[v] | in_adj[v] | (1 << v))
        for q in qks_sub(mv):
            cand = (1 << v) | q
            if is_qk_sub(cand, all_m):
                f1m.add(cand)
    f = [Fraction(x, f_den) for x in f_num]
    rhs = Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f)
    best = Fraction(0)
    best_q = None
    for q in f1m:
        c = nplus(q)
        val = sum(f[i] for i in range(n) if c & (1 << i))
        if val > best:
            best = val
            best_q = q
    # Check alpha<=2 and indom-free
    is_a2 = True
    for v in range(n):
        mv = all_m & ~(out[v] | in_adj[v] | (1 << v))
        for u in range(n):
            if mv & (1 << u):
                if (mv & ~(1 << u)) & ~(out[u] | in_adj[u]):
                    is_a2 = False
    indoms = [(w, v) for w in range(n) for v in range(n) if (out[w] & (1 << v)) and (in_adj[w] & ~in_adj[v]) == 0]
    print(f"=== {name} (n={n}, alpha<=2:{is_a2}, indoms:{len(indoms)}) ===")
    print(f"  |F1M| = {len(f1m)}, max F1M = {best} vs RHS = {rhs} (VIOLATION: {best < rhs})")
    if best_q is not None:
        print(f"  best Q = {[i for i in range(n) if best_q & (1<<i)]}, cov = {[i for i in range(n) if nplus(best_q) & (1<<i)]}")
    for v in [0, 1]:
        mv = all_m & ~(out[v] | in_adj[v] | (1 << v))
        lifts = [(1 << v) | q for q in qks_sub(mv) if is_qk_sub((1 << v) | q, all_m)]
        print(f"  v={v}: |M(v)|={mv.bit_count()}, |Q(M(v))|={len(qks_sub(mv))}, valid_lifts={len(lifts)}")

# 1. 14-vertex double-blocked digraph
edges = []
edges.append((0, 1))
W0 = [2, 3, 4]
C0 = [5, 6, 7]
W1 = [8, 9, 10]
C1 = [11, 12, 13]
for C in [C0, C1]:
    edges += [(C[0], C[1]), (C[1], C[2]), (C[2], C[0])]
for w in W0: edges.append((w, 0))
for u in W1: edges.append((u, 1))
for i in range(3):
    edges.append((C0[i], W0[i]))
    for j in range(3):
        if i != j: edges.append((W0[i], C0[j]))
for i in range(3):
    edges.append((C1[i], W1[i]))
    for j in range(3):
        if i != j: edges.append((W1[i], C1[j]))
for c in C0:
    edges.append((c, 1))
    for u in W1: edges.append((c, u))
for c in C1:
    edges.append((c, 0))
    for w in W0: edges.append((c, w))
for u in W1:
    for w in W0: edges.append((u, w))
for W in [W0, W1]:
    edges += [(W[0], W[1]), (W[1], W[2]), (W[2], W[0])]

edges1 = list(edges) + [(c0, c1) for c0 in C0 for c1 in C1]
test_digraph("Double-Blocked 14v (C0->C1)", 14, edges1, [1, 1] + [0]*12, 2)
edges2 = list(edges) + [(c1, c0) for c0 in C0 for c1 in C1]
test_digraph("Double-Blocked 14v (C1->C0)", 14, edges2, [1, 1] + [0]*12, 2)
test_digraph("Double-Blocked 14v (C0 non-adj C1)", 14, edges, [1, 1] + [0]*12, 2)

# 2. 11-vertex alpha(D)=2 in-domination-free with vertex 0 blocked from F1M(D)?
e11 = [
    (0, 1), (0, 2),
    (3, 0), (4, 0),
    (1, 3), (2, 4),
    (1, 2), (2, 3), (3, 4), (4, 1), # tournament on {1,2,3,4}
    (5, 0), (6, 0), (7, 0),
    (8, 9), (9, 10), (10, 8),
    (8, 5), (9, 6), (10, 7),
    (5, 6), (6, 7), (7, 5), # C_3 on W={5,6,7}
]
for w in [5, 6, 7]:
    e11 += [(w, 1), (w, 2)]
    e11 += [(3, w), (4, w)] # {3,4} -> W
    for c in [8, 9, 10]:
        if c - w != 3: e11.append((w, c))
# Between {1,2,3,4} and {8,9,10}: {1,2} -> C, C -> {3,4}
for x in [1, 2]:
    for c in [8, 9, 10]: e11.append((x, c))
for c in [8, 9, 10]:
    for y in [3, 4]: e11.append((c, y))
test_digraph("Explicit 11v alpha=2 blocked 0", 11, e11, [1]*11, 11)
