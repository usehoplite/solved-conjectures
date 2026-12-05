from itertools import combinations, permutations
from collections import defaultdict
from fractions import Fraction

# 1. Inspect G_9^KR
g9 = [384,260,264,258,161,193,145,270,112]
n = 9
# non-adj graph G
G9 = [0] * n
for u in range(n):
    for v in range(n):
        if u != v and not ((g9[u] >> v) & 1) and not ((g9[v] >> u) & 1):
            G9[u] |= (1 << v)
# bipartition of G9
color = [-1] * n
for s in range(n):
    if color[s] != -1: continue
    color[s] = 0
    q = [s]
    while q:
        u = q.pop()
        for v in range(n):
            if (G9[u] >> v) & 1:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
S1 = [v for v in range(n) if color[v] == 0]
S2 = [v for v in range(n) if color[v] == 1]
print("G_9^KR bipartition: S1 =", S1, "S2 =", S2)
for u in range(n):
    ng = [v for v in range(n) if (G9[u] >> v) & 1]
    out = [v for v in range(n) if (g9[u] >> v) & 1]
    print(f"  v={u} (S{color[u]+1}): out={out}, N_G={ng}")

# Check kings of S1 and S2 in G_9^KR
def kings_of(adj, verts):
    mask = 0
    for v in verts: mask |= (1 << v)
    ks = []
    for v in verts:
        np = (1 << v) | (adj[v] & mask)
        r2 = np
        m = np
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            r2 |= (adj[u] & mask)
            m ^= lsb
        if r2 == mask:
            ks.append(v)
    return ks

print("Kings of S1:", kings_of(g9, S1))
print("Kings of S2:", kings_of(g9, S2))

# 2. Check the 33 surviving non-bipartite 8v triangle-free graphs!
# Wait: for a non-bipartite 8v triangle-free graph G, how many edges does D = G_bar have?
# 28 - |E(G)| <= 22 edges, so 2^22 orientations is too big to brute force blindly,
# BUT we can check structural properties first!
# Specifically:
# (a) How many of the 33 have a vertex u of degree 0 in G? (Universal vertex in D!)
#     Wait: if u has degree 0 in G, then in D, u is adjacent to ALL 7 other vertices!
#     AND if D - u is Two-OKP (which holds unless D - u = N7*! And N7*+u is ALREADY Strong-P by Lane 254 Thm 3.2!),
#     wait: even better, if u has degree 0 in G, can we just look at D?
# (b) Wait: remember Lane 257 Thm 2.5 (Strict-Acyclic-N_G):
#     If for EVERY vertex u with deg_G(u) >= 3, D[N_G(u)] is acyclic (no directed C_3), then D ALREADY has QK half-cov >= (n+1)/(2n)!
#     Let's check for each of the 33 graphs: which vertices have deg_G(u) >= 3, and how many 3-cliques of D (indep sets of size 3 in G) lie inside N_G(u)!

def canon_graph(n, adj):
    degs = [bin(a).count('1') for a in adj]
    by_deg = defaultdict(list)
    for v, d in enumerate(degs):
        by_deg[d].append(v)
    groups = [by_deg[d] for d in sorted(by_deg.keys())]
    def gen_perms(gs):
        if not gs:
            yield ()
            return
        for p in permutations(gs[0]):
            for rest in gen_perms(gs[1:]):
                yield p + rest
    best = None
    for p in gen_perms(groups):
        bits = 0
        idx = 0
        for i in range(n):
            ui = p[i]
            ai = adj[ui]
            for j in range(i + 1, n):
                if (ai >> p[j]) & 1:
                    bits |= (1 << idx)
                idx += 1
        if best is None or bits < best:
            best = bits
    return best

def is_bipartite(n, adj):
    color = [-1] * n
    for s in range(n):
        if color[s] != -1: continue
        color[s] = 0
        q = [s]
        while q:
            u = q.pop()
            for v in range(n):
                if (adj[u] >> v) & 1:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        q.append(v)
                    elif color[v] == color[u]:
                        return False
    return True

def has_alpha_le_2(adj, verts):
    for a, b, c in combinations(verts, 3):
        if not ((adj[a] >> b) & 1) and not ((adj[a] >> c) & 1) and not ((adj[b] >> c) & 1):
            return False
    return True

def has_4_4_tf_partition(adj):
    for rest in combinations(range(1, 8), 3):
        A = (0,) + rest
        B = tuple(v for v in range(8) if v not in A)
        if has_alpha_le_2(adj, A) and has_alpha_le_2(adj, B):
            return True
    return False

graphs = {1: {0: [0]}}
for n in range(2, 9):
    nxt = {}
    for _, adj in graphs[n - 1].items():
        indep_sets = [0]
        for mask in range(1, 1 << (n - 1)):
            ok = True
            m = mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                if adj[u] & mask:
                    ok = False
                    break
                m ^= lsb
            if ok:
                indep_sets.append(mask)
        for s in indep_sets:
            new_adj = list(adj) + [s]
            for u in range(n - 1):
                if (s >> u) & 1:
                    new_adj[u] |= (1 << (n - 1))
            c = canon_graph(n, new_adj)
            if c not in nxt:
                nxt[c] = new_adj
    graphs[n] = nxt

tf8 = list(graphs[8].values())
surv_nonbip = []
for idx, adj in enumerate(tf8):
    degs = [bin(a).count('1') for a in adj]
    if max(degs) <= 2: continue
    if has_4_4_tf_partition(adj): continue
    if not is_bipartite(8, adj):
        surv_nonbip.append((idx, adj))

# Check: in each of the 33 surviving non-bipartite graphs, does it have a 5+3 partition where
# |B|=3 has an edge in G (so D[B] is ALWAYS OKP!) and |A|=5 has alpha(G[A]) <= 2?
# Wait: if alpha(G[A]) <= 2 and |A|=5, D[A] has no C3, could D[A] have a directed C5? Yes, a C5 has no OK!
# What if G[A] has NO C5 complement? i.e., D[A] is NOT a C5 (since G is triangle-free, D[A] has >= 5 edges... wait: C5 complement is C5!).
# Let's check for each of the 33 graphs: can we partition V = A u B (|A|=4, |B|=4) where G[A] has NO indep set of size 3,
# and G[B] has ONLY ONE indep set of size 3?
print("\nChecking 33 non-bipartite graphs for deg-0 vertices and min #triangles in 4+4 partitions:")
no_deg0 = 0
for idx, adj in surv_nonbip:
    degs = [bin(a).count('1') for a in adj]
    has_d0 = (0 in degs)
    if not has_d0:
        no_deg0 += 1
print(f"With deg-0 vertex: {len(surv_nonbip) - no_deg0}, without deg-0 vertex: {no_deg0}")
