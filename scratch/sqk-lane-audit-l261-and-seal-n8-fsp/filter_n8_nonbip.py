from itertools import combinations, permutations
from collections import defaultdict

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
    # For a 4-vertex set in triangle-free G, alpha(G[verts]) <= 2 iff no 3-subset is independent in G
    for a, b, c in combinations(verts, 3):
        if not ((adj[a] >> b) & 1) and not ((adj[a] >> c) & 1) and not ((adj[b] >> c) & 1):
            return False
    return True

def has_4_4_tf_partition(adj):
    # Check if V = A u B (|A|=4, |B|=4) with alpha(G[A]) <= 2 and alpha(G[B]) <= 2
    # Fix 0 in A to avoid double counting
    for rest in combinations(range(1, 8), 3):
        A = (0,) + rest
        B = tuple(v for v in range(8) if v not in A)
        if has_alpha_le_2(adj, A) and has_alpha_le_2(adj, B):
            return True
    return False

def has_5_3_tf_partition(adj):
    # Even better: what if |A|=5, |B|=3 where D[A] and D[B] are ALWAYS OKP?
    # Wait: for |B|=3, D[B] is always OKP iff B is NOT independent in G (i.e. G[B] has at least 1 edge).
    # For |A|=5, D[A] is always OKP iff D[A] has no odd directed cycle (e.g. D[A] is triangle-free, i.e., alpha(G[A])<=2, and no C5? No, D[A] can have C5!).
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
surv_bip = []
surv_nonbip = []
for idx, adj in enumerate(tf8):
    degs = sorted([bin(a).count('1') for a in adj])
    Delta = max(degs)
    if Delta <= 2:
        continue
    if has_4_4_tf_partition(adj):
        continue
    if is_bipartite(8, adj):
        surv_bip.append((idx, Delta, degs, adj))
    else:
        surv_nonbip.append((idx, Delta, degs, adj))

print(f"Surviving (Delta>=3 AND no 4+4 alpha(G)<=2 partition):")
print(f"  Bipartite: {len(surv_bip)}")
print(f"  Non-bipartite: {len(surv_nonbip)}")
for idx, Delta, degs, adj in sorted(surv_nonbip, key=lambda x: (x[1], sum(x[2]), x[2])):
    edges = [(u, v) for u in range(8) for v in range(u+1, 8) if (adj[u] >> v) & 1]
    print(f"  NONBIP #{idx:3d}: Delta={Delta}, |E|={len(edges):2d}, degs={degs}, E={edges}")
