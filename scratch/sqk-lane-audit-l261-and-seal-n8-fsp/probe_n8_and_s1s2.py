from itertools import combinations, permutations
from collections import defaultdict
from fractions import Fraction
import random

# Part A: Re-generate the 33 surviving non-bipartite triangle-free 8v graphs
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

def min_vertex_cover(n, adj):
    for k in range(n + 1):
        for sub in combinations(range(n), k):
            mask = 0
            for v in sub: mask |= (1 << v)
            # check every edge has an endpoint in mask
            ok = True
            for u in range(n):
                if not ((mask >> u) & 1):
                    if adj[u] & (~mask):
                        ok = False
                        break
            if ok:
                return k, sub
    return n, tuple(range(n))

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

print(f"Analyzing {len(surv_nonbip)} surviving non-bipartite 8v triangle-free graphs:")
tau_counts = defaultdict(int)
deg_ge3_counts = defaultdict(int)
odd_cycle_hit1 = 0
for idx, adj in surv_nonbip:
    tau, vc = min_vertex_cover(8, adj)
    tau_counts[tau] += 1
    degs = [bin(a).count('1') for a in adj]
    hi = [v for v in range(8) if degs[v] >= 3]
    deg_ge3_counts[len(hi)] += 1
    # check if deleting 1 vertex makes it bipartite
    hit1 = False
    for u in range(8):
        sub_adj = [adj[v] & ~(1 << u) for v in range(8)]
        sub_adj[u] = 0
        if is_bipartite(8, sub_adj):
            hit1 = True
            break
    if hit1:
        odd_cycle_hit1 += 1
    # check if hi (vertices of deg >= 3) is independent or what structure it has
    # Actually, remember Lane 257 Thm 2.5 (Strict-Acyclic-N_G)!
    # For a digraph D with non-adj graph G to FAIL Strict-Acyclic-N_G, there MUST be some u with deg_G(u) >= 3
    # whose N_G(u) contains a directed C_3 in D!
    # Even better: what is the max degree of G and tau(G)?
    if tau > 3:
        print(f"  tau={tau} (>3): #{idx} degs={sorted(degs)} hi={hi}")

print("tau(G) distribution:", dict(tau_counts))
print("#vertices of deg>=3 distribution:", dict(deg_ge3_counts))
print(f"Bipartite after deleting 1 vertex: {odd_cycle_hit1}/{len(surv_nonbip)}")

# WAIT A SECOND! Check ALSO the 185 surviving bipartite graphs:
surv_bip = []
for idx, adj in enumerate(tf8):
    degs = [bin(a).count('1') for a in adj]
    if max(degs) <= 2: continue
    if has_4_4_tf_partition(adj): continue
    if is_bipartite(8, adj):
        surv_bip.append((idx, adj))
bip_tau = defaultdict(int)
for idx, adj in surv_bip:
    tau, _ = min_vertex_cover(8, adj)
    bip_tau[tau] += 1
print(f"Surviving bipartite ({len(surv_bip)}) tau(G) distribution:", dict(bip_tau))
