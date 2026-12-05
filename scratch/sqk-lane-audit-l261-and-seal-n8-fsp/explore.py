from itertools import combinations, permutations
from collections import defaultdict

def has_ok(adj, verts):
    verts = list(verts)
    m = len(verts)
    mask_all = 0
    for v in verts:
        mask_all |= (1 << v)
    for r in range(1, m + 1):
        for sub in combinations(verts, r):
            indep = True
            cov = 0
            for u in sub:
                cov |= (1 << u) | (adj[u] & mask_all)
                for v in sub:
                    if u != v and ((adj[u] >> v) & 1):
                        indep = False
                        break
                if not indep:
                    break
            if indep and cov == mask_all:
                return True
    return False

# 1. Check 4-vertex digraphs
non_okp_4 = 0
non_okp_4_c3free = 0
non_okp_4_ori = 0
c3free_examples = []
for bits in range(1 << 12):
    adj = [0] * 4
    idx = 0
    for u in range(4):
        for v in range(4):
            if u != v:
                if (bits >> idx) & 1:
                    adj[u] |= (1 << v)
                idx += 1
    has_c3 = any(not has_ok(adj, sub) for sub in combinations(range(4), 3))
    ok4 = has_ok(adj, range(4))
    if has_c3 or not ok4:
        non_okp_4 += 1
        if not has_c3:
            non_okp_4_c3free += 1
            if len(c3free_examples) < 3:
                c3free_examples.append(adj)
        ori = all(not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1)) for u in range(4) for v in range(u+1, 4))
        if ori:
            non_okp_4_ori += 1

print(f"4v digraphs: total=4096, non-OKP={non_okp_4}, non-OKP without ori-C3={non_okp_4_c3free}, ori non-OKP={non_okp_4_ori}")
for ex in c3free_examples:
    print("  c3free non-OKP 4v example:", ex)

# 2. Enumerate ALL non-isomorphic triangle-free graphs on 8 vertices!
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
        if color[s] != -1:
            continue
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

def max_indep_size(n, adj):
    best = 0
    for mask in range(1, 1 << n):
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
            c = bin(mask).count('1')
            if c > best:
                best = c
    return best

def is_split_semicomplete_complement(n, adj):
    for mask in range(1 << n):
        ok = True
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if adj[u] & mask:
                ok = False
                break
            m ^= lsb
        if not ok:
            continue
        comp = ((1 << n) - 1) ^ mask
        verts = [u for u in range(n) if (comp >> u) & 1]
        clique = True
        for i in range(len(verts)):
            for j in range(i + 1, len(verts)):
                if not ((adj[verts[i]] >> verts[j]) & 1):
                    clique = False
                    break
            if not clique:
                break
        if clique:
            return True, len(verts)
    return False, -1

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
    print(f"n={n}: {len(nxt)} non-isomorphic triangle-free graphs")

tf8 = list(graphs[8].values())
bip = [adj for adj in tf8 if is_bipartite(8, adj)]
nonbip = [adj for adj in tf8 if not is_bipartite(8, adj)]

print(f"\nn=8 triangle-free total={len(tf8)}: bipartite={len(bip)}, non-bipartite={len(nonbip)}")

nonbip_d3 = []
for idx, adj in enumerate(nonbip):
    degs = sorted([bin(a).count('1') for a in adj])
    Delta = max(degs)
    alpha_G = max_indep_size(8, adj)
    is_iuS, k_iuS = is_split_semicomplete_complement(8, adj)
    edges = sum(degs) // 2
    if Delta >= 3:
        nonbip_d3.append((idx, Delta, degs, edges, alpha_G, is_iuS, adj))

print(f"Non-bipartite triangle-free n=8 with Delta(G)>=3: {len(nonbip_d3)} graphs!")
for idx, Delta, degs, edges, alpha_G, is_iuS, adj in sorted(nonbip_d3, key=lambda x: (x[1], x[3], x[2])):
    print(f"  #{idx:2d}: Delta={Delta}, edges={edges:2d}, degs={degs}, alpha(G)={alpha_G}, IuS={is_iuS}")
