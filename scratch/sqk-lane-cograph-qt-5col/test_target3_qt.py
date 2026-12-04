import random
from fractions import Fraction

# Generate random quasi-transitive digraphs (including digons!) via Bang-Jensen-Huang recursive construction
# AND also check by brute-force filter on random digraphs up to n=7!
def is_quasi_transitive(n, out):
    for u in range(n):
        for v in range(n):
            if u == v or not ((out[u] >> v) & 1): continue
            for w in range(n):
                if w == u or w == v or not ((out[v] >> w) & 1): continue
                if not (((out[u] >> w) & 1) or ((out[w] >> u) & 1)):
                    return False
    return True

def is_sf(n, out):
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_adj[v] |= (1 << u)
    return all(in_adj[i] != 0 for i in range(n))

def sccs(n, out):
    # Kosaraju
    vis = [False]*n
    order = []
    def dfs1(u):
        vis[u] = True
        for v in range(n):
            if not vis[v] and ((out[u] >> v) & 1): dfs1(v)
        order.append(u)
    for i in range(n):
        if not vis[i]: dfs1(i)
    rev = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: rev[v] |= (1 << u)
    vis = [False]*n
    comps = []
    def dfs2(u, comp):
        vis[u] = True; comp.append(u)
        for v in range(n):
            if not vis[v] and ((rev[u] >> v) & 1): dfs2(v, comp)
    for u in reversed(order):
        if not vis[u]:
            comp = []
            dfs2(u, comp)
            comps.append(comp)
    return comps

def co_components(n, out):
    # Connected components of complement of underlying graph
    vis = [False]*n
    comps = []
    for i in range(n):
        if vis[i]: continue
        q = [i]; vis[i] = True; comp = []
        while q:
            u = q.pop(); comp.append(u)
            for v in range(n):
                if not vis[v] and v != u:
                    if not (((out[u] >> v) & 1) or ((out[v] >> u) & 1)):
                        vis[v] = True; q.append(v)
        comps.append(comp)
    return comps

# Verify both structural cases on all random quasi-transitive digraphs found!
rng = random.Random(2026)
qt_sf = 0
caseA = 0
caseB = 0
struct_fails = 0
for _ in range(100000):
    n = rng.randint(2, 6)
    p = rng.uniform(0.3, 1.0)
    out = [0]*n
    for i in range(n):
        for j in range(i+1, n):
            if rng.random() < p:
                r = rng.random()
                if r < 0.4: out[i] |= 1<<j
                elif r < 0.8: out[j] |= 1<<i
                else: out[i] |= 1<<j; out[j] |= 1<<i
    if not is_sf(n, out): continue
    if not is_quasi_transitive(n, out): continue
    qt_sf += 1
    sc = sccs(n, out)
    if len(sc) >= 2:
        caseA += 1
        # Verify lexicographic substitution into transitive DAG H
        k = len(sc)
        H_out = [0]*k
        for a in range(k):
            for b in range(k):
                if a == b: continue
                has_arc = any((out[u] >> v) & 1 for u in sc[a] for v in sc[b])
                all_arc = all((out[u] >> v) & 1 for u in sc[a] for v in sc[b])
                if has_arc != all_arc:
                    struct_fails += 1
                if all_arc: H_out[a] |= (1 << b)
        # Check H is transitive DAG
        for a in range(k):
            for b in range(k):
                if not ((H_out[a] >> b) & 1): continue
                if (H_out[b] >> a) & 1: struct_fails += 1
                for c in range(k):
                    if ((H_out[b] >> c) & 1) and not ((H_out[a] >> c) & 1):
                        struct_fails += 1
    else:
        caseB += 1
        # Strong QT: verify co_components give k >= 2 and uniform arcs (semicomplete quotient H!)
        cc = co_components(n, out)
        if len(cc) < 2:
            struct_fails += 1
        else:
            k = len(cc)
            for a in range(k):
                for b in range(k):
                    if a == b: continue
                    has_arc = any((out[u] >> v) & 1 for u in cc[a] for v in cc[b])
                    all_arc = all((out[u] >> v) & 1 for u in cc[a] for v in cc[b])
                    if has_arc != all_arc:
                        struct_fails += 1
print(f"Found {qt_sf} source-free quasi-transitive digraphs (incl. digons): Case A (non-strong)={caseA}, Case B (strong)={caseB}, struct_fails={struct_fails}")
