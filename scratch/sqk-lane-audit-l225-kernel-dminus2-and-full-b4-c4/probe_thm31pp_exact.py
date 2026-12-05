from itertools import combinations
import random

def n1_set(adj, Q):
    s = set(Q)
    for u in Q: s |= adj[u]
    return s

def n2_set(adj, Q):
    s1 = n1_set(adj, Q)
    s2 = set(s1)
    for u in s1: s2 |= adj[u]
    return s2

def is_alpha2(n, adj):
    for a, b, c in combinations(range(n), 3):
        if (b not in adj[a] and a not in adj[b] and
            c not in adj[a] and a not in adj[c] and
            c not in adj[b] and b not in adj[c]):
            return False
    return True

def continuous_candidates(n, adj, z0, z1, p, heavy_z=True):
    M = {z0, z1} if heavy_z else set()
    P = [v for v in range(n) if v not in M]
    K_P = [v for v in range(4, n) if v not in M]
    pP = sum(p[v] for v in P)
    pK = sum(p[u] for u in K_P)
    if pP == 0 or pK == 0:
        return 1.0, "trivial"

    # Candidate 1: nu_KP (m = 0)
    nu_KP = 0.5 * pK
    for u in K_P:
        if p[u] == 0: continue
        Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
        b_cov = sum(p[b] for b in range(4) if b in adj[u]) + 0.5 * sum(p[b] for b in range(4) if b not in Nu)
        nu_KP += (p[u] / pK) * b_cov
    res = [(nu_KP - 0.5 * pP, "nu_KP")]

    for name_z, z in (("z0", z0), ("z1", z1)):
        Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
        Az = [v for v in P if v == z or v in adj[z]]
        Sz = [v for v in P if v not in Nz]
        Rz = [v for v in P if z in adj[v] and v not in adj[z]]
        pA = sum(p[v] for v in Az)
        pS = sum(p[v] for v in Sz)
        pR = sum(p[v] for v in Rz)
        if pS > 0:
            cross_SR = sum(p[y] * sum(p[r] for r in Rz if r in adj[y]) for y in Sz) / pS
            mu1 = pA + 0.5 * pS + cross_SR
            best_y = mu1
            for y in Sz:
                if y < 4:
                    cov_y = sum(p[v] for v in n1_set(adj, (z, y)) if v in P)
                    if cov_y > best_y:
                        best_y = cov_y
        else:
            mu1 = pA
            best_y = pA

        if not heavy_z:
            res.append((best_y - 0.5 * pP, f"best_y({name_z})"))
        else:
            res.append((0.5 * (best_y + nu_KP) - 0.5 * pP, f"5050(best_y({name_z}),nu_KP)"))

        if pR > 0:
            nu_R = 0.5 * pR
            for r in Rz:
                if p[r] == 0: continue
                Nr = {r} | adj[r] | {w for w in range(n) if r in adj[w]}
                other = (sum(p[w] for w in P if w not in Rz and w in adj[r])
                         + 0.5 * sum(p[w] for w in P if w not in Rz and w not in Nr))
                nu_R += (p[r] / pR) * other
            res.append((nu_R - 0.5 * pP, f"nu_R({name_z})"))
            res.append((0.5 * (best_y + nu_R) - 0.5 * pP, f"5050(best_y({name_z}),nu_R)"))

        non_edges = [(r, y) for r in Rz for y in Sz if y not in adj[r] and r not in adj[y]]
        w_ne = sum(p[r] * p[y] for r, y in non_edges)
        if w_ne > 0:
            nu_RS = 0.0
            for r, y in non_edges:
                cov = 0.5 * p[r] + 0.5 * p[y]
                for w in P:
                    if w == r or w == y: continue
                    if w in adj[r] or w in adj[y]:
                        cov += p[w]
                nu_RS += (p[r] * p[y] / w_ne) * cov
            res.append((nu_RS - 0.5 * pP, f"nu_RS({name_z})"))
            if heavy_z:
                res.append((0.5 * (best_y + nu_RS) - 0.5 * pP, f"5050(best_y({name_z}),nu_RS)"))

    best_val, best_name = max(res, key=lambda x: x[0])
    return best_val / pP, best_name

rng = random.Random(2026)
graphs = []
for trial in range(25000):
    if len(graphs) >= 200: break
    n = 10
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i+1)%4)
    z0, z1 = 4, 5
    for z in (z0, z1):
        for b in [0, 2]:
            if rng.random() < 0.7: adj[z].add(b)
        if 0 not in adj[z] and 2 not in adj[z]: adj[z].add(rng.choice([0,2]))
        for b in [1, 3]:
            if rng.random() < 0.7: adj[z].add(b)
        if 1 not in adj[z] and 3 not in adj[z]: adj[z].add(rng.choice([1,3]))
    for u in [6, 9]:
        if rng.random() < 0.5: adj[0].add(u)
        if rng.random() < 0.5: adj[2].add(u)
        if u not in adj[0] and u not in adj[2]: adj[0].add(u)
        if u == 9:
            adj[u].add(rng.choice([1,3]))
            if rng.random() < 0.5: adj[u].add(1); adj[u].add(3)
        else:
            if rng.random() < 0.5: adj[1].add(u)
            else: adj[u].add(1)
            if rng.random() < 0.5: adj[3].add(u)
            else: adj[u].add(3)
    for u in [7, 8]:
        if rng.random() < 0.5: adj[1].add(u)
        if rng.random() < 0.5: adj[3].add(u)
        if u not in adj[1] and u not in adj[3]: adj[1].add(u)
        if u == 7:
            adj[u].add(rng.choice([0,2]))
            if rng.random() < 0.5: adj[u].add(0); adj[u].add(2)
        else:
            if rng.random() < 0.5: adj[0].add(u)
            else: adj[u].add(0)
            if rng.random() < 0.5: adj[2].add(u)
            else: adj[u].add(2)
    adj[7].add(z0)
    if rng.random() < 0.5: adj[z0].add(9)
    if 8 not in adj[0] and 8 not in adj[2]:
        c = rng.choice([0,1,2])
        if c == 0: adj[8].add(z0)
        elif c == 1: adj[z0].add(8)
    else:
        if rng.random() < 0.5: adj[z0].add(8)
    adj[9].add(z1)
    if rng.random() < 0.5: adj[z1].add(7)
    if 6 not in adj[1] and 6 not in adj[3]:
        c = rng.choice([0,1,2])
        if c == 0: adj[6].add(z1)
        elif c == 1: adj[z1].add(6)
    else:
        if rng.random() < 0.5: adj[z1].add(6)
    c = rng.choice([0, 1])
    if c == 0: adj[z0].add(z1)
    else: adj[z1].add(z0)
    for u, v in combinations([6,7,8,9], 2):
        c = rng.choice([0, 1, 2])
        if c == 0: adj[u].add(v)
        elif c == 1: adj[v].add(u)
    if not is_alpha2(n, adj): continue
    kings = {v for v in range(n) if len(n2_set(adj, (v,))) == n}
    if kings != set(range(4, n)): continue
    if len(n2_set(adj, (0,2))) == n or len(n2_set(adj, (1,3))) == n: continue
    graphs.append((n, adj, z0, z1))

print(f"Constructed {len(graphs)} strict 10-vertex non-semicomplete-K graphs")

for heavy_z in (False, True):
    min_v = 1.0
    worst = None
    fails = 0
    for idx, (n, adj, z0, z1) in enumerate(graphs):
        for _ in range(50):
            p = [0.0] * n
            for b in range(4): p[b] = rng.choice([0.0, 0.0, 0.1, 0.25, 0.49])
            sb = sum(p[:4])
            if sb == 0: p[0] = 0.49; sb = 0.49
            scale_b = rng.uniform(0.30, 0.499) / sb
            for b in range(4): p[b] *= scale_b
            for u in range(6, n): p[u] = rng.choice([0.0, 0.05, 0.2, 0.5, 1.0])
            if not heavy_z:
                p[z0] = rng.choice([0.0, 0.01])
                p[z1] = rng.choice([0.0, 0.01])
            sk = sum(p[4:])
            if sk == 0: continue
            scale_k = (1.0 - sum(p[:4])) / sk
            for u in range(4, n): p[u] *= scale_k
            val, cname = continuous_candidates(n, adj, z0, z1, p, heavy_z=heavy_z)
            if val < min_v:
                min_v = val
                worst = (idx, val, cname, [round(x,4) for x in p], [sorted(s) for s in adj])
            if val < -1e-9:
                fails += 1
    print(f"heavy_z={heavy_z}: {len(graphs)*50} weightings, fails={fails}, min Phi/p(P)={min_v:.6f}")
    if worst:
        print(f"  worst: idx={worst[0]}, val={worst[1]:.6f}, winner={worst[2]}, p={worst[3]}")
