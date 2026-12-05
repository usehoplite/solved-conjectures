from itertools import combinations
import random

def is_alpha2(n, adj):
    for a, b, c in combinations(range(n), 3):
        if (b not in adj[a] and a not in adj[b] and
            c not in adj[a] and a not in adj[c] and
            c not in adj[b] and b not in adj[c]):
            return False
    return True

def n1_set(adj, Q):
    s = set(Q)
    for u in Q: s |= adj[u]
    return s

def n2_set(adj, Q):
    s1 = n1_set(adj, Q)
    s2 = set(s1)
    for u in s1: s2 |= adj[u]
    return s2

def eval_block_candidates(n, adj, z0, z1, p, heavy_z=True):
    M = {z0, z1} if heavy_z else set()
    P = [v for v in range(n) if v not in M]
    K_P = [v for v in range(4, n) if v not in M]
    pP = sum(p[v] for v in P)
    pK = sum(p[u] for u in K_P)
    if pP <= 1e-12 or pK <= 1e-12:
        return 1.0, "trivial"

    def cov_I_u(u):
        Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
        SPu = [w for w in P if w not in Nu and p[w] > 0]
        base = 0.5 * p[u] + sum(p[w] for w in P if w != u and w in adj[u])
        if not SPu:
            return base
        best = base + 0.5 * sum(p[w] for w in SPu)
        for v in SPu:
            cov_v = base + (p[v] if v < 4 else 0.5 * p[v])
            for w in P:
                if w != u and w != v and w not in adj[u] and w in adj[v]:
                    cov_v += p[w]
            if cov_v > best:
                best = cov_v
        return best

    def eval_nu_X(X):
        Xp = [u for u in X if u in P and p[u] > 0]
        pX = sum(p[u] for u in Xp)
        if pX <= 1e-12:
            return -1.0
        return sum(p[u] * cov_I_u(u) for u in Xp) / pX

    nu_KP = eval_nu_X(K_P)
    res = [(nu_KP - 0.5 * pP, "nu_KP")]

    for name_z, z in (("z0", z0), ("z1", z1)):
        Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
        Az = [v for v in P if v == z or v in adj[z]]
        Sz = [v for v in P if v not in Nz]
        Rz = [v for v in P if z in adj[v] and v not in adj[z]]
        Az_K = [v for v in Az if v >= 4]
        pA = sum(p[v] for v in Az)
        pS = sum(p[v] for v in Sz)
        if pS > 1e-12:
            cross_SR = sum(p[y] * sum(p[r] for r in Rz if r in adj[y]) for y in Sz) / pS
            best_y = pA + 0.5 * pS + cross_SR
            for y in Sz:
                cov_y = pA + (p[y] if y < 4 else 0.5 * p[y])
                for w in P:
                    if w not in Az and w != y and w in adj[y]:
                        cov_y += p[w]
                if cov_y > best_y:
                    best_y = cov_y
        else:
            best_y = pA

        if not heavy_z:
            res.append((best_y - 0.5 * pP, f"best_y({name_z})"))
        else:
            res.append((0.5 * (best_y + nu_KP) - 0.5 * pP, f"5050(best_y({name_z}),nu_KP)"))

        nu_R = eval_nu_X(Rz)
        if nu_R >= 0:
            res.append((nu_R - 0.5 * pP, f"nu_R({name_z})"))
            if heavy_z:
                res.append((0.5 * (best_y + nu_R) - 0.5 * pP, f"5050(best_y({name_z}),nu_R)"))

        nu_AK = eval_nu_X(Az_K)
        if nu_AK >= 0:
            res.append((nu_AK - 0.5 * pP, f"nu_AK({name_z})"))
            if heavy_z:
                res.append((0.5 * (best_y + nu_AK) - 0.5 * pP, f"5050(best_y({name_z}),nu_AK)"))

        best_Iu = max(cov_I_u(u) for u in K_P if p[u] > 0)
        res.append((best_Iu - 0.5 * pP, "best_Iu"))

    best_val, best_name = max(res, key=lambda x: x[0])
    return best_val / pP, best_name

rng = random.Random(2026)
graphs = []
for trial in range(50000):
    if len(graphs) >= 200: break
    n = rng.choice([8, 9, 10])
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i+1)%4)
    same_z = (rng.random() < 0.4)
    z0 = 4
    z1 = 4 if same_z else 5
    start_k = 5 if same_z else 6
    for z in ({z0, z1}):
        for b in [0, 2]:
            if rng.random() < 0.75: adj[z].add(b)
        if 0 not in adj[z] and 2 not in adj[z]: adj[z].add(rng.choice([0,2]))
        for b in [1, 3]:
            if rng.random() < 0.75: adj[z].add(b)
        if 1 not in adj[z] and 3 not in adj[z]: adj[z].add(rng.choice([1,3]))
    ks = list(range(start_k, n))
    rng.shuffle(ks)
    s0_set = set(ks[:2])
    r0_set = set(ks[2:4])
    a0_set = set(ks[4:])
    for u in r0_set: adj[u].add(z0)
    for u in a0_set: adj[z0].add(u)
    for u in ks:
        if u in r0_set:
            adj[u].add(rng.choice([0,2]))
            if rng.random() < 0.5: adj[u].add(0); adj[u].add(2)
            if same_z:
                adj[u].add(rng.choice([1,3]))
                if rng.random() < 0.5: adj[u].add(1); adj[u].add(3)
            else:
                if rng.random() < 0.5: adj[rng.choice([1,3])].add(u)
                else: adj[u].add(rng.choice([1,3]))
        else:
            if rng.random() < 0.7: adj[rng.choice([0,2])].add(u)
            else: adj[u].add(rng.choice([0,2]))
            if rng.random() < 0.5: adj[rng.choice([1,3])].add(u)
            else: adj[u].add(rng.choice([1,3]))
        if not any(b in adj[u] or u in adj[b] for b in [0,2]): adj[u].add(0)
        if not any(b in adj[u] or u in adj[b] for b in [1,3]): adj[u].add(1)
    if not same_z:
        if rng.random() < 0.5: adj[z0].add(z1)
        else: adj[z1].add(z0)
        for u in ks:
            in_kodd = (u in adj[1] or u in adj[3])
            if in_kodd:
                if rng.random() < 0.5: adj[z1].add(u)
            else:
                c = rng.choice([0, 1, 2])
                if c == 0: adj[u].add(z1)
                elif c == 1: adj[z1].add(u)
    for u, v in combinations(s0_set, 2):
        if rng.random() < 0.5: adj[u].add(v)
        else: adj[v].add(u)
    for u, v in combinations(ks, 2):
        if u in s0_set and v in s0_set: continue
        c = rng.choice([0, 1, 2])
        if c == 0: adj[u].add(v)
        elif c == 1: adj[v].add(u)
    if not is_alpha2(n, adj): continue
    kings = {v for v in range(n) if len(n2_set(adj, (v,))) == n}
    if kings != set(range(4, n)): continue
    if len(n2_set(adj, (0,2))) == n or len(n2_set(adj, (1,3))) == n: continue
    keven = {u for u in range(4, n) if (u in adj[0] or u in adj[2])}
    if not (keven & s0_set): continue
    graphs.append((n, adj, z0, z1))

print(f"Generated {len(graphs)} genuine alpha<=2 strict non-SC-K graphs")

for heavy_z in (False, True):
    min_v = 1.0
    fails = 0
    tested_w = 0
    worst = None
    for idx, (n, adj, z0, z1) in enumerate(graphs):
        Rz0 = [u for u in range(4, n) if z0 in adj[u] and u not in adj[z0]]
        Az0 = [u for u in range(n) if u == z0 or u in adj[z0]]
        for _ in range(80):
            p = [0.0] * n
            for b in range(4): p[b] = rng.choice([0.0, 0.0, 0.05, 0.2, 0.49])
            sb = sum(p[:4])
            if sb > 0:
                scale_b = rng.uniform(0.05, 0.495) / sb
                for b in range(4): p[b] *= scale_b
            for u in range(4, n):
                if heavy_z and u in (z0, z1): continue
                p[u] = rng.choice([0.0, 0.05, 0.2, 0.5, 1.0])
            sk = sum(p[4:])
            if sk == 0: continue
            scale_k = (1.0 - sum(p[:4])) / sk
            for u in range(4, n): p[u] *= scale_k
            if sum(p[u] for u in Rz0) <= sum(p[u] for u in Az0): continue
            tested_w += 1
            val, cname = eval_block_candidates(n, adj, z0, z1, p, heavy_z=heavy_z)
            if val < min_v:
                min_v = val
                worst = (idx, val, cname, [round(x,4) for x in p])
            if val < -1e-9:
                fails += 1
    print(f"heavy_z={heavy_z}: {tested_w} strict-subcase weightings, fails={fails}, min Phi/p(P)={min_v:.6f}, worst={worst}")
