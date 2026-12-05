from itertools import combinations
from fractions import Fraction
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

def check_alpha2_and_kings(n, adj):
    for a, b, c in combinations(range(n), 3):
        if (b not in adj[a] and a not in adj[b] and
            c not in adj[a] and a not in adj[c] and
            c not in adj[b] and b not in adj[c]):
            return False, None
    kings = set()
    for v in range(n):
        if len(n2_set(adj, (v,))) == n:
            kings.add(v)
    return True, kings

def continuous_eval(n, adj, z0, z1, p):
    """
    Evaluate the CONTINUOUS-LIMIT (blowing up each K_P vertex into an infinite regular tournament,
    so self-coverage p(u)^2 term vanishes!) coverage of our closed-form heavy-M-safe candidates:
      1. nu_KP: E[p(N+[I_u])] >= (1/2) p(K_P) + (1/p(K_P)) sum_{u in K_P} p(u) [p(N+[u] cap B) + 1/2 p(S(u) cap B)]
      2. For z in {z0, z1} (assuming z in M, so max weight 1/2 on z!):
         - mu1(z): E_{y in S_P(z)} [p(N+[{z,y}])] (using 1/2 on S_P(z) internal)
         - best_z(z): max_{b in B cap S_P(z)} p(N+[{z,b}]) (actually valid for any b in B cap S_P(z)!)
         - 50/50 mix of mu1(z) with nu_KP
         - 50/50 mix of best_z(z) with nu_KP
         - 50/50 mix of mu1(z) with nu_{R_z}
         - 50/50 mix of best_z(z) with nu_{R_z}
    """
    P = [v for v in range(n) if p[v] > 0]
    K = [v for v in range(4, n) if v not in (z0, z1)] # suppose z0, z1 in M!
    pP = sum(p[v] for v in P)
    pK = sum(p[u] for u in K)
    if pK <= 0:
        return 1.0
    # 1. nu_KP continuous lower bound
    nu_KP_val = 0.5 * pK
    for u in K:
        if p[u] == 0: continue
        Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
        b_cov = sum(p[b] for b in range(4) if b in adj[u]) + 0.5 * sum(p[b] for b in range(4) if b not in Nu)
        nu_KP_val += (p[u] / pK) * b_cov

    best = nu_KP_val - 0.5 * pP

    for z in (z0, z1):
        Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
        Az = [v for v in range(n) if v in adj[z] and v not in (z0, z1)]
        Sz = [v for v in range(n) if v not in Nz and v not in (z0, z1)]
        Rz = [v for v in range(n) if z in adj[v] and v not in adj[z] and v not in (z0, z1)]
        pA = sum(p[v] for v in Az)
        pS = sum(p[v] for v in Sz)
        pR = sum(p[v] for v in Rz)
        # mu1(z): average over y in Sz of N+[{z,y}] (in continuous limit: pA + 0.5*pS + cross(Sz -> Rz))
        if pS > 0:
            cross_SR = sum(p[y] * sum(p[r] for r in Rz if r in adj[y]) for y in Sz) / pS
            mu1_val = pA + 0.5 * pS + cross_SR
            # also best single y in Sz (for y in B cap Sz, y is a single vertex so covers itself + out-neighbors!)
            best_y_val = mu1_val
            for y in Sz:
                if y < 4:
                    cov_y = sum(p[v] for v in n1_set(adj, (z, y)) if v not in (z0, z1))
                    if cov_y > best_y_val:
                        best_y_val = cov_y
        else:
            mu1_val = pA
            best_y_val = pA

        # 50/50 with nu_KP
        best = max(best, 0.5 * (best_y_val + nu_KP_val) - 0.5 * pP)

        # nu_{Rz} continuous lower bound
        if pR > 0:
            nu_R_val = 0.5 * pR
            for r in Rz:
                if p[r] == 0: continue
                Nr = {r} | adj[r] | {w for w in range(n) if r in adj[w]}
                other_cov = (sum(p[w] for w in range(n) if w not in Rz and w not in (z0, z1) and w in adj[r])
                             + 0.5 * sum(p[w] for w in range(n) if w not in Rz and w not in (z0, z1) and w not in Nr))
                nu_R_val += (p[r] / pR) * other_cov
            best = max(best, 0.5 * (best_y_val + nu_R_val) - 0.5 * pP)
            best = max(best, nu_R_val - 0.5 * pP)

    return best / pP

# Adversarial search: construct worst-case 10-vertex graphs and optimize p using coordinate descent
rng = random.Random(777)
min_val = 1.0
worst_info = None
tested = 0
for trial in range(15000):
    n = 10
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i+1)%4)
    z0, z1 = 4, 5
    for z in (z0, z1):
        for b in range(4):
            if rng.random() < 0.65: adj[z].add(b)
        if 0 not in adj[z] and 2 not in adj[z]: adj[z].add(rng.choice([0,2]))
        if 1 not in adj[z] and 3 not in adj[z]: adj[z].add(rng.choice([1,3]))
    roles = {u: rng.choice(['K0', 'Keven', 'Kodd', 'Kboth']) for u in range(6, n)}
    for u, r in roles.items():
        if r == 'K0':
            for b in range(4):
                if rng.random() < 0.6: adj[u].add(b)
            if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0,2]))
            if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1,3]))
        elif r == 'Keven':
            adj[rng.choice([0,2])].add(u)
            if rng.random() < 0.5: adj[0].add(u); adj[2].add(u)
            for b in [1,3]:
                if rng.random() < 0.6: adj[u].add(b)
            if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1,3]))
        elif r == 'Kodd':
            adj[rng.choice([1,3])].add(u)
            if rng.random() < 0.5: adj[1].add(u); adj[3].add(u)
            for b in [0,2]:
                if rng.random() < 0.6: adj[u].add(b)
            if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0,2]))
        else:
            adj[rng.choice([0,2])].add(u)
            adj[rng.choice([1,3])].add(u)
            if rng.random() < 0.5: adj[0].add(u); adj[2].add(u)
            if rng.random() < 0.5: adj[1].add(u); adj[3].add(u)
    for u in range(6, n):
        if roles[u] in ('Keven', 'Kboth'):
            if rng.random() < 0.35: adj[z0].add(u)
        else:
            c = rng.choice([0, 0, 1, 2])
            if c == 0: adj[u].add(z0)
            elif c == 1: adj[z0].add(u)
        if roles[u] in ('Kodd', 'Kboth'):
            if rng.random() < 0.35: adj[z1].add(u)
        else:
            c = rng.choice([0, 0, 1, 2])
            if c == 0: adj[u].add(z1)
            elif c == 1: adj[z1].add(u)
    adj[z0].add(z1)
    for u, v in combinations(range(6, n), 2):
        c = rng.choice([0, 1, 2])
        if c == 0: adj[u].add(v)
        elif c == 1: adj[v].add(u)
    ok, kings = check_alpha2_and_kings(n, adj)
    if not ok or kings != set(range(4, n)): continue
    if len(n2_set(adj, (0,2))) == n or len(n2_set(adj, (1,3))) == n: continue
    tested += 1
    # Try 30 random weightings with p(B) close to 0.499 and p[z0]=p[z1]=0
    for _ in range(30):
        p = [0.0] * n
        for b in range(4): p[b] = rng.choice([0.0, 0.0, 0.1, 0.25, 0.49])
        sb = sum(p[:4])
        if sb == 0: p[0] = 0.49; sb = 0.49
        scale_b = rng.uniform(0.35, 0.499) / sb
        for b in range(4): p[b] *= scale_b
        for u in range(6, n): p[u] = rng.choice([0.0, 0.1, 0.3, 1.0])
        sk = sum(p[6:])
        if sk == 0: continue
        scale_k = (1.0 - sum(p[:4])) / sk
        for u in range(6, n): p[u] *= scale_k
        val = continuous_eval(n, adj, z0, z1, p)
        if val < min_val:
            min_val = val
            worst_info = (val, [round(x, 4) for x in p], [sorted(s) for s in adj])

print(f"Tested {tested} graphs x 30 adversarial continuous weightings. Min value = {min_val:.6f}")
if worst_info and min_val < 0.01:
    print("Worst case:", worst_info)
