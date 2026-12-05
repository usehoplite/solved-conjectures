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

def eval_nu_KP(n, adj, K, P, p):
    """Lemma 3.2 on K_P with v*(u) chosen in S_P(u) = P \ N[u]."""
    KP = [u for u in K if u in P and p[u] > 0]
    pKP = sum(p[u] for u in KP)
    if pKP == 0:
        return Fraction(-1)
    pP = sum(p[v] for v in P)
    total = Fraction(0)
    for u in KP:
        # S_P(u) = P \ N[u]
        Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
        SPu = [w for w in P if w not in Nu and p[w] > 0]
        if not SPu:
            Q = (u,)
        else:
            best_v = max(SPu, key=lambda v: sum(p[w] for w in SPu if w == v or w in adj[v]))
            Q = (u, best_v)
        cov = sum(p[w] for w in n1_set(adj, Q) if w in P)
        total += p[u] * cov
    return total / pKP - pP / 2

def eval_blocking_pair(n, adj, z, P, p):
    """Q = {z, y*} where y* in S_P(z) = P \ N[z] maximizes coverage of S_P(z) (or all of P)."""
    pP = sum(p[v] for v in P)
    Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
    SPz = [w for w in P if w not in Nz and p[w] > 0]
    if not SPz:
        Q = (z,)
    else:
        best_y = max(SPz, key=lambda y: sum(p[w] for w in n1_set(adj, (z, y)) if w in P))
        Q = (z, best_y)
    cov = sum(p[w] for w in n1_set(adj, Q) if w in P)
    return cov - pP / 2

def generate_strict_instances(num_graphs=200):
    rng = random.Random(2026)
    graphs = []
    attempts = 0
    while len(graphs) < num_graphs and attempts < 80000:
        attempts += 1
        n = rng.choice([7, 8, 9, 10, 11])
        adj = [set() for _ in range(n)]
        for i in range(4):
            adj[i].add((i+1)%4)
            if rng.random() < 0.2:
                adj[(i+1)%4].add(i)
        # z0 = 4 blocks I0={0,2}; z1 = 5 (or 4) blocks I1={1,3}
        same_z = (rng.random() < 0.35)
        z0 = 4
        z1 = 4 if same_z else 5
        # z0 in K^(0)
        for b in range(4):
            if rng.random() < 0.7: adj[z0].add(b)
        if 0 not in adj[z0] and 2 not in adj[z0]: adj[z0].add(0)
        if 1 not in adj[z0] and 3 not in adj[z0]: adj[z0].add(1)
        if not same_z:
            for b in range(4):
                if rng.random() < 0.7: adj[z1].add(b)
            if 0 not in adj[z1] and 2 not in adj[z1]: adj[z1].add(2)
            if 1 not in adj[z1] and 3 not in adj[z1]: adj[z1].add(3)
        start_k = 5 if same_z else 6
        roles = {}
        for u in range(start_k, n):
            roles[u] = rng.choice(['K0', 'Keven', 'Kodd', 'Kboth'])
        for u in range(start_k, n):
            r = roles[u]
            if r == 'K0':
                for b in range(4):
                    if rng.random() < 0.65: adj[u].add(b)
                if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0,2]))
                if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1,3]))
            elif r == 'Keven':
                b_in = rng.choice([0, 2])
                adj[b_in].add(u)
                if rng.random() < 0.4: adj[2 - b_in].add(u)
                for b in [1, 3]:
                    if rng.random() < 0.65: adj[u].add(b)
                if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1,3]))
            elif r == 'Kodd':
                b_in = rng.choice([1, 3])
                adj[b_in].add(u)
                if rng.random() < 0.4: adj[4 - b_in].add(u)
                for b in [0, 2]:
                    if rng.random() < 0.65: adj[u].add(b)
                if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0,2]))
            else:
                adj[rng.choice([0, 2])].add(u)
                adj[rng.choice([1, 3])].add(u)
                if rng.random() < 0.3: adj[0].add(u); adj[2].add(u)
                if rng.random() < 0.3: adj[1].add(u); adj[3].add(u)
        # Arcs with z0, z1
        for u in range(start_k, n):
            if roles[u] in ('Keven', 'Kboth'):
                if rng.random() < 0.45: adj[z0].add(u)
            else:
                c = rng.choice([0, 0, 1, 2, 3])
                if c == 0: adj[u].add(z0)
                elif c == 1: adj[z0].add(u)
                elif c == 2: adj[u].add(z0); adj[z0].add(u)
            if not same_z:
                if roles[u] in ('Kodd', 'Kboth'):
                    if rng.random() < 0.45: adj[z1].add(u)
                else:
                    c = rng.choice([0, 0, 1, 2, 3])
                    if c == 0: adj[u].add(z1)
                    elif c == 1: adj[z1].add(u)
                    elif c == 2: adj[u].add(z1); adj[z1].add(u)
        if not same_z:
            c = rng.choice([0, 1, 2])
            if c == 0: adj[z0].add(z1)
            elif c == 1: adj[z1].add(z0)
        for u, v in combinations(range(start_k, n), 2):
            c = rng.choice([0, 0, 1, 1, 2, 3])
            if c == 0: adj[u].add(v)
            elif c == 1: adj[v].add(u)
            elif c == 2: adj[u].add(v); adj[v].add(u)
        ok, kings = check_alpha2_and_kings(n, adj)
        if not ok or kings != set(range(4, n)): continue
        if len(n2_set(adj, (0, 2))) == n or len(n2_set(adj, (1, 3))) == n: continue
        keven = {u for u in range(4, n) if (u in adj[0] or u in adj[2])}
        s0 = {u for u in range(4, n) if u != z0 and u not in adj[z0] and z0 not in adj[u]}
        if not (keven & s0): continue
        graphs.append((n, adj, z0, z1))
    return graphs

graphs = generate_strict_instances(120)
print(f"Generated {len(graphs)} strict graphs with I0,I1 not QK & K_even cap S(z0) != empty")

rng = random.Random(999)
fails_3cand = 0
strict_subcase_count = 0
worst_val = Fraction(10)
for idx, (n, adj, z0, z1) in enumerate(graphs):
    K = list(range(4, n))
    P = set(range(n))
    # Try 25 adversarial weightings per graph, biasing R_z0 > A_z0 and B_P close to 1/2
    Rz0 = [u for u in K if z0 in adj[u] and u not in adj[z0]]
    Az0 = [u for u in range(n) if u == z0 or u in adj[z0]]
    for w_trial in range(25):
        p = [Fraction(0)] * n
        # Put ~40-49% weight on B_P, rest on K_P with bias on Rz0 and S(z0)
        for b in range(4):
            p[b] = Fraction(rng.choice([0, 0, 1, 5, 10, 20]))
        for u in K:
            if u in Rz0:
                p[u] = Fraction(rng.choice([5, 10, 20, 30]))
            elif u in Az0:
                p[u] = Fraction(rng.choice([0, 0, 1, 2]))
            else:
                p[u] = Fraction(rng.choice([0, 5, 10, 20]))
        pB = sum(p[:4])
        pK = sum(p[4:])
        if pK == 0 or pB >= pK: continue
        pAz0 = sum(p[u] for u in Az0)
        pRz0 = sum(p[u] for u in Rz0)
        if pRz0 <= pAz0: continue
        strict_subcase_count += 1
        v_nu = eval_nu_KP(n, adj, K, P, p)
        v_z0 = eval_blocking_pair(n, adj, z0, P, p)
        v_z1 = eval_blocking_pair(n, adj, z1, P, p)
        best = max(v_nu, v_z0, v_z1)
        pP = pB + pK
        if best / pP < worst_val:
            worst_val = best / pP
        if best < 0:
            fails_3cand += 1
            if fails_3cand <= 3:
                print(f"FAIL on graph {idx}: v_nu={float(v_nu/pP):.4f}, v_z0={float(v_z0/pP):.4f}, v_z1={float(v_z1/pP):.4f}, p={[int(x) for x in p]}")
                print("  adj:", [sorted(s) for s in adj])

print(f"Strict subcase weightings tested: {strict_subcase_count}, fails of max(nu_KP, Q_z0, Q_z1): {fails_3cand}, worst margin/p(P): {float(worst_val):.5f}")
