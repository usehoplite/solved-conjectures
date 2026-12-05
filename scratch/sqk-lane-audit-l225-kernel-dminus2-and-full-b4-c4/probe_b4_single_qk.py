from itertools import combinations
from fractions import Fraction
import random

def check_alpha2_and_kings(n, adj):
    for a, b, c in combinations(range(n), 3):
        if (b not in adj[a] and a not in adj[b] and
            c not in adj[a] and a not in adj[c] and
            c not in adj[b] and b not in adj[c]):
            return False, None
    kings = set()
    for v in range(n):
        s1 = {v} | adj[v]
        s2 = set(s1)
        for u in s1: s2 |= adj[u]
        if len(s2) == n:
            kings.add(v)
    return True, kings

def n1_set(adj, Q):
    s = set(Q)
    for u in Q: s |= adj[u]
    return s

def n2_set(adj, Q):
    s1 = n1_set(adj, Q)
    s2 = set(s1)
    for u in s1: s2 |= adj[u]
    return s2

def get_qks(n, adj):
    qks = []
    for v in range(n):
        if len(n2_set(adj, (v,))) == n:
            qks.append((v,))
    for u, v in combinations(range(n), 2):
        if v not in adj[u] and u not in adj[v]:
            if len(n2_set(adj, (u, v))) == n:
                qks.append((u, v))
    return qks

def solve_min_max_cov(n, adj, qks):
    # Use multiplicative weights to find adversarial p on V (P=V, M=empty) with p(B) < p(V)/2
    # trying to minimize max_{Q in qks} p(N+[Q]) / p(V)
    covs = [n1_set(adj, Q) for Q in qks]
    # Start with weights
    w = [1.0] * n
    best_ratio = 1.0
    best_w = None
    for step in range(400):
        # normalize
        s = sum(w)
        w = [x / s for x in w]
        # enforce p(B) <= 0.49
        sb = sum(w[:4])
        if sb > 0.49:
            scale_b = 0.49 / sb
            scale_k = 0.51 / (1.0 - sb)
            w = [w[i]*scale_b if i < 4 else w[i]*scale_k for i in range(n)]
        # find worst (max) QK
        mx = -1.0
        mx_idx = -1
        for idx, c in enumerate(covs):
            val = sum(w[v] for v in c)
            if val > mx:
                mx = val
                mx_idx = idx
        if mx < best_ratio:
            best_ratio = mx
            best_w = list(w)
        # decrease weight on covered vertices of mx_idx
        eta = 0.15 / (1 + step * 0.02)
        for v in covs[mx_idx]:
            w[v] *= (1.0 - eta)
        for v in range(n):
            if v not in covs[mx_idx]:
                w[v] *= (1.0 + eta)
    return best_ratio, best_w

rng = random.Random(12345)
min_overall = 1.0
tested = 0
for trial in range(5000):
    n = rng.choice([8, 9, 10, 11])
    adj = [set() for _ in range(n)]
    # C4 on B={0,1,2,3}
    for i in range(4):
        adj[i].add((i+1)%4)
        if rng.random() < 0.15:
            adj[(i+1)%4].add(i)
    # Build K = {4..n-1} with z0=4 blocking I0={0,2}
    # Partition K into z0=4, K_even, K_odd, K0_other
    # z0=4 in K^(0)
    for b in range(4):
        if rng.random() < 0.75: adj[4].add(b)
    if 0 not in adj[4] and 2 not in adj[4]: adj[4].add(0)
    if 1 not in adj[4] and 3 not in adj[4]: adj[4].add(1)
    # Assign roles to 5..n-1
    roles = {}
    for u in range(5, n):
        roles[u] = rng.choice(['K0', 'Keven', 'Kodd', 'Kboth'])
    for u in range(5, n):
        r = roles[u]
        if r == 'K0':
            for b in range(4):
                if rng.random() < 0.7: adj[u].add(b)
        elif r == 'Keven':
            b_in = rng.choice([0, 2])
            adj[b_in].add(u)
            if rng.random() < 0.3: adj[2 - b_in].add(u)
            for b in [1, 3]:
                if rng.random() < 0.7: adj[u].add(b)
        elif r == 'Kodd':
            b_in = rng.choice([1, 3])
            adj[b_in].add(u)
            if rng.random() < 0.3: adj[4 - b_in].add(u)
            for b in [0, 2]:
                if rng.random() < 0.7: adj[u].add(b)
        else:
            adj[rng.choice([0, 2])].add(u)
            adj[rng.choice([1, 3])].add(u)
            for b in range(4):
                if b not in [x for x in range(4) if u in adj[x]] and rng.random() < 0.4:
                    adj[u].add(b)
    # Arcs inside K: prevent Keven/Kboth -> 4 so 4 not in N^2[I0]
    for u in range(5, n):
        if roles[u] in ('Keven', 'Kboth'):
            # either 4->u or non-adj
            if rng.random() < 0.5:
                adj[4].add(u)
        else:
            c = rng.choice([0, 1, 2, 3])
            if c == 0: adj[u].add(4)
            elif c == 1: adj[4].add(u)
            elif c == 2: adj[u].add(4); adj[4].add(u)
    for u, v in combinations(range(5, n), 2):
        c = rng.choice([0, 1, 2, 3, 4])
        if c in (0, 1): adj[u].add(v)
        elif c in (2, 3): adj[v].add(u)
        # else non-adj
    ok, kings = check_alpha2_and_kings(n, adj)
    if not ok or kings != set(range(4, n)): continue
    if len(n2_set(adj, (0, 2))) == n or len(n2_set(adj, (1, 3))) == n: continue
    # Check K_even cap S(4) != empty
    keven = {u for u in range(4, n) if (u in adj[0] or u in adj[2])}
    s4 = {u for u in range(4, n) if u != 4 and u not in adj[4] and 4 not in adj[u]}
    if not (keven & s4): continue
    tested += 1
    qks = get_qks(n, adj)
    ratio, bw = solve_min_max_cov(n, adj, qks)
    if ratio < min_overall:
        min_overall = ratio
        print(f"New min single-QK ratio={ratio:.5f} at n={n}, |QKs|={len(qks)}, w={[round(x,3) for x in bw]}")
        if ratio < 0.50:
            print("  FOUND < 0.50! adj:", [sorted(s) for s in adj])
print(f"Tested {tested} strict remaining-subcase graphs. Min single-QK ratio = {min_overall:.5f}")
