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

def phi_dist(adj, dist, P, M, p, m):
    """Exact Fraction Phi(mu) = E[p(N+[Q]) - m(Q)] - p(P)/2 + m(M)/2."""
    pP = sum(p[v] for v in P)
    mM = sum(m[v] for v in M)
    exp_val = Fraction(0)
    tot_w = Fraction(0)
    for Q, prob in dist:
        tot_w += prob
        cov = n1_set(adj, Q)
        val = sum(p[v] for v in cov if v in P) - sum(m[v] for v in Q if v in M)
        exp_val += prob * val
    assert tot_w == 1
    return exp_val - pP / 2 + mM / 2

def build_nu_subset(n, adj, X, P, p):
    """Lemma 3.2 distribution on X <= K_P with v*(u) in S_P(u) = P \ N[u]."""
    Xp = [u for u in X if u in P and p[u] > 0]
    pX = sum(p[u] for u in Xp)
    if pX == 0:
        return None
    dist = []
    for u in Xp:
        Nu = {u} | adj[u] | {w for w in range(n) if u in adj[w]}
        SPu = [w for w in P if w not in Nu and p[w] > 0]
        if not SPu:
            Q = (u,)
        else:
            best_v = max(SPu, key=lambda v: sum(p[w] for w in SPu if w == v or w in adj[v]))
            Q = (u, best_v)
        dist.append((Q, p[u] / pX))
    return dist

def build_mu1_z(n, adj, z, P, p):
    """Distribution on {z, y} for y in S_P(z) weighted by p(y)/p(S_P(z)), or {(z,):1}."""
    Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
    SPz = [w for w in P if w not in Nz and p[w] > 0]
    pS = sum(p[w] for w in SPz)
    if pS == 0:
        return [((z,), Fraction(1))]
    return [((z, y), p[y] / pS) for y in SPz]

def build_best_z_pair(n, adj, z, P, p):
    Nz = {z} | adj[z] | {w for w in range(n) if z in adj[w]}
    SPz = [w for w in P if w not in Nz and p[w] > 0]
    if not SPz:
        return [((z,), Fraction(1))]
    best_y = max(SPz, key=lambda y: sum(p[w] for w in n1_set(adj, (z, y)) if w in P))
    return [((z, best_y), Fraction(1))]

def mix_5050(d1, d2):
    return [(Q, prob / 2) for Q, prob in d1] + [(Q, prob / 2) for Q, prob in d2]

def test_candidates():
    rng = random.Random(202605)
    tested_zeroM = 0
    tested_heavyM = 0
    fails_zeroM = 0
    fails_heavyM = 0
    min_zeroM = Fraction(10)
    min_heavyM = Fraction(10)

    for attempt in range(40000):
        if tested_zeroM >= 300 and tested_heavyM >= 300:
            break
        n = rng.choice([8, 9, 10, 11])
        adj = [set() for _ in range(n)]
        for i in range(4):
            adj[i].add((i+1)%4)
            if rng.random() < 0.2:
                adj[(i+1)%4].add(i)
        same_z = (rng.random() < 0.35)
        z0 = 4
        z1 = 4 if same_z else 5
        for z in ({z0, z1}):
            for b in range(4):
                if rng.random() < 0.7: adj[z].add(b)
            if 0 not in adj[z] and 2 not in adj[z]: adj[z].add(rng.choice([0,2]))
            if 1 not in adj[z] and 3 not in adj[z]: adj[z].add(rng.choice([1,3]))
        start_k = 5 if same_z else 6
        roles = {u: rng.choice(['K0', 'Keven', 'Kodd', 'Kboth']) for u in range(start_k, n)}
        for u, r in roles.items():
            if r == 'K0':
                for b in range(4):
                    if rng.random() < 0.65: adj[u].add(b)
                if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0,2]))
                if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1,3]))
            elif r == 'Keven':
                b_in = rng.choice([0, 2]); adj[b_in].add(u)
                if rng.random() < 0.4: adj[2 - b_in].add(u)
                for b in [1, 3]:
                    if rng.random() < 0.65: adj[u].add(b)
                if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1,3]))
            elif r == 'Kodd':
                b_in = rng.choice([1, 3]); adj[b_in].add(u)
                if rng.random() < 0.4: adj[4 - b_in].add(u)
                for b in [0, 2]:
                    if rng.random() < 0.65: adj[u].add(b)
                if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0,2]))
            else:
                adj[rng.choice([0, 2])].add(u)
                adj[rng.choice([1, 3])].add(u)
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
        Rz0 = [u for u in range(4, n) if z0 in adj[u] and u not in adj[z0]]
        Az0 = [u for u in range(n) if u == z0 or u in adj[z0]]
        if not Rz0: continue

        # Mode 1: zero-M (P = V, M = empty) with p(B) < p(P)/2 and p(Rz0) > p(Az0)
        for mode in ('zeroM', 'heavyM'):
            if mode == 'zeroM' and tested_zeroM >= 300: continue
            if mode == 'heavyM' and tested_heavyM >= 300: continue
            if mode == 'zeroM':
                M = set()
                P = set(range(n))
            else:
                # Put z0 (and maybe z1, plus a B vertex) in M with HUGE weight!
                M = {z0}
                if not same_z and rng.random() < 0.5: M.add(z1)
                if rng.random() < 0.3: M.add(rng.choice([0,1,2,3]))
                P = set(range(n)) - M
            p = [Fraction(0)] * n
            m = [Fraction(0)] * n
            for v in M:
                m[v] = Fraction(10**6)
            for v in P:
                if v < 4:
                    p[v] = Fraction(rng.choice([0, 1, 5, 15, 25]))
                elif v in Rz0:
                    p[v] = Fraction(rng.choice([10, 20, 30, 40]))
                elif v in Az0:
                    p[v] = Fraction(rng.choice([0, 0, 1, 2]))
                else:
                    p[v] = Fraction(rng.choice([5, 10, 20, 30]))
            pP = sum(p[v] for v in P)
            pB = sum(p[v] for v in P if v < 4)
            if pP == 0 or 2 * pB >= pP: continue
            pRz0 = sum(p[v] for v in Rz0 if v in P)
            pAz0 = sum(p[v] for v in Az0 if v in P)
            if pRz0 <= pAz0: continue

            # Build closed-form candidates
            K = set(range(4, n))
            nu_KP = build_nu_subset(n, adj, K, P, p)
            cands = [nu_KP]
            for z in ({z0, z1}):
                mu1 = build_mu1_z(n, adj, z, P, p)
                bz = build_best_z_pair(n, adj, z, P, p)
                Rz = [u for u in K if z in adj[u] and u not in adj[z]]
                nu_R = build_nu_subset(n, adj, Rz, P, p)
                if z not in M:
                    cands.append(bz)
                    cands.append(mu1)
                else:
                    # Heavy-M safe 50/50 mixes with nu_KP and nu_R!
                    cands.append(mix_5050(bz, nu_KP))
                    cands.append(mix_5050(mu1, nu_KP))
                    if nu_R is not None:
                        cands.append(mix_5050(bz, nu_R))
                        cands.append(mix_5050(mu1, nu_R))
            best_phi = max(phi_dist(adj, d, P, M, p, m) for d in cands if d is not None)
            if mode == 'zeroM':
                tested_zeroM += 1
                if best_phi / pP < min_zeroM: min_zeroM = best_phi / pP
                if best_phi < 0: fails_zeroM += 1
            else:
                tested_heavyM += 1
                if best_phi / pP < min_heavyM: min_heavyM = best_phi / pP
                if best_phi < 0: fails_heavyM += 1

    print(f"zeroM:  {tested_zeroM} tested, {fails_zeroM} fails, min Phi/p(P) = {float(min_zeroM):.5f}")
    print(f"heavyM: {tested_heavyM} tested, {fails_heavyM} fails, min Phi/p(P) = {float(min_heavyM):.5f}")

test_candidates()
