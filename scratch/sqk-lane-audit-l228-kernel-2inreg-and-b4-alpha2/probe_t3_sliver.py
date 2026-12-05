import random
from fractions import Fraction

def build_sliver_graph(rng):
    n = rng.randint(9, 13)
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i + 1) % 4)
    for b in range(4):
        adj[4].add(b)
    rem = list(range(5, n))
    rng.shuffle(rem)
    nA = rng.randint(1, max(1, len(rem) - 2))
    nR = rng.randint(1, max(1, len(rem) - nA - 1))
    AK = rem[:nA]
    R = rem[nA:nA+nR]
    S = rem[nA+nR:]
    if not S:
        return None
    for u in AK:
        adj[4].add(u)
        if rng.random() < 0.2: adj[u].add(4)
    for u in R:
        adj[u].add(4)
    for i in range(len(S)):
        for j in range(i+1, len(S)):
            if rng.random() < 0.5:
                adj[S[i]].add(S[j])
            else:
                adj[S[j]].add(S[i])
    for u in AK + R + S:
        for b in range(4):
            if u in R and b in (0, 2):
                if rng.random() < 0.5:
                    adj[u].add(b)
            else:
                r_val = rng.random()
                if r_val < 0.45: adj[u].add(b)
                elif r_val < 0.8: adj[b].add(u)
    all_k = AK + R + S
    for i in range(len(all_k)):
        for j in range(i+1, len(all_k)):
            u, v = all_k[i], all_k[j]
            if u in S and v in S:
                continue
            if (u in R and v in S) or (u in S and v in R):
                r_val = rng.random()
                if r_val < 0.35:
                    pass
                elif r_val < 0.7:
                    adj[u].add(v)
                else:
                    adj[v].add(u)
            else:
                r_val = rng.random()
                if r_val < 0.2:
                    pass
                elif r_val < 0.6:
                    adj[u].add(v)
                else:
                    adj[v].add(u)
    for i in range(n):
        for j in range(i+1, n):
            if j in adj[i] or i in adj[j]: continue
            for k in range(j+1, n):
                if k in adj[i] or i in adj[k] or k in adj[j] or j in adj[k]: continue
                return None
    def n2(Sset):
        c1 = set(Sset)
        for u in Sset: c1.update(adj[u])
        c2 = set(c1)
        for u in c1: c2.update(adj[u])
        return c2
    for b in range(4):
        if len(n2({b})) == n: return None
    for k in range(4, n):
        if len(n2({k})) != n: return None
    if len(n2({0, 2})) == n or len(n2({1, 3})) == n:
        return None
    return n, adj, AK, R, S

rng = random.Random(2302026)
found = 0
sliver_hits = 0
for _ in range(4000):
    res = build_sliver_graph(rng)
    if res is None:
        continue
    found += 1
    n, adj, AK, R, S = res
    tot = len(R) * len(S)
    cSR = sum(1 for s in S for r in R if r in adj[s])
    cRS = sum(1 for s in S for r in R if s in adj[r])
    cNE = sum(1 for s in S for r in R if r not in adj[s] and s not in adj[r])
    fSR, fRS, fNE = cSR/tot, cRS/tot, cNE/tot
    if fNE > 0 and fSR + 0.25*fNE < 0.5 and fRS + 0.5*fNE < 0.5:
        sliver_hits += 1
        if sliver_hits <= 3:
            print(f"SLIVER HIT #{sliver_hits}: n={n} |AK|={len(AK)} |R|={len(R)} |S|={len(S)} fSR={fSR:.3f} fRS={fRS:.3f} fNE={fNE:.3f}")
print(f"Total valid strict graphs found: {found}, sliver hits: {sliver_hits}")
