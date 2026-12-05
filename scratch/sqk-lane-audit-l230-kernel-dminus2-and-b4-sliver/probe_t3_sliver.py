import random
from fractions import Fraction

def closed_out(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return res

def two_out(adj, S):
    return closed_out(adj, closed_out(adj, S))

def is_indep(adj, S):
    for u in S:
        if adj[u] & S:
            return False
    return True

def is_qk(adj, n, S):
    return is_indep(adj, S) and len(two_out(adj, S)) == n

def check_alpha2(adj, n):
    non_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                non_adj[u].add(v)
                non_adj[v].add(u)
    for u in range(n):
        for v in non_adj[u]:
            if v > u:
                if non_adj[u] & non_adj[v]:
                    return False
    return True

def build_sliver_graph(rng, n_ak=2, n_r=3, n_s=3):
    n = 4 + 1 + n_ak + n_r + n_s
    z0 = 4
    AK = list(range(5, 5 + n_ak))
    R0 = list(range(5 + n_ak, 5 + n_ak + n_r))
    S0 = list(range(5 + n_ak + n_r, n))
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i + 1) % 4)
    for k in range(4, n):
        for b in range(4):
            adj[k].add(b)
    for a in AK:
        adj[z0].add(a)
    for r in R0:
        adj[r].add(z0)
    for i in range(len(S0)):
        for j in range(i + 1, len(S0)):
            u, v = S0[i], S0[j]
            if (j - i) % 2 == 1:
                adj[u].add(v)
            else:
                adj[v].add(u)
    for i in range(len(R0)):
        for j in range(i + 1, len(R0)):
            u, v = R0[i], R0[j]
            if (j - i) % 2 == 1:
                adj[u].add(v)
            else:
                adj[v].add(u)
    for r in R0:
        for s in S0:
            rv = rng.random()
            if rv < 0.30:
                adj[s].add(r)
            elif rv < 0.38:
                adj[r].add(s)
    for s in S0:
        if not any(r in adj[s] for r in R0):
            r_pick = rng.choice(R0)
            adj[r_pick].discard(s)
            adj[s].add(r_pick)
    for i in range(len(AK)):
        for j in range(i + 1, len(AK)):
            u, v = AK[i], AK[j]
            if (j - i) % 2 == 1:
                adj[u].add(v)
            else:
                adj[v].add(u)
    # Make z0 2-reach all of R0 and S0 via AK[0] (and AK[0] -> all R0 U S0, or split)
    for v in R0 + S0:
        adj[AK[0]].add(v)
    # Ensure every a in AK has an arc to R0 (so a 2-reaches z0)
    for a in AK:
        if not (adj[a] & set(R0)):
            adj[a].add(rng.choice(R0))
    # Ensure every r in R0 and s in S0 reaches AK[0] (in 1 step or via another vertex)
    for r in R0:
        adj[r].add(AK[0])
    for s in S0:
        adj[s].add(AK[0])
    for a in AK:
        if a == AK[0]: continue
        for r in R0:
            if r in adj[a]: continue
            if rng.random() < 0.4:
                adj[a].add(r)
            elif rng.random() < 0.7:
                adj[r].add(a)
        for s in S0:
            if s in adj[a]: continue
            if rng.random() < 0.4:
                adj[a].add(s)
            elif rng.random() < 0.7:
                adj[s].add(a)
    for a in AK:
        for r in R0:
            for s in S0:
                if (r not in adj[s] and s not in adj[r] and
                    a not in adj[r] and r not in adj[a] and
                    a not in adj[s] and s not in adj[a]):
                    if rng.random() < 0.5:
                        adj[a].add(r)
                    else:
                        adj[a].add(s)
    if not check_alpha2(adj, n):
        return None
    for v in range(n):
        if not any(v in adj[u] for u in range(n)):
            return None
    for k in range(4, n):
        if len(two_out(adj, {k})) != n:
            return None
    for b in range(4):
        if len(two_out(adj, {b})) == n:
            return None
    return n, adj, z0, AK, R0, S0

rng = random.Random(42)
built = 0
sliver_cnt = 0
min_cov_best = Fraction(1, 1)
min_cov_z0s_ne = Fraction(1, 1)
min_cov_ne_only = Fraction(1, 1)

for _ in range(500):
    res = build_sliver_graph(rng, n_ak=3, n_r=3, n_s=3)
    if res is None:
        continue
    n, adj, z0, AK, R0, S0 = res
    built += 1
    ne_pairs = [(r, s) for r in R0 for s in S0 if s not in adj[r] and r not in adj[s]]
    sr_pairs = [(r, s) for r in R0 for s in S0 if r in adj[s]]
    rs_pairs = [(r, s) for r in R0 for s in S0 if s in adj[r]]
    tot = len(R0) * len(S0)
    f_ne = Fraction(len(ne_pairs), tot)
    f_sr = Fraction(len(sr_pairs), tot)
    f_rs = Fraction(len(rs_pairs), tot)
    if not (f_ne > 0 and f_sr < Fraction(1, 2) and f_rs < f_sr):
        continue
    sliver_cnt += 1

    for (wB, wAK, wR, wS) in [
        (Fraction(0), Fraction(1, 5), Fraction(2, 5), Fraction(2, 5)),
        (Fraction(49, 100), Fraction(1, 100), Fraction(25, 100), Fraction(25, 100)),
        (Fraction(4, 10), Fraction(2, 10), Fraction(3, 10), Fraction(1, 10)),
        (Fraction(3, 10), Fraction(1, 10), Fraction(4, 10), Fraction(2, 10)),
        (Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
    ]:
        p = {v: Fraction(0) for v in range(n)}
        for b in range(4): p[b] = wB / 4
        for a in AK: p[a] = wAK / len(AK)
        for r in R0: p[r] = wR / len(R0)
        for s in S0: p[s] = wS / len(S0)

        def cov_p(Q):
            c = closed_out(adj, Q)
            return sum(p[v] for v in c)

        c_z0s = sum(cov_p({z0, s}) for s in S0) / len(S0)
        c_ne = sum(cov_p({r, s}) for (r, s) in ne_pairs) / len(ne_pairs)
        c_ak = sum(cov_p({a}) for a in AK) / len(AK)
        c_r0 = sum(cov_p({r}) for r in R0) / len(R0)
        c_s0 = sum(cov_p({s}) for s in S0) / len(S0)

        best = max(
            (c_z0s + c_ne) / 2,
            (c_z0s + c_ak) / 2,
            (c_z0s + c_r0) / 2,
            (c_z0s + c_s0) / 2,
            c_ne,
            (c_ne + c_ak) / 2,
        )
        if best < min_cov_best:
            min_cov_best = best
        if (c_z0s + c_ne) / 2 < min_cov_z0s_ne:
            min_cov_z0s_ne = (c_z0s + c_ne) / 2
        if c_ne < min_cov_ne_only:
            min_cov_ne_only = c_ne

print(f"Built {built} strict graphs, {sliver_cnt} in the sliver (f_NE>0, f_SR<1/2, f_RS<f_SR)")
print(f"Min best M-safe P-coverage:       {float(min_cov_best):.6f} ({min_cov_best})")
print(f"Min (1/2 z0s + 1/2 NE) coverage:  {float(min_cov_z0s_ne):.6f} ({min_cov_z0s_ne})")
print(f"Min NE-only coverage:             {float(min_cov_ne_only):.6f} ({min_cov_ne_only})")
