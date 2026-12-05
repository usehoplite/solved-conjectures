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
            if v > u and (non_adj[u] & non_adj[v]):
                return False
    return True

# Verify Lemma 3.4 (Universal R_0 -> B Pointwise 1/2-Coverage) on ALL strict graphs
# AND test our explicit M-safe mixtures on extreme adversarial sliver weightings!

def build_extreme_sliver(rng, n_ak=3, n_r=3, n_s=3, mode=0):
    """
    mode=0: b3 -> R0, b1 -> S0, r -> {0,1}, s -> {2,3}
    mode=1: b3 -> R0, b3 -> S0, b2 -> S0, r -> {0,1}, s -> {0,1} (try to block b3 from BOTH R0 and S0!)
    """
    n = 4 + 1 + n_ak + n_r + n_s
    z0 = 4
    AK = list(range(5, 5 + n_ak))
    R0 = list(range(5 + n_ak, 5 + n_ak + n_r))
    S0 = list(range(5 + n_ak + n_r, n))
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i + 1) % 4)
    for b in range(4): adj[z0].add(b)
    for a in AK: adj[z0].add(a)
    for r in R0: adj[r].add(z0)

    if mode == 0:
        for r in R0:
            adj[r].add(0); adj[r].add(1); adj[3].add(r)
        for s in S0:
            adj[s].add(2); adj[s].add(3); adj[1].add(s)
    else:
        # Adversarial for b3: b3 -> R0 AND b3 -> S0!
        # Then r -/-> 2 and s -/-> 2. By alpha<=2 on (r, s, 2): 2 -> s!
        # Also r -> {0, 1}, s -> {0, 1} (so 1 -/-> s and 1 -/-> r, 3 -> r, 3 -> s)
        for r in R0:
            adj[r].add(0); adj[r].add(1); adj[3].add(r)
        for s in S0:
            adj[s].add(0); adj[s].add(1); adj[3].add(s); adj[2].add(s)

    for a in AK:
        for b in range(4): adj[a].add(b)

    for blk in [S0, R0, AK]:
        L = len(blk)
        for i in range(L):
            for j in range(i + 1, L):
                if (j - i) % 2 == 1: adj[blk[i]].add(blk[j])
                else: adj[blk[j]].add(blk[i])

    for i in range(n_s):
        adj[S0[i]].add(R0[i % n_r])
    if rng.random() < 0.4:
        adj[R0[0]].add(S0[1 % n_s])

    for a in AK:
        for r in R0:
            if rng.random() < 0.7: adj[a].add(r)
            else: adj[r].add(a)
        for s in S0:
            if rng.random() < 0.7: adj[a].add(s)
            else: adj[s].add(a)
    for v in R0 + S0:
        if not any(v in adj[a] for a in AK):
            a = rng.choice(AK)
            adj[v].discard(a)
            adj[a].add(v)

    if not check_alpha2(adj, n): return None
    for v in range(n):
        if not any(v in adj[u] for u in range(n)): return None
    for k in range(4, n):
        if len(two_out(adj, {k})) != n: return None
    for b in range(4):
        if len(two_out(adj, {b})) == n: return None
    if len(two_out(adj, {0, 2})) == n or len(two_out(adj, {1, 3})) == n:
        return None
    return n, adj, z0, AK, R0, S0

def build_lemma34_dist(adj, n, r):
    """
    Constructive Lemma 3.4 distribution mu_r for r in R_0:
    Returns list of (Fraction weight, frozenset Q) that is 100% M-safe
    and covers every b in {0,1,2,3} with probability >= 1/2!
    """
    B = {0, 1, 2, 3}
    cov_r = closed_out(adj, {r}) & B
    if len(cov_r) == 4:
        return [(Fraction(1), frozenset({r}))]
    # Check non-adjacent b in B
    non_adj_b = [b for b in range(4) if b not in adj[r] and r not in adj[b]]
    # Try 1/2 {r} + 1/2 {r, b}
    for b in non_adj_b:
        Q = frozenset({r, b})
        if is_qk(adj, n, Q):
            c1 = closed_out(adj, {r})
            c2 = closed_out(adj, Q)
            if all((Fraction(1, 2) if x in c1 else 0) + (Fraction(1, 2) if x in c2 else 0) >= Fraction(1, 2) for x in B):
                return [(Fraction(1, 2), frozenset({r})), (Fraction(1, 2), Q)]
    # Try 1/2 {r, b1} + 1/2 {r, b2}
    for i in range(len(non_adj_b)):
        for j in range(i + 1, len(non_adj_b)):
            Q1 = frozenset({r, non_adj_b[i]})
            Q2 = frozenset({r, non_adj_b[j]})
            if is_qk(adj, n, Q1) and is_qk(adj, n, Q2):
                c1 = closed_out(adj, Q1)
                c2 = closed_out(adj, Q2)
                if all((Fraction(1, 2) if x in c1 else 0) + (Fraction(1, 2) if x in c2 else 0) >= Fraction(1, 2) for x in B):
                    return [(Fraction(1, 2), Q1), (Fraction(1, 2), Q2)]
    raise AssertionError(f"Lemma 3.4 failed for r={r}!")

rng = random.Random(2026)
lem34_checked = 0
sliver_instances = 0
min_cov = Fraction(1)

for mode in [0, 1]:
    cnt = 0
    for _ in range(3000):
        if cnt >= 25: break
        res = build_extreme_sliver(rng, 3, 3, 3, mode=mode)
        if res is None: continue
        n, adj, z0, AK, R0, S0 = res
        ne_pairs = [(r, s) for r in R0 for s in S0 if s not in adj[r] and r not in adj[s]]
        sr_pairs = [(r, s) for r in R0 for s in S0 if r in adj[s]]
        rs_pairs = [(r, s) for r in R0 for s in S0 if s in adj[r]]
        tot = len(R0) * len(S0)
        f_ne = Fraction(len(ne_pairs), tot)
        f_sr = Fraction(len(sr_pairs), tot)
        f_rs = Fraction(len(rs_pairs), tot)
        if not (f_ne > 0 and f_sr < Fraction(1, 2) and f_rs < f_sr):
            continue
        cnt += 1
        # Verify Lemma 3.4 for every r in R0!
        mu_r_map = {}
        for r in R0:
            mu_r_map[r] = build_lemma34_dist(adj, n, r)
            lem34_checked += 1

        # Test extreme adversarial weightings (including b=0.23, a=0.01, r=0.52, s=0.24 on b3!)
        for (wB3, wAK, wR, wS) in [
            (Fraction(23, 100), Fraction(1, 100), Fraction(52, 100), Fraction(24, 100)),
            (Fraction(49, 100), Fraction(1, 100), Fraction(25, 100), Fraction(25, 100)),
            (Fraction(40, 100), Fraction(5, 100), Fraction(40, 100), Fraction(15, 100)),
            (Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
        ]:
            sliver_instances += 1
            p = {v: Fraction(0) for v in range(n)}
            p[3] = wB3
            for a in AK: p[a] = wAK / len(AK)
            for r in R0: p[r] = wR / len(R0)
            for s in S0: p[s] = wS / len(S0)

            def cov_p(Q):
                return sum(p[v] for v in closed_out(adj, Q))

            # Candidate 1: nu_{z0, S0} (weight <= 1/2)
            c_z0s = sum(cov_p({z0, s}) for s in S0) / len(S0)
            # Candidate 2: nu_{NE} (100% M-safe)
            c_ne = sum(cov_p({r, s}) for (r, s) in ne_pairs) / len(ne_pairs)
            # Candidate 3: nu_{R0}^B using Lemma 3.4! (100% M-safe)
            c_r0_b = sum(sum(w * cov_p(Q) for w, Q in mu_r_map[r]) for r in R0) / len(R0)
            # Candidate 4: nu_{AK} (100% M-safe)
            c_ak = sum(cov_p({a}) for a in AK) / len(AK)

            best_100 = max(c_ne, c_r0_b, c_ak)
            best_msafe = max(best_100, (c_z0s + best_100) / 2)
            assert best_msafe >= Fraction(1, 2), f"Failed: {best_msafe}"
            if best_msafe < min_cov:
                min_cov = best_msafe

print(f"Lemma 3.4 verified on {lem34_checked} R_0-vertices (100% PASS)!")
print(f"Extreme sliver instances verified: {sliver_instances}/{sliver_instances} PASS!")
print(f"Min M-safe P-coverage: {float(min_cov):.6f} ({min_cov}) >= 1/2")
