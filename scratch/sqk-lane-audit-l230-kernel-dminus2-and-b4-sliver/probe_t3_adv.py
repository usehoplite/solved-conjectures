import random
from fractions import Fraction

def closed_out(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return res

def two_out(adj, S):
    return closed_out(adj, closed_out(adj, S))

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

def build_hard_sliver_graph(rng, n_ak=3, n_r=3, n_s=3):
    """
    Adversarial strict |B|=4 C4-proxy-cycle digraph (alpha<=2, source-free):
    - B = {0, 1, 2, 3}, 0->1->2->3->0, non-edges (0,2), (1,3).
    - z0 = 4 (in M!): z0 -> {0, 1, 2, 3} U AK, R0 -> z0, z0 non-adj S0.
    - NO digons anywhere in K!
    - Minimal K -> B arcs:
      Each r in R0 ONLY has r -> 0 (and 1,3 -> r? NO! 0,2 cannot -> r by Lem 3.1; 1,3 CAN -> r or r -> 1,3!).
      To be MOST adversarial for R0 and S0 covering B:
        - r in R0: r -> 0, 1 -> r, 3 -> r, (r, 2) non-edge? Wait: if (r, 2) non-edge and (r, s) non-edge,
          then (r, s, 2) requires s adjacent to 2!
        - Let's make 1 -> r, 3 -> r (so r does NOT cover 1, 2, 3, ONLY covers 0!), and s -> 2 (so s ONLY covers 2!),
          and 0 -> s, 1 -> s, 3 -> s? Wait: if 0 -> s and s -> r -> z0, then 0 -> s -> r is dist 2, 0 -> s -> r -> z0 is dist 3 (OK!),
          Wait: does 0 2-reach 3 via 0 -> s -> 3? No, 3 -> s!
          Does 1 2-reach 0 via 1 -> r -> 0?! YES!! So 1 -> r -> 0 is FORBIDDEN (would make 1 2-reach 0)!
      AHA! Look at that C4-proxy-cycle constraint:
      Since b_1 CANNOT 2-reach b_0: if r -> 0, then 1 CANNOT -> r! So r -> 1 (or non-edge)!
      Since b_3 CANNOT 2-reach b_2: if s -> 2, then 3 CANNOT -> s!
    Let's enforce exact C4-proxy-cycle + alpha<=2 + kings on K!
    """
    n = 4 + 1 + n_ak + n_r + n_s
    z0 = 4
    AK = list(range(5, 5 + n_ak))
    R0 = list(range(5 + n_ak, 5 + n_ak + n_r))
    S0 = list(range(5 + n_ak + n_r, n))
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i + 1) % 4)
    # z0 -> B U AK
    for b in range(4): adj[z0].add(b)
    for a in AK: adj[z0].add(a)
    for r in R0: adj[r].add(z0)

    # Minimal K -> B arcs that keep B non-kings and alpha<=2:
    # Put r -> {0, 1} and 3 -> r? Check: 3 -> r -> 0 (OK, 3->0 already), 3 -> r -> 1 (OK, 3->0->1 already),
    # 3 does NOT 2-reach 2! And r does NOT cover 2 or 3!
    # Put s -> {2, 3} and 1 -> s? Check: 1 -> s -> 2 (OK), 1 -> s -> 3 (OK), 1 does NOT 2-reach 0!
    # And s does NOT cover 0 or 1!
    # Check (r, 2) non-edge and (s, 0) non-edge:
    #   (r, s, 2): s -> 2, so OK!
    #   (r, s, 0): r -> 0, so OK!
    #   (r, 2, 0): r -> 0, so OK!
    #   (s, 0, 2): s -> 2, so OK!
    for r in R0:
        adj[r].add(0); adj[r].add(1)
        adj[3].add(r)
    for s in S0:
        adj[s].add(2); adj[s].add(3)
        adj[1].add(s)
    for a in AK:
        for b in range(4): adj[a].add(b)

    # Tournaments on S0, R0, AK (regular C3)
    for blk in [S0, R0, AK]:
        L = len(blk)
        for i in range(L):
            for j in range(i + 1, L):
                if (j - i) % 2 == 1: adj[blk[i]].add(blk[j])
                else: adj[blk[j]].add(blk[i])

    # Between R0 and S0: target f_SR = 1/3, f_RS = 0 or 1/9, f_NE = 5/9 or 2/3!
    # Each s in S0 has 1 arc s -> r (cycling) so s 2-reaches z0 and f_SR = 1/3 < 1/2!
    for i in range(n_s):
        adj[S0[i]].add(R0[i % n_r])
    # Optionally add 1 arc R0 -> S0 so f_RS = 1/9 < f_SR = 1/3, f_NE = 5/9!
    if rng.random() < 0.5:
        adj[R0[0]].add(S0[1 % n_s])

    # Between AK and R0 U S0: NO DIGONS!
    # To be MOST adversarial for {r, s} covering AK: orient MOST arcs AK -> R0/S0,
    # and just enough R0/S0 -> AK so r, s 2-reach AK (actually r -> z0 -> AK already 2-reaches AK!!
    # And s -> r -> z0 reaches z0, s needs to 2-reach AK: s -> a or s -> r -> a? Wait: r -> a lets s 2-reach a? No, s->r->a is dist 2!)
    for a in AK:
        for r in R0:
            if rng.random() < 0.7: adj[a].add(r)
            else: adj[r].add(a)
        for s in S0:
            if rng.random() < 0.7: adj[a].add(s)
            else: adj[s].add(a)
    # Ensure z0 2-reaches all of R0 and S0 via AK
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
    # Ensure I0={0,2}, I1={1,3} are NOT QKs
    if len(two_out(adj, {0, 2})) == n or len(two_out(adj, {1, 3})) == n:
        return None
    return n, adj, z0, AK, R0, S0

rng = random.Random(101)
built = 0
min_best = Fraction(1)
min_mix3 = Fraction(1)
worst_info = None

for _ in range(3000):
    res = build_hard_sliver_graph(rng, 3, 3, 3)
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
    built += 1
    # Test extreme adversarial weightings on P = B U AK U R0 U S0 (with z0 in M!)
    for (wB0, wB1, wB2, wB3, wAK, wR, wS) in [
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(49, 100), Fraction(1, 100), Fraction(25, 100), Fraction(25, 100)),
        (Fraction(0), Fraction(24, 100), Fraction(0), Fraction(25, 100), Fraction(1, 100), Fraction(30, 100), Fraction(20, 100)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 10), Fraction(6, 10), Fraction(3, 10)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(5, 10), Fraction(3, 10), Fraction(2, 10)),
        (Fraction(0), Fraction(0), Fraction(24, 100), Fraction(24, 100), Fraction(2, 100), Fraction(30, 100), Fraction(20, 100)),
    ]:
        p = {v: Fraction(0) for v in range(n)}
        p[0], p[1], p[2], p[3] = wB0, wB1, wB2, wB3
        for a in AK: p[a] = wAK / len(AK)
        for r in R0: p[r] = wR / len(R0)
        for s in S0: p[s] = wS / len(S0)

        def cov_p(Q):
            return sum(p[v] for v in closed_out(adj, Q))

        c_z0s = sum(cov_p({z0, s}) for s in S0) / len(S0)
        c_ne = sum(cov_p({r, s}) for (r, s) in ne_pairs) / len(ne_pairs)
        c_ak = sum(cov_p({a}) for a in AK) / len(AK)
        c_r0 = sum(cov_p({r}) for r in R0) / len(R0)
        c_s0 = sum(cov_p({s}) for s in S0) / len(S0)
        # Also symmetric K_P pair distribution!
        KP = AK + R0 + S0
        wKP = wAK + wR + wS
        if wKP > 0:
            c_kp_sym = Fraction(0)
            for u in KP:
                for v in KP:
                    wt = p[u] * p[v] / (wKP * wKP)
                    if wt == 0: continue
                    if u != v and v not in adj[u] and u not in adj[v]:
                        c_kp_sym += wt * cov_p({u, v})
                    else:
                        c_kp_sym += wt * (cov_p({u}) + cov_p({v})) / 2
        else:
            c_kp_sym = Fraction(0)

        # 3-way M-safe mix: (1/2) z0s + (1/2) max(c_ne, c_ak, c_kp_sym)
        m3 = max((c_z0s + c_ne) / 2, (c_z0s + c_ak) / 2, (c_z0s + c_kp_sym) / 2, c_kp_sym, c_ne)
        if m3 < min_mix3:
            min_mix3 = m3
            worst_info = (float(f_ne), float(f_sr), float(f_rs), float(c_z0s), float(c_ne), float(c_ak), float(c_kp_sym))

print(f"Built {built} hard oriented sliver graphs")
print(f"Min best M-safe P-coverage: {float(min_mix3):.6f} ({min_mix3})")
print(f"Worst case info (f_ne, f_sr, f_rs, c_z0s, c_ne, c_ak, c_kp_sym): {worst_info}")
