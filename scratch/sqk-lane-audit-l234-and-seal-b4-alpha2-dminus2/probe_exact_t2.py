import random
from fractions import Fraction
from probe_seal_t2 import build_adversarial_remaining, n_plus_closed, n_plus2_closed, has_alpha_le_2

def build_structured_qks(n, adj, z0=4, z1=None):
    V = set(range(n))
    B = {0, 1, 2, 3}
    K = V - B
    if z1 is None:
        # find blocking king of I1={1,3}
        n2_1 = n_plus2_closed(adj, {1, 3})
        blk1 = [u for u in K if u not in n2_1]
        z1 = blk1[0]

    def n0(u, U):
        return [v for v in U if v != u and v not in adj[u] and u not in adj[v]]

    # Structured z0-avoiding QKs:
    # 1. {u} and {u, v} for u in K\{z0}, v in N0(u) cap (V\{z0})
    #    (Notice this ALREADY includes {z1, v} for v in N0(z1), Q*_z1, Q*_r, AND all I_u!)
    av_qks = []
    P = V - {z0}
    for u in K - {z0}:
        av_qks.append(frozenset([u]))
        for v in n0(u, P):
            av_qks.append(frozenset([u, v]))
    av_qks = list(set(av_qks))

    # Structured z0-hitting QKs:
    # 2. {z0} and {z0, v} for v in N0(z0) cap P
    hit_qks = [frozenset([z0])]
    for v in n0(z0, P):
        hit_qks.append(frozenset([z0, v]))

    # Even SMALLER family: ONLY {z1, v}, {z0, v}, and {u, v} for u in K\{z0}
    # Verify all are valid QKs
    for Q in av_qks + hit_qks:
        assert n_plus2_closed(adj, Q) == V
    return av_qks, hit_qks, z1

# Also build an EXTREME hostile graph targeting the exact worst case:
# z1 -> {0,1,2} (misses 3), z0 -> {1,2,3} (misses 0), T1 = S_z1 cap R0, T2 = R_z1 cap S0
def build_extreme_t1_t2():
    # n = 12: B={0,1,2,3}, z0=4, z1=5, T1={6,7,8} (C3), T2={9,10,11} (C3)
    adj = {i: set() for i in range(12)}
    adj[0].add(1); adj[1].add(2); adj[2].add(3); adj[3].add(0)
    # z0 = 4 blocks I0={0,2}: 4 -> {1,2,3} (misses 0)
    adj[4] |= {1, 2, 3}
    # z1 = 5 blocks I1={1,3}: 5 -> {0,1,2} (misses 3)
    adj[5] |= {0, 1, 2}
    # z0, z1 relation: 4 <-> 5 digon so both 4 and 5 are kings
    adj[4].add(5); adj[5].add(4)
    # T1 = {6,7,8} in S_z1 cap R0: C3 6->7->8->6, all -> 4, non-adj 5
    # 0,2 cannot -> T1; T1 -> {0,2}; 1,3 -> T1
    for u, v in [(6,7),(7,8),(8,6)]:
        adj[u] |= {v, 4, 0, 2}
        adj[1].add(u); adj[3].add(u)
    # T2 = {9,10,11} in R_z1 cap S0: C3 9->10->11->9, all -> 5, non-adj 4
    # 1,3 cannot -> T2; T2 -> {1,3}; 0,2 -> T2
    for u, v in [(9,10),(10,11),(11,9)]:
        adj[u] |= {v, 5, 1, 3}
        adj[0].add(u); adj[2].add(u)
    # Between T1 and T2: since T1 non-adj 5 and T2 -> 5, and T2 non-adj 4 and T1 -> 4,
    # to keep alpha <= 2 (e.g. {4, T2} has non-edge, so T1-T2 can be anything? Wait: {0, 4, T2} has 0->T2! {3, 5, T1} has 3->T1!)
    # Put T1 -> T2? Or T2 -> T1? Let's put alternating or T1 -> T2!
    for u in [6,7,8]:
        for v in [9,10,11]:
            if (u + v) % 2 == 0: adj[u].add(v)
            else: adj[v].add(u)
    V = set(range(12))
    assert has_alpha_le_2(12, adj), "alpha > 2"
    kings = {u for u in range(12) if n_plus2_closed(adj, {u}) == V}
    assert kings == set(range(4, 12)), f"kings={kings}"
    assert 4 not in n_plus2_closed(adj, {0, 2})
    assert 5 not in n_plus2_closed(adj, {1, 3})
    return 12, adj

def mwu_min_ratio(n, adj, z0=4, iters=300):
    av_qks, hit_qks, z1 = build_structured_qks(n, adj, z0=z0)
    P = sorted(set(range(n)) - {z0})
    av_covs = [n_plus_closed(adj, Q) for Q in av_qks]
    hit_covs = [n_plus_closed(adj, Q) for Q in hit_qks]
    w = {v: 1.0 for v in P}
    min_mix = 1.0
    min_av = 1.0
    worst_w = None
    for _ in range(iters):
        tot = sum(w.values())
        bi_av = max(range(len(av_qks)), key=lambda i: sum(w[v] for v in av_covs[i] if v in w))
        bi_hit = max(range(len(hit_qks)), key=lambda i: sum(w[v] for v in hit_covs[i] if v in w))
        val_av = sum(w[v] for v in av_covs[bi_av] if v in w) / tot
        val_hit = sum(w[v] for v in hit_covs[bi_hit] if v in w) / tot
        val_mix = max(val_av, 0.5 * (val_av + val_hit))
        if val_av < min_av: min_av = val_av
        if val_mix < min_mix:
            min_mix = val_mix
            worst_w = {v: round(w[v]/tot, 4) for v in P}
        c1, c2 = av_covs[bi_av], hit_covs[bi_hit]
        for v in P:
            c = (1.0 if v in c1 else 0.0) if val_av >= 0.5*(val_av+val_hit) else 0.5*((1.0 if v in c1 else 0.0) + (1.0 if v in c2 else 0.0))
            w[v] *= (0.88 ** c)
    return min_av, min_mix, worst_w

n12, adj12 = build_extreme_t1_t2()
ma, mm, ww = mwu_min_ratio(n12, adj12)
print(f"Extreme 12v T1/T2 graph: min_av={ma:.4f}, min_mix={mm:.4f}, worst_w={ww}")

# Now test on 12v with ONLY {z1, v} (av) + {z0, v} (hit) + {u, v} (u in K\{z0})
# AND ALSO test what happens if we restrict to ONLY:
#   - Q*_z1, Q*_z0, {z1, s1}, {z0, s0}, and {u, v} for u in K\{z0}!
# Wait: let's test the EXACT Theorem 3.4 + z0/z1 formula!
def test_5_formula_bound(n, adj, w, z0=4):
    """
    Test a SIMPLE CLOSED-FORM convex combination of AT MOST 3 QKs!
    """
    V = set(range(n))
    B = {0, 1, 2, 3}
    K = V - B
    P = V - {z0}
    tot = sum(w.get(v, 0) for v in P)
    if tot == 0:
        return Fraction(1)
    av_qks, hit_qks, z1 = build_structured_qks(n, adj, z0=z0)
    best_av = max(sum(w.get(v, 0) for v in n_plus_closed(adj, Q)) for Q in av_qks)
    best_hit = max(sum(w.get(v, 0) for v in n_plus_closed(adj, Q)) for Q in hit_qks)
    return max(Fraction(best_av, tot), Fraction(best_av + best_hit, 2 * tot))

# Test on 300 random adversarial graphs
rng = random.Random(2026)
worst_mm = 1.0
worst_ma = 1.0
cnt = 0
for t in range(300):
    n = rng.choice([7, 8, 9, 10])
    adj = build_adversarial_remaining(n, rng, z0_eq_z1=(t % 3 == 0))
    if adj is None: continue
    cnt += 1
    ma, mm, _ = mwu_min_ratio(n, adj, iters=150)
    if ma < worst_ma: worst_ma = ma
    if mm < worst_mm: worst_mm = mm
print(f"300 adversarial graphs ({cnt} valid): worst_av={worst_ma:.4f}, worst_5050_mix={worst_mm:.4f}")
