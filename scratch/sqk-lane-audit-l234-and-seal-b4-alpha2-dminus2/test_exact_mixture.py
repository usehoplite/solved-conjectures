import random
from fractions import Fraction
from probe_seal_t2 import build_adversarial_remaining, n_plus_closed, n_plus2_closed, has_alpha_le_2
from probe_exact_t2 import build_extreme_t1_t2, build_structured_qks

def exact_mixture_value(n, adj, w, z0=4):
    """
    Compute the exact value of:
      mu = sum_{u in K_P} (w[u]/W) I_u + sum_{b in B} (w[b]/W) Q_b
    where w(B) < W/2 (so Pr[z0 in Q] <= w(B)/W < 1/2 automatically!).
    Returns (expected_cov / W, pr_z0).
    """
    V = set(range(n))
    B = {0, 1, 2, 3}
    K = V - B
    P = V - {z0}
    K_P = K - {z0}
    W = sum(w.get(v, 0) for v in P)
    if W == 0:
        return Fraction(1), Fraction(0)

    # Find z1
    n2_1 = n_plus2_closed(adj, {1, 3})
    blk1 = [u for u in K if u not in n2_1]
    z1 = blk1[0]

    def n0(u, U):
        return [v for v in U if v != u and v not in adj[u] and u not in adj[v]]

    def best_pair(u, U):
        cands = [frozenset([u])]
        for v in n0(u, U):
            cands.append(frozenset([u, v]))
        return max(cands, key=lambda Q: sum(w.get(x, 0) for x in n_plus_closed(adj, Q) if x in P))

    # Candidate QKs for b in B:
    # Q_A = best {z1, v} for v in N0(z1) cap P (if z1 != z0)
    # Q_B = best {z0, v} for v in N0(z0) cap P
    cand_B_global = [best_pair(z0, P)]
    if z1 != z0:
        cand_B_global.append(best_pair(z1, P))

    tot_num = 0
    z0_weight = 0
    for u in K_P:
        if w.get(u, 0) == 0:
            continue
        Iu = best_pair(u, P)
        assert z0 not in Iu
        cov = sum(w.get(x, 0) for x in n_plus_closed(adj, Iu) if x in P)
        tot_num += w[u] * cov

    for b in B:
        if w.get(b, 0) == 0:
            continue
        cands = list(cand_B_global)
        # {b, v} for v in N0(b) cap K_P (all z0-avoiding QKs!)
        for v in n0(b, K_P):
            cands.append(frozenset([b, v]))
        # {z0, b} if b in N0(z0)
        if b in n0(z0, B):
            cands.append(frozenset([z0, b]))
        if z1 != z0 and b in n0(z1, B):
            cands.append(frozenset([z1, b]))
        Qb = max(cands, key=lambda Q: sum(w.get(x, 0) for x in n_plus_closed(adj, Q) if x in P))
        cov = sum(w.get(x, 0) for x in n_plus_closed(adj, Qb) if x in P)
        tot_num += w[b] * cov
        if z0 in Qb:
            z0_weight += w[b]

    return Fraction(tot_num, W * W), Fraction(z0_weight, W)

rng = random.Random(2026)
min_ratio = Fraction(1)
fails = 0
tested = 0

# Test on extreme 12v graph + 200 adversarial graphs with random + extreme weights (w(B) < W/2)
graphs = [build_extreme_t1_t2()]
for t in range(250):
    n = rng.choice([7, 8, 9, 10])
    adj = build_adversarial_remaining(n, rng, z0_eq_z1=(t % 3 == 0))
    if adj is not None:
        graphs.append((n, adj))

for n, adj in graphs:
    P = sorted(set(range(n)) - {4})
    for _ in range(10):
        # Generate adversarial weights with w(B) < W/2
        w = {}
        b_tot = rng.randint(1, 49)
        # Concentrate b_tot on 1 or 2 vertices of B
        bs = rng.sample([0, 1, 2, 3], rng.choice([1, 2, 4]))
        rem = b_tot
        for i, b in enumerate(bs):
            v = rem if i == len(bs) - 1 else rng.randint(0, rem)
            w[b] = v
            rem -= v
        k_tot = 100 - b_tot
        ks = sorted(set(range(5, n)))
        rem = k_tot
        for i, k in enumerate(ks):
            v = rem if i == len(ks) - 1 else rng.randint(0, rem)
            w[k] = v
            rem -= v
        ratio, prz0 = exact_mixture_value(n, adj, w)
        assert prz0 < Fraction(1, 2)
        tested += 1
        if ratio < min_ratio:
            min_ratio = ratio
        if ratio < Fraction(1, 2):
            fails += 1

print(f"Tested {tested} exact Fraction instances across {len(graphs)} graphs: fails={fails}, min_ratio={float(min_ratio):.6f} ({min_ratio})")
