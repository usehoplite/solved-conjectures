import random
from fractions import Fraction
from probe_seal_t2 import build_adversarial_remaining, n_plus_closed, n_plus2_closed
from probe_exact_t2 import build_extreme_t1_t2
from probe_tight_t2_and_t3a import make_9v_l234, make_paley_S0

def check_regimes_ah(n, adj, w, z0=4):
    """
    Check whether the closed-form Regimes (a)-(h) (ONLY pure Q_av or 50/50 mix of Q_av and Q_hit
    from {Q*_y, Q*_{z0}, Q_0, Q_1, Q*_{R01}, nu_{KP}}) achieve >= 1/2 * W!
    """
    V = set(range(n))
    B = {0, 1, 2, 3}
    K = V - B
    P = V - {z0}
    K_P = K - {z0}
    W = sum(w.get(v, 0) for v in P)
    if W == 0:
        return True, "zero_W", Fraction(1)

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

    def cov(Q):
        return sum(w.get(x, 0) for x in n_plus_closed(adj, Q) if x in P)

    # Build the TINY explicit closed-form candidate QKs:
    # Hit QKs: Q*_{z0} (covering B), Q_0 = best {z0, v} for v in N0(z0)
    hit_cands = [best_pair(z0, P)]
    for b in n0(z0, B):
        hit_cands.append(frozenset([z0, b]))

    # Av QKs:
    # 1. Q_1 = best {z1, v} (if z1 != z0) and Q*_{z1}
    av_cands = []
    if z1 != z0:
        av_cands.append(best_pair(z1, P))
        for b in n0(z1, B):
            av_cands.append(frozenset([z1, b]))
    # 2. Q*_{R01} (for R01 = {u in K_P : z0 in adj[u] and z1 in adj[u]})
    R01 = [u for u in K_P if z0 in adj[u] and (z1 == z0 or z1 in adj[u])]
    for u in R01:
        av_cands.append(best_pair(u, P))
        for b in n0(u, B):
            av_cands.append(frozenset([u, b]))
    # 3. nu_{K_P}: best I_u over u in K_P
    for u in K_P:
        av_cands.append(best_pair(u, P))

    best_av = max(cov(Q) for Q in av_cands)
    best_hit = max(cov(Q) for Q in hit_cands)
    val = max(Fraction(best_av, W), Fraction(best_av + best_hit, 2 * W))
    return val >= Fraction(1, 2), ("pure_av" if Fraction(best_av, W) >= Fraction(1, 2) else "5050_mix"), val

rng = random.Random(999)
graphs = [
    ("9v_A", 9, make_9v_l234(False)),
    ("9v_S", 9, make_9v_l234(True)),
    ("12v_T1T2", *build_extreme_t1_t2()),
    ("13v_Paley", 13, make_paley_S0()),
]
for t in range(200):
    n = rng.choice([7, 8, 9, 10])
    adj = build_adversarial_remaining(n, rng, z0_eq_z1=(t % 3 == 0))
    if adj is not None:
        graphs.append((f"rand_{t}", n, adj))

total = 0
fails = 0
min_val = Fraction(1)
for name, n, adj in graphs:
    P = sorted(set(range(n)) - {4})
    # Test 5 random + 1 adversarial MWU weight per graph
    for _ in range(5):
        w = {v: rng.randint(0, 20) for v in P}
        ok, mode, val = check_regimes_ah(n, adj, w)
        total += 1
        if val < min_val: min_val = val
        if not ok: fails += 1
    # Also test uniform on B and K_P
    w_u = {v: 1 for v in P}
    ok, mode, val = check_regimes_ah(n, adj, w_u)
    total += 1
    if val < min_val: min_val = val
    if not ok: fails += 1

print(f"Tested {total} exact Fraction instances across {len(graphs)} graphs: fails={fails}, min_val={float(min_val):.6f} ({min_val})")
