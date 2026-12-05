import random
from fractions import Fraction
from audit_l259 import (
    bits, is_oriented, is_sc, alpha_le_2, n_plus_closed, n_pp_closed,
    all_qks
)
from probe_target2 import gen_random_ori_alpha2, gen_bipartite_gbar_ori, king_pairs, exact_lp_family

def test_wkp(adj, w):
    """Check if max_{x: Q_w(x) in QK(D)} w(N^+[Q_w(x)]) >= 1/2 (and >= (1+sum w^2)/2)."""
    n = len(adj)
    qks = set(all_qks(adj))
    def cov(Q):
        m = n_plus_closed(adj, Q)
        return sum(w[v] for v in bits(m, n))

    best_qk_wkp = Fraction(-1)
    best_any_wkp = Fraction(-1)
    for x in range(n):
        gbar = [v for v in range(n) if v != x and not ((adj[x] >> v) & 1) and not ((adj[v] >> x) & 1)]
        if not gbar:
            Q = (x,)
        else:
            gbar_mask = sum(1 << v for v in gbar)
            kx = max(gbar, key=lambda k: (sum(w[u] for u in bits((1 << k) | (adj[k] & gbar_mask), n)),
                                          bin(adj[k] & gbar_mask).count("1"), k))
            Q = tuple(sorted((x, kx)))
        c = cov(Q)
        if c > best_any_wkp:
            best_any_wkp = c
        if Q in qks and c > best_qk_wkp:
            best_qk_wkp = c
        if (x,) in qks and cov((x,)) > best_qk_wkp:
            best_qk_wkp = cov((x,))
    return best_qk_wkp, best_any_wkp

G9_KR = [384, 260, 264, 258, 161, 193, 145, 270, 112]
w_kr = [Fraction(0), Fraction(7, 31), Fraction(7, 31), Fraction(7, 31),
        Fraction(10, 93), Fraction(10, 93), Fraction(10, 93), Fraction(0), Fraction(0)]
print("G_9^KR under w_kr: wkp =", test_wkp(G9_KR, w_kr))

rng = random.Random(999)
min_wkp = Fraction(1)
min_wkp_gap = Fraction(1)
fails_half = 0
fails_psi = 0
worst_case = None

for trial in range(1000):
    n = rng.choice([6, 7, 8, 9, 10])
    if trial % 2 == 0:
        adj = gen_random_ori_alpha2(n, rng.choice([0.4, 0.7, 0.95]), rng)
    else:
        n1 = rng.randint(2, n - 2)
        adj = gen_bipartite_gbar_ori(n1, n - n1, rng.choice([0.6, 0.85, 1.0]), rng)
    if not is_sc(adj):
        continue
    for _ in range(3):
        k_supp = rng.randint(3, min(6, n))
        supp = rng.sample(range(n), k_supp)
        vals = [rng.randint(1, 20) for _ in range(k_supp)]
        s = sum(vals)
        w = [Fraction(0)] * n
        for v, val in zip(supp, vals):
            w[v] = Fraction(val, s)
        b_qk, _ = test_wkp(adj, w)
        psi = (1 + sum(x * x for x in w)) / 2
        if b_qk < min_wkp:
            min_wkp = b_qk
            worst_case = (adj, w, b_qk, psi)
        if b_qk - psi < min_wkp_gap:
            min_wkp_gap = b_qk - psi
        if b_qk < Fraction(1, 2):
            fails_half += 1
        if b_qk < psi:
            fails_psi += 1

print(f"WKP results: min_wkp={min_wkp}, fails(<1/2)={fails_half}, fails(<psi)={fails_psi}, min(wkp-psi)={min_wkp_gap}")
if worst_case:
    adj, w, b_qk, psi = worst_case
    print(f"  worst case: n={len(adj)}, b_qk={b_qk}, psi={psi}, adj={adj}, w={[str(x) for x in w]}")
