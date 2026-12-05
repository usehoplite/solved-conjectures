import random
from fractions import Fraction
from probe_thm52 import n1_mask, n2_mask, is_indep, g6_pair_on_rem

# 1. Adversarial Theorem 2.B: force z0 to be a QK with p(A) >= p(R)
def adv_thm2b():
    rng = random.Random(2026)
    min_ratio = Fraction(10, 1)
    tight_ex = None
    tested = 0
    for _ in range(3000):
        na = rng.randint(1, 5)
        nr = rng.randint(1, 5)
        n = 1 + na + nr
        adj = [0] * n
        # z0 = 0, A = 1..na, R = na+1..n-1
        for a in range(1, 1 + na):
            adj[0] |= 1 << a
        for r in range(1 + na, n):
            adj[r] |= 1 << 0
        # inside A and R: random tournament
        for i in range(1, n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    adj[i] |= 1 << j
                else:
                    adj[j] |= 1 << i
        # ensure SF
        if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
            continue
        # choose adversarial weights: p(A) approx p(R), or concentrated on A0
        p = [0] * n
        for i in range(1, 1 + na):
            p[i] = rng.choice([0, 0, 1, 2, 10])
        for i in range(1 + na, n):
            p[i] = rng.choice([0, 1, 2, 5, 10])
        tot = sum(p)
        if tot == 0:
            continue
        full = (1 << n) - 1
        best_av = -1
        best_hit = -1
        for v in range(n):
            n1 = (1 << v) | adj[v]
            n2 = n2_mask(adj, 1 << v)
            if n2 == full:
                cov = sum(p[u] for u in range(1, n) if (n1 >> u) & 1)
                if v == 0:
                    best_hit = max(best_hit, cov)
                else:
                    best_av = max(best_av, cov)
        val = max(2 * best_av, best_av + best_hit if best_hit >= 0 else -1)
        tested += 1
        ratio = Fraction(val, tot)
        if ratio < min_ratio:
            min_ratio = ratio
            tight_ex = (n, na, nr, adj, p, best_av, best_hit, tot)
    print(f"[Adv Thm 2.B] tested={tested}, min_ratio={min_ratio}, tight={tight_ex}")

# 2. Adversarial Theorem 5.2: allow non-uniform probabilities Pr[u in C(Q)] <= 1/2
# e.g. 6 states, each source u in S is uncovered in <= 3 of 6 states (0, 1, 2, or 3 states!)
def adv_thm52():
    rng = random.Random(2026)
    # subsets of {0..5} of size <= 3
    subs = [m for m in range(64) if m.bit_count() <= 3]
    worst_alg = Fraction(0, 1)
    worst_ex = None
    for trial in range(1500):
        ns = rng.randint(3, 9)
        k1 = rng.randint(0, ns)
        V1_S = (1 << k1) - 1
        V2_S = ((1 << ns) - 1) ^ V1_S
        adj = [0] * ns
        # bias toward DAGs / stars / mixed 2-dicolorable
        mode = trial % 3
        for i in range(ns):
            for j in range(ns):
                if i == j: continue
                same = (((V1_S >> i) & 1) == ((V1_S >> j) & 1))
                if mode == 0:
                    # DAG
                    if i < j and rng.random() < 0.35:
                        adj[i] |= 1 << j
                elif mode == 1:
                    # sparse 2-dicolorable
                    if same:
                        if i < j and rng.random() < 0.3: adj[i] |= 1 << j
                    else:
                        if rng.random() < 0.2: adj[i] |= 1 << j
                else:
                    # dense 2-dicolorable
                    if same:
                        if i < j and rng.random() < 0.6: adj[i] |= 1 << j
                    else:
                        if rng.random() < 0.45: adj[i] |= 1 << j
        srcs = [u for u in range(ns) if not any((adj[w] >> u) & 1 for w in range(ns))]
        if not srcs:
            continue
        cov_states = [0] * 6
        for u in srcs:
            uncov_mask = rng.choice(subs) # states where u is in C(Q)
            for r in range(6):
                if not ((uncov_mask >> r) & 1):
                    cov_states[r] |= 1 << u
        full = (1 << ns) - 1
        alg_sizes = []
        for r in range(6):
            F = 0
            for u in srcs:
                if not ((cov_states[r] >> u) & 1):
                    F |= 1 << u
            rem = full & ~n1_mask(adj, F)
            q1, q2 = g6_pair_on_rem(adj, rem, V1_S, V2_S)
            alg_sizes.append(F.bit_count() + min(q1.bit_count(), q2.bit_count()))
        ratio = Fraction(sum(alg_sizes), 6 * ns)
        if ratio > worst_alg:
            worst_alg = ratio
            worst_ex = (ns, adj, cov_states, alg_sizes)
    print(f"[Adv Thm 5.2 (6-state)] worst_alg = {worst_alg}, ex = {worst_ex}")

adv_thm2b()
adv_thm52()
