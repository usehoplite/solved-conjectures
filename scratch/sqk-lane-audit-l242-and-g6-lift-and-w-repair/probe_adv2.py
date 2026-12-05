import random
from fractions import Fraction
from probe_thm52 import n1_mask, n2_mask, is_indep, g6_pair_on_rem

def adv_thm2b_check():
    rng = random.Random(2026)
    min_2av = Fraction(10, 1)
    min_both = Fraction(10, 1)
    z0_qk_count = 0
    av_lt_half = 0
    for _ in range(5000):
        na = rng.randint(1, 5)
        nr = rng.randint(1, 5)
        n = 1 + na + nr
        adj = [0] * n
        for a in range(1, 1 + na):
            adj[0] |= 1 << a
        for r in range(1 + na, n):
            adj[r] |= 1 << 0
        for i in range(1, n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    adj[i] |= 1 << j
                else:
                    adj[j] |= 1 << i
        if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
            continue
        p = [0] * n
        for i in range(1, n):
            p[i] = rng.choice([0, 0, 1, 2, 10])
        tot = sum(p)
        if tot == 0: continue
        full = (1 << n) - 1
        best_av = -1
        best_hit = -1
        for v in range(n):
            n1 = (1 << v) | adj[v]
            if n2_mask(adj, 1 << v) == full:
                cov = sum(p[u] for u in range(1, n) if (n1 >> u) & 1)
                if v == 0: best_hit = max(best_hit, cov)
                else: best_av = max(best_av, cov)
        if best_hit >= 0:
            z0_qk_count += 1
        r2 = Fraction(2 * best_av, tot)
        if r2 < 1:
            av_lt_half += 1
        if r2 < min_2av:
            min_2av = r2
        rb = Fraction(max(2 * best_av, best_av + best_hit if best_hit >= 0 else -1), tot)
        if rb < min_both:
            min_both = rb
    print(f"[Thm 2.B] z0_qk={z0_qk_count}, av_lt_half={av_lt_half}, min_2av={min_2av}, min_both={min_both}")

def adv_thm52_exact():
    rng = random.Random(2026)
    subs = [m for m in range(64) if m.bit_count() <= 3]
    worst_opt = Fraction(0, 1)
    worst_ex = None
    for trial in range(2500):
        ns = rng.randint(3, 8)
        k1 = rng.randint(0, ns)
        V1_S = (1 << k1) - 1
        V2_S = ((1 << ns) - 1) ^ V1_S
        adj = [0] * ns
        mode = trial % 3
        for i in range(ns):
            for j in range(ns):
                if i == j: continue
                same = (((V1_S >> i) & 1) == ((V1_S >> j) & 1))
                if mode == 0:
                    if i < j and rng.random() < 0.35: adj[i] |= 1 << j
                elif mode == 1:
                    if same:
                        if i < j and rng.random() < 0.3: adj[i] |= 1 << j
                    else:
                        if rng.random() < 0.2: adj[i] |= 1 << j
                else:
                    if same:
                        if i < j and rng.random() < 0.6: adj[i] |= 1 << j
                    else:
                        if rng.random() < 0.45: adj[i] |= 1 << j
        srcs = [u for u in range(ns) if not any((adj[w] >> u) & 1 for w in range(ns))]
        if not srcs: continue
        cov_states = [0] * 6
        for u in srcs:
            uncov_mask = rng.choice(subs)
            for r in range(6):
                if not ((uncov_mask >> r) & 1):
                    cov_states[r] |= 1 << u
        full = (1 << ns) - 1
        mins = [ns + 1] * 6
        for mask in range(1 << ns):
            if not is_indep(adj, mask): continue
            n2 = n2_mask(adj, mask)
            sz = mask.bit_count()
            for r in range(6):
                if (n2 | cov_states[r]) == full and sz < mins[r]:
                    mins[r] = sz
        ratio = Fraction(sum(mins), 6 * ns)
        if ratio > worst_opt:
            worst_opt = ratio
            worst_ex = (ns, adj, cov_states, mins)
    print(f"[Adv Thm 5.2 Exact Opt (6-state)] worst_opt = {worst_opt}, ex = {worst_ex}")

adv_thm2b_check()
adv_thm52_exact()
