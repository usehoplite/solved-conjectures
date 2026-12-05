import random
from fractions import Fraction
from probe_fsp_alpha2 import exact_simplex_max_t, all_indep_qks

# Test 500 adversarial 2-tournament graphs V = T1 (P7, n1=7) U T2 (C3 or T5, n2=3..5), alpha <= 2!
# Objective: check if max_{Q in QK(D)} w(N^+[Q]) < W/2 for w = 1 on T1, 0 on T2!
random.seed(250)
min_ratio = Fraction(1)
for trial in range(500):
    n1 = 7
    n2 = random.choice([3, 4, 5])
    n = n1 + n2
    adj = [set() for _ in range(n)]
    # T1 = P7
    for i in range(7):
        for d in (1, 2, 4):
            adj[i].add((i + d) % 7)
    # T2 = random strong tournament (or C3 if n2=3)
    if n2 == 3:
        adj[7].add(8); adj[8].add(9); adj[9].add(7)
    else:
        for u in range(7, n):
            for v in range(u + 1, n):
                if random.random() < 0.5: adj[u].add(v)
                else: adj[v].add(u)
    # Adversarial cross arcs: mostly T1 -> T2 (so T2 doesn't cover T1) or non-edges, sparse T2 -> T1
    p12 = random.uniform(0.2, 0.7)
    p21 = random.uniform(0.0, 0.25)
    for u in range(7):
        for v in range(7, n):
            r = random.random()
            if r < p12: adj[u].add(v)
            elif r < p12 + p21: adj[v].add(u)
            # else non-edge
    qks = all_indep_qks(n, adj)
    best = max(sum(1 for x in range(7) if (r1 >> x) & 1) for (_, r1) in qks)
    ratio = Fraction(best, 7)
    if ratio < min_ratio:
        min_ratio = ratio
        print(f"New min ratio = {ratio} at trial {trial}, n2={n2}")
        if ratio < Fraction(1, 2):
            print("COUNTEREXAMPLE TO LEMMA 2.2!!", adj)
            break
print(f"500 adversarial T1(P7)+T2(w=0) trials: min ratio = {min_ratio}")
