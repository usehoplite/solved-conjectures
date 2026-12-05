import random
from fractions import Fraction
from probe_fsp_alpha2 import all_indep_qks, max_indep_size

random.seed(250)
min_r = Fraction(1)
tested = 0
for trial in range(1500):
    n = random.randint(5, 11)
    # 2-clique cover (alpha <= 2)
    k = random.randint(2, n - 2)
    adj = [set() for _ in range(n)]
    for grp in [range(0, k), range(k, n)]:
        for u in grp:
            for v in grp:
                if u < v:
                    if random.random() < 0.5: adj[u].add(v)
                    else: adj[v].add(u)
    # Make cross arcs adversarial: few arcs from grp2 -> grp1
    p12 = random.uniform(0.0, 0.7)
    p21 = random.uniform(0.0, 0.3)
    for u in range(k):
        for v in range(k, n):
            r = random.random()
            if r < p12: adj[u].add(v)
            elif r < p12 + p21: adj[v].add(u)
    # Weight ONLY on grp1 (0 on grp2)
    qks = all_indep_qks(n, adj)
    best = max(sum(1 for x in range(k) if (r1 >> x) & 1) for (_, r1) in qks)
    ratio = Fraction(best, k)
    tested += 1
    if ratio < min_r:
        min_r = ratio
        print(f"New min ratio = {ratio} (n={n}, k={k}, trial={trial})")
        if ratio < Fraction(1, 2):
            print("!!! COUNTEREXAMPLE TO ALPHA<=2 HALF-COVERAGE LEMMA !!!")
            print("n =", n, "k =", k, "adj =", adj)
            break
print(f"Tested {tested} zero-weight alpha<=2 instances: min ratio = {min_r}")
