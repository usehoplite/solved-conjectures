from fractions import Fraction
import random

# Test whether there exists a tournament P = S U K (|S|>=3, |K|>=1), weights p >= 0 (sum W), delta > 0
# such that:
#   for all x in K: p(N^+_P[x]) < W/2 - delta
#   for all b in S: p(N^+_P[b]) < W/2 + delta
#   for all b in S: p(N^+_S[b]) + (1/2) p(N^+_K(b)) < W/2 - delta
# Note: if we set delta = eps -> 0+, this is:
#   for all x in K: p(N^+_P[x]) < W/2
#   for all b in S: p(N^+_S[b]) + (1/2) p(N^+_K(b)) < W/2
# Wait: if delta -> 0+, then p(N^+_P[b]) <= W/2 + eps ALREADY contradicts tournament SoS unless p(N^+_P[b]) > W/2!
# So delta MUST be > 0, and we need p(N^+_S[b]) + p(N^+_K(b)) > W/2 (for some b in S)
# while p(N^+_S[b]) + (1/2) p(N^+_K(b)) < W/2 - delta!

random.seed(199)
found = 0
for nS in range(1, 6):
    for nK in range(1, 6):
        n = nS + nK
        for trial in range(2000):
            adj = [set() for _ in range(n)]
            for i in range(n):
                for j in range(i+1, n):
                    if random.random() < 0.5: adj[i].add(j)
                    else: adj[j].add(i)
            # Try MWU to find p >= 0, delta > 0
            # Actually, maximize delta/W? Use simple random weights + MWU!
            # Each constraint is linear in (p, delta):
            #   K: p(N^+_P[x]) + delta < W/2
            #   S1: p(N^+_P[b]) - delta < W/2
            #   S2: p(N^+_S[b]) + 0.5*p(N^+_K(b)) + delta < W/2
            # Note: since S1 has -delta and K,S2 have +delta, fix ratio r = delta/W in {0.02, 0.05, 0.1, 0.15, 0.2}
            for r in (0.05, 0.10, 0.15):
                w = [1.0]*n
                ok = False
                for step in range(40):
                    W = sum(w)
                    worst_val = -1.0
                    worst_cov = None
                    for x in range(nS, n):
                        val = (w[x] + sum(w[v] for v in adj[x])) / W + r
                        if val > worst_val:
                            worst_val = val
                            worst_cov = ({x} | adj[x], 1.0)
                    for b in range(nS):
                        v1 = (w[b] + sum(w[v] for v in adj[b])) / W - r
                        if v1 > worst_val:
                            worst_val = v1
                            worst_cov = ({b} | adj[b], 1.0)
                        v2 = (w[b] + sum(w[v] for v in adj[b] if v < nS) + 0.5 * sum(w[v] for v in adj[b] if v >= nS)) / W + r
                        if v2 > worst_val:
                            worst_val = v2
                            worst_cov = ({b} | {v for v in adj[b] if v < nS}, 0.5)
                    if worst_val < 0.499:
                        ok = True
                        break
                    cov, _ = worst_cov
                    for v in range(n):
                        if v not in cov:
                            w[v] *= 1.25
                if ok:
                    found += 1
                    if found <= 3:
                        print(f"FOUND feasible abstract S2 system! nS={nS}, nK={nK}, r={r}, w={[round(x,2) for x in w]}")
                    break
print(f"Total feasible abstract S2 systems found: {found}")
