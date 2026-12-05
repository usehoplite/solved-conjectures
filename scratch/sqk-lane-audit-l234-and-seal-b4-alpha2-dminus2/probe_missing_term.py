from fractions import Fraction
from probe_seal_t2 import all_qks, n_plus_closed, n_plus2_closed, has_alpha_le_2

# Build Case 2A (z0 = z1 = 4) with A_K = {11,12,13} (C3), R0 = {5,6,7} (C3), S0 = {8,9,10} (C3), B = {0,1,2,3}
# Try to make ALL QKs as weak as possible on a=0.2, b=0.2, r=0.3, s=0.3!
adj = {i: set() for i in range(14)}
adj[0].add(1); adj[1].add(2); adj[2].add(3); adj[3].add(0)
adj[4] |= {0, 1, 2, 3, 11, 12, 13} # z0 -> all B and all A_K
# R0 = {5,6,7} -> 4 and -> all B
for u, v in [(5,6),(6,7),(7,5)]:
    adj[u] |= {v, 4, 0, 1, 2, 3}
# S0 = {8,9,10} non-adj 4; ALL B -> S0
for u, v in [(8,9),(9,10),(10,8)]:
    adj[u].add(v)
    for b in [0,1,2,3]: adj[b].add(u)
# A_K = {11,12,13}; ALL B -> A_K
for u, v in [(11,12),(12,13),(13,11)]:
    adj[u].add(v)
    for b in [0,1,2,3]: adj[b].add(u)

# Between R0, S0, A_K: try to minimize max(av, 50/50 mix)
# Make R0 -> S0? No, let's make S0 -> A_K -> R0 -> S0 (a 3-cycle of blocks!!)!
# Wait: if R0 -> S0, S0 -> A_K, A_K -> R0:
#   - R0 covers B (0.2) + 2/3 R0 (0.2) + S0 (0.3) = 0.7!
#   - S0 covers 2/3 S0 (0.2) + A_K (0.2) = 0.4, AND {4, s} covers A_K (0.2) + B (0.2) + 2/3 S0 (0.2) = 0.6!
#   - A_K covers 2/3 A_K (0.13) + R0 (0.3) = 0.43!
# What about the reverse cycle: R0 -> A_K, A_K -> S0, S0 -> R0?!
#   - R0 covers B (0.2) + 2/3 R0 (0.2) + A_K (0.2) = 0.6!
#   - S0 covers 2/3 S0 (0.2) + R0 (0.3) = 0.5!
#   - {4, s} covers A_K (0.2) + B (0.2) + 2/3 S0 (0.2) + R0 (0.3) = 0.9!
# WAIT A SECOND!! WHAT IF ALL THREE PAIRS ARE BALANCED (50/50)?!
for i, r in enumerate([5,6,7]):
    for j, s in enumerate([8,9,10]):
        if (i - j) % 3 == 0: adj[r].add(s)
        else: adj[s].add(r)
for i, r in enumerate([5,6,7]):
    for j, a in enumerate([11,12,13]):
        if (i - j) % 3 == 0: adj[r].add(a)
        else: adj[a].add(r)
for i, s in enumerate([8,9,10]):
    for j, a in enumerate([11,12,13]):
        if (i - j) % 3 == 0: adj[s].add(a)
        else: adj[a].add(s)

V = set(range(14))
print("alpha<=2:", has_alpha_le_2(14, adj))
kings = {u for u in range(14) if n_plus2_closed(adj, {u}) == V}
print("kings:", kings)

qks = all_qks(14, adj)
qks_av = [Q for Q in qks if 4 not in Q]
qks_hit = [Q for Q in qks if 4 in Q]
# Run MWU to find the WORST weight on this 14v graph!
P = [0,1,2,3, 5,6,7, 8,9,10, 11,12,13]
w = {v: 1.0 for v in P}
min_av = 1.0
min_mix = 1.0
worst_w = None
for _ in range(300):
    tot = sum(w.values())
    bi_av = max(qks_av, key=lambda Q: sum(w[v] for v in n_plus_closed(adj, Q) if v in w))
    bi_hit = max(qks_hit, key=lambda Q: sum(w[v] for v in n_plus_closed(adj, Q) if v in w))
    va = sum(w[v] for v in n_plus_closed(adj, bi_av) if v in w) / tot
    vh = sum(w[v] for v in n_plus_closed(adj, bi_hit) if v in w) / tot
    vm = max(va, 0.5*(va+vh))
    if va < min_av: min_av = va
    if vm < min_mix:
        min_mix = vm
        worst_w = {v: round(w[v]/tot, 3) for v in P}
    c1, c2 = n_plus_closed(adj, bi_av), n_plus_closed(adj, bi_hit)
    for v in P:
        c = (1.0 if v in c1 else 0.0) if va >= 0.5*(va+vh) else 0.5*((1.0 if v in c1 else 0.0) + (1.0 if v in c2 else 0.0))
        w[v] *= (0.88 ** c)
print(f"14v Case 2A: min_av={min_av:.4f}, min_mix={min_mix:.4f}")
print("worst_w:", worst_w)
