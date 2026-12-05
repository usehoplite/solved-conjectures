import random
from probe_d4_mod import find_qks
from probe_relaxed_hd import is_sc
from probe_audit_and_target3 import has_kernel, check_sp_vs_weak2is

# 1. Test Weak-2-IS-Cover vs Strong P on kernel-less digraphs (non-tournaments!)
# Wait: construct explicitly!
# Suppose H has two disjoint independent sets A1, A2 with N+[A1] u N+[A2] = V(H),
# AND H is kernel-less, AND H fails Strong P(H)!
# Idea: Take P7 on {0..6}. In P7, NO two singletons cover P7.
# Delete ONE arc? No, if we delete 0->1, {0,1} is indep and IS a QK, so H has Strong P.
# What if we take a NON-STRONG-P digraph with alpha = 2? E.g., P7 with vertex 0 split into two vertices?
# No, let's test random non-tournament digraphs of order 7, 8, 9 with density ~0.65-0.85!
rng = random.Random(2026)
non_sp_kless = 0
sep_found = 0
for trial in range(5000):
    n = rng.choice([7, 8, 9])
    adj = [set() for _ in range(n)]
    p_edge = rng.uniform(0.65, 0.92)
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p_edge:
                if rng.random() < 0.5: adj[i].add(j)
                else: adj[j].add(i)
    if any(not any(v in adj[u] for u in range(n)) for v in range(n)):
        continue
    if has_kernel(n, adj):
        continue
    sp, res = check_sp_vs_weak2is(n, adj)
    if not sp:
        non_sp_kless += 1
        if res[0]:
            sep_found += 1
            print(f"SEPARATION FOUND! n={n}, SC={is_sc(n, adj)}, Weak-2-IS-Cover={res[1]}")
            print("  adj =", [sorted(s) for s in adj])
            break
print(f"Part 1 done: non_sp_kless={non_sp_kless}, sep_found={sep_found}")

# 2. Test Oriented Kernel-Bearing gadget:
# Take P7 on {0..6}, K = {7..13} with k_i -> i.
# What if instead of i -> k_{i+1} (which gave D^(2)[K] = C7, gamma=4), we try:
#   (a) i -> k_{(i+1)%7} AND k_i -> j for some j in P7?
#   (b) Add a single vertex or 3-cycle buffer?
#   Let's test ALL circulant maps i -> k_{(i+s)%7} for s in 1..6 and subsets of K -> P7!
P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
for s in range(1, 7):
    adj = [set() for _ in range(14)]
    for i in range(7):
        adj[i] |= P7_adj[i]
        adj[7 + i].add(i)
        adj[i].add(7 + (i + s) % 7)
    qks = find_qks(14, adj)
    all_v = set(range(14))
    sp = False
    for a in range(len(qks)):
        for b in range(a + 1, len(qks)):
            if qks[a][0].isdisjoint(qks[b][0]) and (qks[a][1] | qks[b][1]) == all_v:
                sp = True; break
        if sp: break
    print(f"OriK_shift(s={s}): SC={is_sc(14, adj)}, #QKs={len(qks)}, StrongP={sp}")

# What about D^(2)[K] having SMALLER domination obstruction? E.g., k_0 -> {0, 1, 2}, k_1 -> {3, 4}, k_2 -> {5, 6} (|K|=3, C3 on K!)
# Wait: if |K| = 3 (vertices 7, 8, 9), and K is an out-kernel of P7 u K:
#   7 -> {0, 1, 2}, 8 -> {3, 4}, 9 -> {5, 6}
#   and {0, 1, 2} -> 8, {3, 4} -> 9, {5, 6} -> 7 (oriented, SC, D^(2)[K] = C3: 7=>8=>9=>7!)
adj_k3 = [set() for _ in range(10)]
for i in range(7): adj_k3[i] |= P7_adj[i]
for i in [0, 1, 2]: adj_k3[7].add(i); adj_k3[i].add(8)
for i in [3, 4]: adj_k3[8].add(i); adj_k3[i].add(9)
for i in [5, 6]: adj_k3[9].add(i); adj_k3[i].add(7)
qks_k3 = find_qks(10, adj_k3)
all_10 = set(range(10))
sp_k3 = any(qks_k3[a][0].isdisjoint(qks_k3[b][0]) and (qks_k3[a][1] | qks_k3[b][1]) == all_10
            for a in range(len(qks_k3)) for b in range(a + 1, len(qks_k3)))
print(f"OriK_C3(P7 + K3, n=10): SC={is_sc(10, adj_k3)}, #QKs={len(qks_k3)}, StrongP={sp_k3}")
