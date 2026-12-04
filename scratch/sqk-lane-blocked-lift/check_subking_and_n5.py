from fractions import Fraction
import random
from probe_both import exact_lp_game_value, all_qks, induced_qks
from test_pruned_lemma1 import n2_set, out_set

# 1. Inspect the n=5 example [10, 16, 1, 0, 4] for Pruned-Lemma1
adj5 = [10, 16, 1, 0, 4]
print("=== n=5 example [10, 16, 1, 0, 4] ===")
for u in range(5):
    print(f"  {u} -> {[v for v in range(5) if (adj5[u]>>v)&1]}")
# U = {0, 1, 2}, Q = {3, 4}, 0->1, 0->3, 1->4, 2->0, 4->2.
# Wait: 1 has in-neighbor 0, 0 has in-neighbor 2, 2 has in-neighbor 4, 3 has 0, 4 has 1. Source-free & oriented!
# Pushback u(3)=0, u(4)=1 -> U = {0, 1}, w'=(1/2, 1/2).
# Lemma 1 IS S subseteq U={0,1}: S={0} has w'(N^+_U[0]) = w'({0,1}) = 1 > 1/2!
# N++[0] = {0, 1, 3, 4}! So H2 = D - N++[0] = {2}!
# Q' = {2}!
# Back-arc 2 -> 0 drops 0! So S_keep = empty, base = {2}!
# N++[2] = {2, 0, 1, 3}, so R = {4}!
# Q'' = {4}!
# NOW: 4 -> 2 drops 2! So F_rep = {4} U ({2} \ N^+({4})) = {4}!
# Is {4} a QK of D? N++[4] = {4, 2, 0} -> misses 1 and 3! So F_rep = {4} is NOT even a QK of D!!
# And what are ALL QKs F subseteq base | R = {2, 4}?
# {2} misses 4, {4} misses 1,3, {2,4} is NOT independent (4->2)!
# SO THERE IS NO QK F SUBSETEQ S_keep U Q' U R AT ALL!!
all5, _ = all_qks(5, adj5)
print("  All QKs of D:", [[v for v in range(5) if (F>>v)&1] for F in all5])
print("  S={0}, N++[0]={0,1,3,4}, H2={2}, Q'={2}, S_keep=[], R={4}, base U R = {2,4} contains ZERO QKs of D!!")

# 2. Test Weighted Tournament Sub-King Lemma with EXACT LP (adversarial weights w')!
#    For a source-free tournament T on m vertices:
#    Let K_sub(T) = { x in V(T) : exists u in N^+_T(x) such that x is a 2-king of T[N^-_T(u)] }.
#    The Weighted Tournament Sub-King Lemma holds for T iff
#      max_{w' in Delta(m)} min_{x in K_sub(T)} (1 - w'(N^+_T[x])) < 1/2!
#    Let's test ALL non-isomorphic / 500 random source-free tournaments for m=3..9 with EXACT LP!
rng = random.Random(2026)
for m in [3, 4, 5, 6, 7, 8, 9]:
    max_val = Fraction(0)
    worst_t = None
    nt = 200 if m <= 7 else 80
    for trial in range(nt):
        adj = [0] * m
        for i in range(m):
            for j in range(i + 1, m):
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        # Ensure source-free
        for i in range(m):
            if not any((adj[j] >> i) & 1 for j in range(m)):
                j = (i + 1) % m
                adj[i] &= ~(1 << j); adj[j] |= (1 << i)
        # Compute K_sub(T)
        ksub = set()
        for u in range(m):
            in_u = [x for x in range(m) if (adj[x] >> u) & 1]
            in_mask = sum(1 << x for x in in_u)
            for x in in_u:
                o = adj[x] & in_mask
                r = (1 << x) | o
                for y in in_u:
                    if (o >> y) & 1:
                        r |= (adj[y] & in_mask)
                if r == in_mask:
                    ksub.add(x)
        ksub = sorted(ksub)
        # Payoff matrix: row v, col x in ksub: 0 if v in N^+_T[x], else 1
        payoffs = [[0 if (v == x or ((adj[x] >> v) & 1)) else 1 for x in ksub] for v in range(m)]
        val, w = exact_lp_game_value(payoffs)
        if val > max_val:
            max_val = val
            worst_t = (adj, ksub, w)
    print(f"m={m} ({nt} rand sf tournaments): max LP val (1 - w'(N^+[x])) over K_sub = {max_val}")
    if max_val >= Fraction(1, 2):
        print("  !!! VIOLATION:", worst_t)
