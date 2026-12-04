from fractions import Fraction
from probe_both import all_qks, a5_pruned_candidates, exact_lp_game_value, test_a5_pruned_exact

adj7 = [18, 36, 73, 1, 12, 0, 2]
Qm7 = 112  # bits 4,5,6
n = 7
print("=== 7-vertex oriented gap witness ===")
for u in range(n):
    outs = [v for v in range(n) if (adj7[u] >> v) & 1]
    print(f"  {u} ({'Q' if (Qm7>>u)&1 else 'U'}) -> {outs}")

cands, all_D = a5_pruned_candidates(n, adj7, Qm7)
print("All QKs of D:", [[v for v in range(n) if (F>>v)&1] for F in all_D])
print("A5-pruned QKs:", [[v for v in range(n) if (F>>v)&1] for F in cands])
missed = [F for F in all_D if F not in set(cands)]
print("MISSED QKs:", [[v for v in range(n) if (F>>v)&1] for F in missed])
test_a5_pruned_exact(n, adj7, Qm7, "Gap7")

# Also check if ANY n<=5 source-free digraph breaks Pruned-Lemma1 (check random + structured small)
from test_pruned_lemma1 import test_pruned_lemma1
import itertools
print("\n=== Exhaustive check of Pruned-Lemma1 on n <= 5 (oriented, |Q|=2 or 3) ===")
# Wait: for |Q|=2, w=(1/2, 1/2), any QK avoiding >=1 vertex of Q has weight <= 1/2.
# Can |Q|=3 at n=5? Then |U|=2, U is bipartite (at most 1 arc u0 -> u1), so S={u0} has N^+[u0]=U,
# N++[u0] = U U Q = V! So H2 = empty, F = {u0}, weight 0!
# What if U has 2 vertices and NO arc between them? Then S = {u0, u1} = U, N^+[S] = U U Q = V! H2 = empty, F = U, weight 0!
# What about |Q|=2 with non-uniform w? Say w=(2/3, 1/3): then u0 -> q0, u1 -> q1, if u0 -> u1 then S={u0} has w'(N^+[u0])=1 > 1/2 and N++[u0] covers q0, q1!
# Wait: what if n=5, |U|=3, |Q|=2 with non-uniform w=(1/2, 1/2)?
# Let's check n=5, |U|=3, |Q|=2 with w=(1/2, 1/2) (to exceed 1/2, EVERY repaired QK must contain BOTH q0 and q1 -> weight 1!).
print("Checking n=5, |U|=3, |Q|=2 (w=(1/2,1/2))...")
# Actually if w=(1/2,1/2), to get >1/2 we need weight 1, i.e., BOTH q0, q1 in F!
# Wait: S subseteq U has w'(N^+_U[S]) > 1/2, so w'(N^+_U[S]) = 1 (covers BOTH u(q0) and u(q1))!
# So N++[S] contains BOTH q0 and q1!
# Wait: H2 = D - N++[S] has NO vertices of Q!
# So Q' subseteq U! Can Q' drop S? If Q' drops S, then R can contain q0, q1... let's test random n=5!
import random
rng = random.Random(1)
max_n5 = Fraction(0)
for _ in range(2000):
    n5 = 5
    adj = [0]*5
    for i in range(3):
        for j in range(i+1, 3):
            if rng.random() < 0.8:
                if rng.random() < 0.5: adj[i] |= (1<<j)
                else: adj[j] |= (1<<i)
    adj[0] |= (1<<3); adj[1] |= (1<<4)
    for q in [3, 4]:
        for u in range(3):
            if not ((adj[u]>>q)&1) and rng.random() < 0.4:
                adj[q] |= (1<<u)
    ok = True
    for u in range(3):
        if not any((adj[x]>>u)&1 for x in range(5)):
            cands_in = [x for x in range(5) if x != u and not ((adj[u]>>x)&1)]
            if not cands_in: ok = False; break
            adj[rng.choice(cands_in)] |= (1<<u)
    if not ok: continue
    bs, bp, ba = test_pruned_lemma1(5, adj, (1<<3)|(1<<4), {3: Fraction(1,2), 4: Fraction(1,2)})
    if bp > max_n5: max_n5 = bp
print("Max pruned on n=5 (2000 random):", max_n5)
