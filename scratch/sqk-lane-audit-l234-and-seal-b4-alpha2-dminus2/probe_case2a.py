from fractions import Fraction
from probe_seal_t2 import all_qks, n_plus_closed, n_plus2_closed, has_alpha_le_2

# Try to build a Case 2A (z0 = z1 = 4) graph with b=0.2, r=0.4, s=0.4, a=0
# B = {0,1,2,3}, z0 = 4 blocks BOTH I0={0,2} and I1={1,3}
# R0 = {5,6,7} (C3: 5->6->7->5), all -> 4, no B -> R0
# S0 = {8,9,10} (C3: 8->9->10->8), non-adj 4, ALL B -> S0!
# Wait: if 4 -> {0,1,2,3} (all of B), and B -> S0, is alpha <= 2?
# Check {4, s, b}: 4 -> b so no independent 3-set!
# Check {4, s1, s2}: S0 is a C3 tournament so s1-s2 adjacent!
# Check {0, 2, s}: 0 -> s, 2 -> s so adjacent!
# Check {r1, r2, s}: R0 is a C3 tournament so adjacent!
# Check {r, b1, b2}: r hits at least one of {0,2} and {1,3}!
# WHAT ABOUT R0 <-> S0?! To make R0 and S0 not cover each other:
# Wait: if S0 -> R0 (all of S0 beats R0), then S0 covers R0!
# If R0 -> S0 (all of R0 beats S0), then R0 covers S0!
# What if R0 and S0 are NON-ADJACENT?! Wait: {4, s, r} has r -> 4, so R0 and S0 CAN have non-edges!
#Wait: if r in R0 and s in S0 are non-adjacent, then {r, s} IS A z0-AVOIDING QK!!
# WHOA!! STOP EVERYTHING!!
# IF r IN R0 AND s IN S0 ARE NON-ADJACENT, THEN {r, s} IS A z0-AVOIDING QK!!
# Let's build this graph and check EVERY QK on it!!

adj = {i: set() for i in range(11)}
adj[0].add(1); adj[1].add(2); adj[2].add(3); adj[3].add(0)
adj[4] |= {0, 1, 2, 3} # z0 -> all B
# R0 = {5,6,7}
for u, v in [(5,6),(6,7),(7,5)]:
    adj[u] |= {v, 4, 0, 1} # hits {0,2} and {1,3}; misses 2,3? Wait: if 5->0,1 and non-adj 2,3, {5,2} covers B!
# S0 = {8,9,10}
for u, v in [(8,9),(9,10),(10,8)]:
    adj[u].add(v)
    for b in [0,1,2,3]:
        adj[b].add(u) # ALL B -> S0!
# Between R0 and S0: try ALL non-edges? Wait: if r non-adj s, then {r, s} is a QK!
# What if we make 5->8, 6->9, 7->10 and reverse for others (balanced tournament)?
for i, r in enumerate([5,6,7]):
    for j, s in enumerate([8,9,10]):
        if i == j: adj[r].add(s)
        else: adj[s].add(r)

V = set(range(11))
print("alpha <= 2:", has_alpha_le_2(11, adj))
kings = {u for u in range(11) if n_plus2_closed(adj, {u}) == V}
print("kings:", kings)
print("4 blocks I0?", 4 not in n_plus2_closed(adj, {0,2}), "blocks I1?", 4 not in n_plus2_closed(adj, {1,3}))

# Test weights: b=20 (put 20 on vertex 3, which R0 misses!), R0: 13,13,14 (tot 40), S0: 13,13,14 (tot 40)
p = {3: 20, 5: 13, 6: 13, 7: 14, 8: 13, 9: 13, 10: 14}
qks = all_qks(11, adj)
qks_av = [Q for Q in qks if 4 not in Q]
qks_hit = [Q for Q in qks if 4 in Q]
best_av = max((sum(p.get(v, 0) for v in n_plus_closed(adj, Q)), Q) for Q in qks_av)
best_hit = max((sum(p.get(v, 0) for v in n_plus_closed(adj, Q)), Q) for Q in qks_hit)
print("b=20,r=40,s=40: best_av =", best_av, "best_hit =", best_hit, "50/50 =", (best_av[0]+best_hit[0])/2)

# Now test with R0 -> {0,1,2,3} (all B) and S0 -> R0 (all) vs R0 -> S0 (all) vs balanced!
# Wait: in our graph above, 8 -> 6,7 (2/3 of R0) AND 8 -> 9 (2/3 of S0)! So {8} covers 2/3 of R0 U S0 = 53/100!!
# WHAT IF R0 -> {0,1,2,3} AND R0 <-> S0 has 1/2 each way?!
# Wait: BY THEOREM 3.4 ON R0 U S0, THERE IS ALWAYS A QK COVERING >= 1/2 OF R0 U S0 = 40/100!
# PLUS in our graph, 5 -> 0,1 and non-adj 2,3, so {5, 2} covers B (20) + 5,6 (26) + 8 (13) = 59/100!!

# Try making R0 -> {0,1,2,3} (so NO {r, b} pairs) and B -> S0 (all), and R0, S0 BOTH huge tournaments!
adj2 = {i: set() for i in range(11)}
adj2[0].add(1); adj2[1].add(2); adj2[2].add(3); adj2[3].add(0)
adj2[4] |= {0, 1, 2, 3}
for u, v in [(5,6),(6,7),(7,5)]:
    adj2[u] |= {v, 4, 0, 1, 2, 3} # R0 -> ALL B!
for u, v in [(8,9),(9,10),(10,8)]:
    adj2[u].add(v)
    for b in [0,1,2,3]: adj2[b].add(u)
# Make ALL S0 -> R0? Then {8} covers ALL of R0 (40) + 2/3 S0 (26) = 66!
# Make ALL R0 -> S0? Then {5} covers ALL of B (20) + 2/3 R0 (26) + ALL of S0 (40) = 86!
# Make half R0 -> S0 and half S0 -> R0:
for i, r in enumerate([5,6,7]):
    for j, s in enumerate([8,9,10]):
        if (i - j) % 3 == 0: adj2[r].add(s)
        else: adj2[s].add(r)
qks2 = all_qks(11, adj2)
qks2_av = [Q for Q in qks2 if 4 not in Q]
qks2_hit = [Q for Q in qks2 if 4 in Q]
best_av2 = max((sum(p.get(v, 0) for v in n_plus_closed(adj2, Q)), Q) for Q in qks2_av)
best_hit2 = max((sum(p.get(v, 0) for v in n_plus_closed(adj2, Q)), Q) for Q in qks2_hit)
print("adj2 (R0->all B): best_av =", best_av2, "best_hit =", best_hit2, "50/50 =", (best_av2[0]+best_hit2[0])/2)
