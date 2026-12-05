from fractions import Fraction
import random

# Part 1: On Lane 193/196's exact |B_P|=4, nP=9 obstruction (t* = 12/25),
# let's check what happens when EVERY b in B_P is Type 2 (v* NOT in U(b)) and z_b is non-adjacent to some K_P!
# Recall from Lane 196: w_P = [5, 4, 2, 4, 2, 1, 0, 0, 0], w(v*) = 7 (sum = 25).
# Wait: let's check if we can build a REAL source-free alpha<=2 semicomplete-B digraph
# with S = S_2 where NO single v*-avoiding QK covers ALL of S, and check its exact JSS minimax!

def all_qks(n, adj):
    qks = []
    for u in range(n):
        r1 = {u} | adj[u]
        r2 = set(r1)
        for w in r1: r2 |= adj[w]
        if len(r2) == n: qks.append((u,))
    for u in range(n):
        for v in range(u+1, n):
            if v in adj[u] or u in adj[v]: continue
            r1 = {u, v} | adj[u] | adj[v]
            r2 = set(r1)
            for w in r1: r2 |= adj[w]
            if len(r2) == n: qks.append((u, v))
    return qks

# Build a real source-free alpha<=2 semicomplete-B digraph where S = {0,1,2} (C_3),
# v* = 3, y = 4 (y -> v*, S -> y, so v* NOT in U(b) for ANY b in S!),
# and Z = {5, 6, 7} (v* -> Z, z_i in U(b_i) ONLY: z_i beats {b_i, b_{i+1}} and loses to b_{i+2}!).
# Check if this digraph is valid (source-free, alpha <= 2, D[B] semicomplete, S = S_2, NO v*-avoiding QK covers all of S)!
n = 8
adj = [set() for _ in range(n)]
S = [0, 1, 2]
vstar, y = 3, 4
Z = [5, 6, 7]
# S = C_3: 0->1->2->0
adj[0].add(1); adj[1].add(2); adj[2].add(0)
# S -> y -> v* (so every b in S 2-reaches v*!)
adj[y].add(vstar)
for b in S: adj[b].add(y)
# v* -> Z
for z in Z: adj[vstar].add(z)
# Z -> y (so y doesn't reach Z, and S->y doesn't reach Z!)
for z in Z: adj[z].add(y)
# Z vs S: z_i (5+i) beats b_i and b_{(i+1)%3}, loses to b_{(i+2)%3}!
for i in range(3):
    zi = 5 + i
    adj[zi].add(i)
    adj[zi].add((i + 1) % 3)
    adj[(i + 2) % 3].add(zi)
# Z is a C_3: 5->6->7->5
adj[5].add(6); adj[6].add(7); adj[7].add(5)
# Check properties!
indeg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
U = {}
for u in range(n):
    r1 = {u} | adj[u]
    r2 = set(r1)
    for w in r1: r2 |= adj[w]
    U[u] = set(range(n)) - r2
B = [u for u in range(n) if U[u]]
K = [u for u in range(n) if not U[u]]
ok_alpha = True
for a in range(n):
    for b in range(a+1, n):
        for c in range(b+1, n):
            e = (b in adj[a] or a in adj[b]) + (c in adj[a] or a in adj[c]) + (c in adj[b] or b in adj[c])
            if e == 0: ok_alpha = False
ok_B_semi = all((b in adj[a] or a in adj[b]) for i, a in enumerate(B) for b in B[i+1:])
qks = all_qks(n, adj)
vstar_avoid_cover_S = []
for q in qks:
    if vstar in q: continue
    cov = set(q)
    for u in q: cov |= adj[u]
    if set(S).issubset(cov):
        vstar_avoid_cover_S.append(q)
print("=== Witness2_S2_NoSingleVstarAvoidingQK (n=8) ===")
print(f"indeg={indeg}, alpha<=2: {ok_alpha}, B={B}, K={K}, D[B] semicomplete: {ok_B_semi}")
for b in S:
    non_nb = {u for u in range(n) if u != b and u not in adj[b] and b not in adj[u]}
    print(f"  b={b}: U(b)={U[b]}, V\\N[b]={non_nb}")
print(f"All QKs: {qks}")
print(f"v*-avoiding QKs 1-covering ALL of S: {vstar_avoid_cover_S}")

# Part 2: Check whether in our Witness2_S2, ANY z in Z satisfies N^+_P[b] subseteq N^+_P[z] (if z is adj to all of P)!
# Here for b=0: N^+[0] = {0, 1, 4, 6}, and z_0 = 5 has N^+[5] = {5, 6, 4, 0, 1} => N^+[0] SUBSETEQ N^+[5]!!
for i in range(3):
    zi = 5 + i
    nb_b = {i} | adj[i]
    nb_z = {zi} | adj[zi]
    print(f"  b={i}: N^+[b]={sorted(nb_b)}, z={zi}: N^+[z]={sorted(nb_z)}, N^+[b] <= N^+[z]? {nb_b.issubset(nb_z)}")
