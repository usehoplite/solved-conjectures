from fractions import Fraction

# Construct a small source-free digraph D where:
# S = {0}, N+(0) = {1}, U_safe = {1} (N-(1) = {0} subseteq N+[0]={0,1}),
# C = {2} subseteq N+(1) \ {0,1} (arc 1->2),
# D'' = D - {0,1,2} = {3,4,5} is a directed 3-cycle 3->4->5->3 (source-free!).
# Add arc 3->0 so 0 is not a source, and Q'' = {3} is a valid WSQK of D''!
# Notice: Q'' = {3} has arc 3->0, so S \ N+(Q'') = empty!
# Thus Q = Q'' u (S \ N+(Q'')) = {3}!
# Does Q = {3} 2-reach c = 2?!
# Out-neighbors of 3: {4, 0}. Out-neighbors of {4, 0}: {5, 1}.
# Vertex 2 is at distance 3 from 3 (3 -> 0 -> 1 -> 2)! NOT 2-reached!

n = 6
arcs = [
    (0, 1),   # s -> u (u in U_safe)
    (1, 2),   # u -> c (c in C)
    (2, 4),   # optional: make 2 not a sink if desired
    (3, 4), (4, 5), (5, 3),  # D'' = C3
    (3, 0),   # arc from D'' to S (makes D source-free!)
]
out = [set() for _ in range(n)]
inn = [set() for _ in range(n)]
for u, v in arcs:
    out[u].add(v); inn[v].add(u)

def is_sf(verts):
    V = set(verts)
    return all(len(inn[v] & V) > 0 for v in V)

def reach2(Q):
    r = set(Q)
    for u in Q:
        r |= out[u]
        for x in out[u]:
            r |= out[x]
    return r

S = {0}
NpS = out[0]
NpCl = S | NpS
U_safe = {u for u in NpS if inn[u].issubset(NpCl)}
C = {2}
Vpp = set(range(n)) - (NpCl | C)

print("D source-free:", is_sf(range(n)))
print("S:", S, "N+(S):", NpS, "U_safe:", U_safe, "C:", C, "V(D''):", Vpp)
print("D'' source-free:", is_sf(Vpp))
print("C subseteq N+(U_safe) \\ N+[S]:", C.issubset(set().union(*(out[u] for u in U_safe)) - NpCl))

# Weight w = [1, 1, 0, 1, 1, 1]: w(S)=1 <= w(N+(S))+w(C)=1, and w(Q'') = w({3}) = 1 <= 3/2 = w(V(D''))/2
w = [1, 1, 0, 1, 1, 1]
Qpp = {3}
print("Q'' is QK of D'':", all(v in (Qpp | (out[3] & Vpp) | (out[4] & Vpp)) for v in Vpp))
print("w(Q'') <= w(V'')/2:", sum(w[v] for v in Qpp) * 2 <= sum(w[v] for v in Vpp))

Q_lifted = Qpp | (S - set().union(*(out[q] for q in Qpp)))
print("Lifted Q = Q'' u (S \\ N+(Q'')):", Q_lifted)
print("2-reach(Q_lifted):", sorted(reach2(Q_lifted)), "Missed vertices:", sorted(set(range(n)) - reach2(Q_lifted)))

# What if we try to patch by adding c=2 to Q? Here w(2)=0 so w({3,2})=1 <= 5/2,
# BUT what if w(2) is HUGE (e.g., w = [1, 0, 10, 1, 1, 1])?
# Then w(S)=1 <= w(N+(S))+w(C)=10, w(Q'')=1 <= 3/2, yet adding 2 gives w=11 > 7!
w2 = [1, 0, 10, 1, 1, 1]
print("With w2 =", w2, "W/2 =", Fraction(sum(w2), 2))
print("  w2(S) <= w2(N+(S))+w2(C):", w2[0] <= w2[1] + w2[2])
print("  Q''={3} is WSQK of D'' with w2(Q'')=1 <= 3/2, lifted Q={3} misses vertex 2,")
print("  and Q'' u {2} has weight", w2[3] + w2[2], ">", Fraction(sum(w2), 2), "!")
