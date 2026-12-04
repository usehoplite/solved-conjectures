# Check if we can block ALL r in R \ S_u for u in K!
# In Paley_7, for u = {0, 1, 4}, R \ S_u = {2, 3, 5, 6}.
# The 4 vertices of R \ S_u have out-neighborhoods inside R \ S_u:
# 2 -> {3, 6}  => req(2) = {2, 3, 6}
# 3 -> {5}     => req(3) = {3, 5}
# 5 -> {2, 6}  => req(5) = {2, 5, 6}
# 6 -> {3}     => req(6) = {3, 6}
# Now suppose y2 in K blocks 2 inside N^-(u), and y5 in K blocks 5 inside N^-(u)!
# Look at y2 and y5:
# - y2 must beat {2, 3, 6}, so 5 -> y2 (since y2 only beats 3 vertices of R!).
# - y5 must beat {2, 5, 6}, so 3 -> y5 (since y5 only beats 3 vertices of R!).
# Wait: y2 beats 2, 3, 6, so 5 -> y2.
# And y5 beats 2, 5, 6, so 3 -> y5.
# NOW CHECK THE ARC BETWEEN y2 AND y5!!
# - For y2 to block 2 inside N^-(u): y2 must beat EVERY z in N^-(u) cap K that LOSES to 2. Does y5 lose to 2? NO, y5 beats 2!
# - For y5 to block 5 inside N^-(u): y5 must beat EVERY z in N^-(u) cap K that LOSES to 5. Does y2 lose to 5? YES! 5 -> y2!
#   So y5 MUST BEAT y2 (y5 -> y2)!
# - What about y3 blocking 3? y3 beats {3, 5, ?}. Since y3 beats 3 and 5, y3 loses to either 2 or 6 (at least one!).
#   If 2 -> y3, then y2 -> y3!
# - What about y6 blocking 6? y6 beats {3, 6, ?}.
# Let's check if a 7-equivariant (or cyclic) orientation of the 21 triples, or 21+21 triples, has 0 R-kings!

def make_paley(p):
    qr = set((x * x) % p for x in range(1, p))
    adj = [0] * p
    for i in range(p):
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                adj[i] |= (1 << j)
    return adj

p7 = make_paley(7)
# Check the induced subtournament on R \ S for EVERY 3-set S of Paley_7!
from itertools import combinations
no_source_count = 0
for c in combinations(range(7), 3):
    S = set(c)
    comp = [v for v in range(7) if v not in S]
    has_src = False
    for v in comp:
        out_deg = sum(1 for w in comp if (p7[v] >> w) & 1)
        if out_deg == 3:
            has_src = True
    if not has_src:
        no_source_count += 1
print(f"Out of 35 3-sets of Paley_7, {no_source_count} have complement with NO source (so max out-deg in comp is 2).")

# WAIT A SECOND!
# In mode=0, we had 21 vertices in K, and we forced arcs i->j whenever u1 in S_j and r1 not in S_j.
# Let's check for u = K(0,1,4) which y in K(21) have {2,3,6} subseteq S_y and {2,5,6} subseteq S_y!
arcs = []
triples = []
for r in range(7):
    for u in range(7):
        if (p7[r] >> u) & 1:
            ws = [w for w in range(7) if ((p7[r] >> w) & 1) and ((p7[w] >> u) & 1)]
            arcs.append((r, u, ws[0]))
            triples.append(frozenset([r, u, ws[0]]))

print("Is {2,3,6} in 21 triples?", frozenset([2,3,6]) in triples)
print("Is {2,5,6} in 21 triples?", frozenset([2,5,6]) in triples)
# Check ALL 4-sets comp = R \ S_u for u in the 21 triples:
# For each r in comp, is {r} U (N+(r) cap comp) of size 3 ALWAYS in the 21 triples?
missing = 0
for S in triples:
    comp = [v for v in range(7) if v not in S]
    for r in comp:
        req = frozenset([r] + [w for w in comp if (p7[r] >> w) & 1])
        if len(req) == 3 and req not in triples:
            missing += 1
print("Missing size-3 req sets from the 21 triples:", missing)
