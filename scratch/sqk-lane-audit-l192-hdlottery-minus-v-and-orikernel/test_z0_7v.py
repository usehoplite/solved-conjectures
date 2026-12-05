from fractions import Fraction
import itertools

def enum_qks(n, adj):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in adj:
        out[u].add(v)
        inn[v].add(u)
    npp = [set([u]) | out[u] | set().union(*(out[w] for w in out[u])) for u in range(n)]
    qks = []
    full = set(range(n))
    for r in range(1, n + 1):
        for comb in itertools.combinations(range(n), r):
            S = set(comb)
            if any(out[u] & S for u in S):
                continue
            if set().union(*(npp[u] for u in S)) == full:
                qks.append(frozenset(S))
    return qks, out, inn

# Check 7-vertex: 0->1->2->0, 0->3->1, 0->5->4->3, 5->3, 3->6, 6->0, 6->5
adj7 = [(0,1),(1,2),(2,0),(0,3),(3,1),(0,5),(5,4),(4,3),(5,3),(3,6),(6,0),(6,5)]
qks, out, inn = enum_qks(7, adj7)
in_any = set().union(*qks)
z0 = set(range(7)) - in_any
print("adj7: |qks| =", len(qks), "z0 =", z0)
print("qks containing 6:", [sorted(list(q)) for q in qks if 6 in q])
print("all qks:", [sorted(list(q)) for q in qks])

# Wait! What if we make 4 NOT able to pair with 6?
# How? Suppose 4->7? Or 6->4 is forbidden (gives 3->6->4).
# What if 4 is ALSO in z0?
# Why is 4 in a QK of adj7? Because {4, 6} is a QK!
# Why is {4, 6} a QK? 6->0->1->2, 6->5, 4->3! It reaches everything!
# Notice 6 reaches 2 in 3 steps? Wait: 6->0->1 (dist 2), 4->3->1 (dist 2), 6->0->1->2 (dist 3!)
# OH! {4, 6} DOES NOT REACH 2!! Let's see what qks containing 6 actually are!
