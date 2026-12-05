import itertools

def has_qk_disjoint_from_K(n, adj, K):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in adj:
        out[u].add(v); inn[v].add(u)
    npp = [set([u]) | out[u] | set().union(*(out[w] for w in out[u])) for u in range(n)]
    full = set(range(n))
    R = [u for u in range(n) if u not in K]
    for r in range(1, len(R) + 1):
        for comb in itertools.combinations(R, r):
            S = set(comb)
            if any(out[u] & S for u in S):
                continue
            if set().union(*(npp[u] for u in S)) == full:
                return S
    return None

# Adversarial attempt for |K| = 2:
# K = {0, 1}.
# A1 = {a1} = {2} (2 -> 0, 1 -> 2).
# A2 = {a2} = {3} (3 -> 1, 0 -> 3).
# Complete bipartite between A1 and A2: 2 -> 3.
# Now {2} 2-reaches 0 (2->0), 1 (2->3->1), and ALL of N+(0)!
# To kill {2} as a QK (and any QK containing 2), we need a vertex u in N+(1) \ N+(0)
# NOT 2-reached by 2, with u -> 2!
# Wait: if u -> 2, then u -> 2 -> 0 2-reaches 0!
# And to kill {u, 3}, we need u adjacent to 3:
#   - If u -> 3, then u -> 3 -> 1 2-reaches 1!
#   - If 3 -> u, then 3 covers u!
# Let's try 3 -> u (so {3} covers u, and u -> 2 -> 0)!
# Now check {3}: 3 -> 1 -> N+(1) (covers 1 and 2-reaches ALL of N+(1)!),
#   and 3 -> u -> 2 (2-reaches 2, NOT 0!! Because 3 -> u -> 2 -> 0 is distance 3!!).
# WAIT A SECOND!!
# {3} DOES NOT 2-REACH 0!!
# Let's check EVERY vertex in R = {2, 3, u=4}:
#   2 -> 3 -> 4 -> 2 (C3!), 2 -> 0, 1 -> 2, 3 -> 1, 0 -> 3, 1 -> 4!
#   WAIT: What about {4}? 4 -> 2 -> 0 (2-reaches 0!), 4 -> 2 -> 3 (misses 1!!).
#   Check {2}: 2 -> 0, 2 -> 3 -> 1, 2 -> 3 -> 4 (2-reaches 4!! OOPS! 2 -> 3 -> 4!).
#   SO WE NEED 3 NOT TO POINT TO 4! Instead, 4 -> 3!
#   If 4 -> 3, then 4 -> 3 -> 1 AND 4 -> 2 -> 0! So {4} reaches 0, 1, 2, 3, 4!
#   To kill {4}, add vertex 5 in N+(0) \ N+(1) with 5 -> 4 (so 4 misses 5 and 5 -> 4)!
#   Let's check ALL 6-vertex graphs with K={0,1}, A1={2}, A2={3}, 2->3, R={2,3,4,5}!

base = [(2,0),(1,2),(3,1),(0,3),(2,3)]
# 4 in N+(1)\N+(0): (1,4). 5 in N+(0)\N+(1): (0,5).
base += [(1,4),(0,5)]
# Test all 3^5 orientations of pairs among {2,3,4,5} except (2,3)
pairs = [(2,4),(2,5),(3,4),(3,5),(4,5)]
ce_found = 0
for codes in itertools.product([0, 1, 2], repeat=len(pairs)):
    adj = list(base)
    for (u, v), c in zip(pairs, codes):
        if c == 1: adj.append((u, v))
        elif c == 2: adj.append((v, u))
    q = has_qk_disjoint_from_K(6, adj, {0, 1})
    if q is None:
        ce_found += 1
        print("FOUND |K|=2 CE on n=6!! adj =", adj)
        break
print("n=6 test done, ce_found =", ce_found)

# Try n=7: K={0,1}, A1={2}, A2={3}, 2->3, plus 4,5,6 in R
base7 = [(2,0),(1,2),(3,1),(0,3),(2,3),(1,4),(0,5),(1,6)]
# Add (4,2),(5,4),(6,5) style
pairs7 = [(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
import random
random.seed(42)
ce7 = 0
for _ in range(5000):
    adj = list(base7)
    for u, v in pairs7:
        c = random.choice([0, 1, 2])
        if c == 1: adj.append((u, v))
        elif c == 2: adj.append((v, u))
    if has_qk_disjoint_from_K(7, adj, {0, 1}) is None:
        ce7 += 1
        print("FOUND |K|=2 CE on n=7!! adj =", adj)
        break
print("n=7 test done, ce7 =", ce7)
