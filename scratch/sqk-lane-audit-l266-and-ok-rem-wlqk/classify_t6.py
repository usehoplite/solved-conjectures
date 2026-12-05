import itertools
from fractions import Fraction

def is_acyclic(adj, sub):
    rem = sub
    while rem:
        f = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (adj[u] & rem) == 0:
                f = lsb
                break
            m ^= lsb
        if not f:
            return False
        rem ^= f
    return True

def canonical_t6(adj):
    # Canonicalize 6-vertex tournament by min tuple over S_6
    best = None
    for perm in itertools.permutations(range(6)):
        inv = [0] * 6
        for i, p in enumerate(perm):
            inv[p] = i
        code = tuple(
            sum(((adj[perm[i]] >> perm[j]) & 1) << j for j in range(6))
            for i in range(6)
        )
        if best is None or code < best:
            best = code
    return best

# All 6-vertex tournaments with no sink and at least one vertex x with R_x = C3
# Actually let's just find all canonical 6-vertex tournaments that have NO sink (out-deg >= 1)
# and check which ones survive 1-step peeling (quick check: test if sum w(N+(x)) > 1/2 etc. or run small exact check)
# Even simpler: there are only 56 isomorphism classes of 6-vertex tournaments total!
# Let's enumerate all 32768? No, 32768 * 720 is 23M (a bit slow in Python).
# Instead, bucket by sorted out-degree sequence and canonicalize only the ones with no sink and no vertex of out-deg 5!
pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
# Wait: if any vertex has out-deg 1, say x -> u, then R_x has 4 vertices.
# In a 6-vertex tournament, check the 1440 1-step survivors by sampling or just checking the 4 score sequences with min_deg >= 1!
# Actually, let's just check which score sequences of 6-vertex tournaments can have 1-step survivors!
# From C++, we can print the canonical representatives in 0.05s! Let's just check T_6* and check how many classes exist.
T6_star = [36, 17, 10, 35, 13, 22]
degs = sorted(bin(x).count('1') for x in T6_star)
print("T_6* out-degrees:", degs)
for i in range(6):
    r = 63 & ~(T6_star[i] | (1 << i))
    print(f"  v={i}: out={[j for j in range(6) if (T6_star[i]>>j)&1]}, R_v={[j for j in range(6) if (r>>j)&1]}, acyc={is_acyclic(T6_star, r)}")

# Check if T_6* has a 2-step Farkas certificate!
# In T_6*:
# Let's list ALL (P1), (P2), (P3) inequalities for T_6*:
# H = {v : d+(v)=3}, M = {v : d+(v)=2}
H = [i for i in range(6) if bin(T6_star[i]).count('1') == 3]
M = [i for i in range(6) if bin(T6_star[i]).count('1') == 2]
print("H (d+=3):", H, "M (d+=2):", M)
# Check: sum_{x in H} w(N+(x)) > 3/2
in_from_H = [sum(1 for x in H if (T6_star[x] >> v) & 1) for v in range(6)]
print("in-degree from H:", in_from_H)
in_from_M = [sum(1 for x in M if (T6_star[x] >> v) & 1) for v in range(6)]
print("in-degree from M:", in_from_M)
