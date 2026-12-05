from fractions import Fraction

# Construct the exact edge case:
# u* = 0, A = {1} (a = 1), m = 2 (m -> 0, 1 not~ 2)
# B = {3, 4, 5, 6, 7}:
#   B^- = {3} (3 -> 2)
#   B^0 cap S_bad = {4} (4 not~ 2, 3 -> 4)
#   B^0 cap B_good = {5, 6, 7} (all not~ 2, all -> 3 so they reach 2 in 2 steps!)
# Make a = 1 -> ALL of B^0 = {4, 5, 6, 7}, and 1 -> 3!
# Make B^0 = {4, 5, 6, 7} a tournament where 4 beats 5, 6 (not 7), and {5, 6, 7} = C3!
n = 8
adj = [0] * n
adj[0] |= (1 << 1) # u* -> a
adj[2] |= (1 << 0) # m -> u*
# 1 not~ 2 (so a in A^0)
# B^- = {3}: 3 -> 2, 3 -> 4
adj[3] |= (1 << 2) | (1 << 4)
# B^0 cap B_good = {5, 6, 7}: all -> 3
for v in [5, 6, 7]:
    adj[v] |= (1 << 3)
# {5, 6, 7} = C3: 5->6->7->5
adj[5] |= (1 << 6); adj[6] |= (1 << 7); adj[7] |= (1 << 5)
# 4 beats 5, 6; 7 beats 4 (so 4 is in B^0 cap S_bad: 4 -> 5, 6, wait: 4 -> 5 -> 3 -> 2 is dist 3, so 4 not in N++ to 2! Wait: 4 -> 5 -> 3 doesn't reach 2 in 2 steps, so 4 IS in S_bad!)
adj[4] |= (1 << 5) | (1 << 6)
adj[7] |= (1 << 4)
# a = 1 -> {3, 4, 5, 6, 7}
for v in [3, 4, 5, 6, 7]:
    adj[1] |= (1 << v)

# Check triangle-free G, SC, and exact coverage of C on w = [0, 1, 0, 0, 3, 2, 2, 2] (W=10, X=0.1, W0=0.3, Z20=0.6)!
np = [(1 << v) | adj[v] for v in range(n)]
r2 = [0] * n
for v in range(n):
    m = np[v]; x = m
    while m: lsb = m & -m; x |= adj[lsb.bit_length() - 1]; m ^= lsb
    r2[v] = x
G = [0] * n
for u in range(n):
    for v in range(n):
        if u != v and not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
            G[u] |= (1 << v)
tf = all(not (((G[u] >> v) & 1) and (G[u] & G[v])) for u in range(n) for v in range(u+1, n))
print("Triangle-free G:", tf)
print("Is 2 in r2[0] (m in N++(u*)):", bool((r2[0] >> 2) & 1))
print("Is 2 in r2[4]:", bool((r2[4] >> 2) & 1))

w = [0, 1, 0, 0, 3, 2, 2, 2] # sum = 10
W = sum(w)
def ws(mask):
    return sum(w[i] for i in range(n) if (mask >> i) & 1)

print("Candidates in C (and whether QK):")
# {m}, {m, b} for b in {4,5,6,7}, {u*, b} for b in {3,5,6,7}
for name, q, npl, rr in [
    ("{2}", (2,), np[2], r2[2]),
    ("{2,4}", (2,4), np[2]|np[4], r2[2]|r2[4]),
    ("{2,5}", (2,5), np[2]|np[5], r2[2]|r2[5]),
    ("{2,6}", (2,6), np[2]|np[6], r2[2]|r2[6]),
    ("{2,7}", (2,7), np[2]|np[7], r2[2]|r2[7]),
    ("{0,3}", (0,3), np[0]|np[3], r2[0]|r2[3]),
    ("{0,5}", (0,5), np[0]|np[5], r2[0]|r2[5]),
    ("{0,6}", (0,6), np[0]|np[6], r2[0]|r2[6]),
    ("{0,7}", (0,7), np[0]|np[7], r2[0]|r2[7]),
    ("{1,2} [EXTRA!]", (1,2), np[1]|np[2], r2[1]|r2[2]),
]:
    print(f"  {name:15s}: QK={rr==255!s:5s}, cov={ws(npl)}/{W}")
