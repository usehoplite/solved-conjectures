import random
from fractions import Fraction

def precompute(n, adj):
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
    return np, r2, G

# Construct n=9 graph with u*=0, A={1} (A^0), m=2 (m->0, 1 not~ 2),
# B^-={3} (3->2, 3->4,5,6), B^0 cap S_bad={4,5,6} (C3!), B^0 cap B_good={7,8} (both -> 3)!
# Make B^0 cap S_bad -> B^0 cap B_good (4,5,6 -> 7,8) so 7,8 do NOT cover 4,5,6!
# Make a=1 -> B^0 = {4,5,6,7,8} and 1 -> 3!
n = 9
adj = [0] * n
adj[0] |= (1 << 1)
adj[2] |= (1 << 0)
adj[3] |= (1 << 2) | (1 << 4) | (1 << 5) | (1 << 6)
adj[4] |= (1 << 5) | (1 << 7) | (1 << 8)
adj[5] |= (1 << 6) | (1 << 7) | (1 << 8)
adj[6] |= (1 << 4) | (1 << 7) | (1 << 8)
adj[7] |= (1 << 3) | (1 << 8)
adj[8] |= (1 << 3)
for v in range(3, 9):
    adj[1] |= (1 << v)

np, r2, G = precompute(n, adj)
full = (1 << n) - 1
tf = all(not (((G[u] >> v) & 1) and (G[u] & G[v])) for u in range(n) for v in range(u+1, n))
print("n=9 adversarial Subcase B: triangle-free G =", tf)
# Check w = [0, 2, 0, 0, 1, 1, 1, 2, 2] (W=9: X=2/9, W0=3/9, Z20=4/9)
w = [0, 2, 0, 0, 1, 1, 1, 2, 2]
W = sum(w)
def ws(mask): return sum(w[i] for i in range(n) if (mask >> i) & 1)
B0 = [4, 5, 6, 7, 8]
Bgood = [3, 7, 8]
best_C = 0
for qname, npl, rr in (
    [("{2}", np[2], r2[2])] +
    [(f"{{2,{b}}}", np[2]|np[b], r2[2]|r2[b]) for b in B0] +
    [(f"{{0,{b}}}", np[0]|np[b], r2[0]|r2[b]) for b in Bgood]
):
    c = ws(npl)
    if rr == full: best_C = max(best_C, c)
    print(f"  {qname:8s}: QK={rr==full!s:5s}, cov={c}/{W}")
print(f"Best in C: {best_C}/{W} = {Fraction(best_C, W)}")
# Wait: what if we reverse 4,5,6 -> 7,8 to 7,8 -> 4,5,6? Then {0,7} covers 4,5,6!
# What if w = [0, 3, 0, 0, 2, 2, 2, 5, 5]? (W=19: X=3, W0=6, Z20=10)
# Wait: in the graph above, {2,4} covers {4,5,7,8} = 1+1+2+2 = 6/9 > 1/2!
# Why? Because 4 -> 7, 8!!
# To stop {2,4} from covering 7,8, make 7,8 -> 4,5,6!
# AND THEN {0,7} covers 1, 7, 8, 4, 5, 6 = 9/9!!
# WAIT A SECOND!!
# CHECK THE BIPARTITE TOURNAMENT BETWEEN W_0 (B^0 cap S_bad) AND Z_2^0 (B^0 cap B_good):
# For EVERY v in W_0 and EVERY z in Z_2^0:
#   - If v -> z: {m, v} covers z!
#   - If z -> v: {u*, z} covers v!
# AND IN {m, v} (weight w(v)) + {u*, z} (weight w(z)), EVERY PAIR (v, z) IS ALREADY COVERED!
# Wait: try w = [0, 4, 0, 0, 1, 1, 1, 4, 4] (W=15) with 7->4,5,6 and 4,5,6->8!
adj2 = list(adj)
for v in [4, 5, 6]:
    adj2[v] &= ~(1 << 7)
    adj2[7] |= (1 << v)
np2, r22, G2 = precompute(n, adj2)
w2 = [0, 4, 0, 0, 1, 1, 1, 4, 4] # W=15
W2 = sum(w2)
def ws2(mask): return sum(w2[i] for i in range(n) if (mask >> i) & 1)
best_C2 = max(
    [ws2(np2[2]) if r22[2]==full else 0] +
    [ws2(np2[2]|np2[b]) if (r22[2]|r22[b])==full else 0 for b in B0] +
    [ws2(np2[0]|np2[b]) if (r22[0]|r22[b])==full else 0 for b in Bgood]
)
print(f"Variant 2 (7->4,5,6->8) best in C: {best_C2}/{W2} = {Fraction(best_C2, W2)}")
