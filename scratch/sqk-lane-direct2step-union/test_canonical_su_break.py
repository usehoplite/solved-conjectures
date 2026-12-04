from fractions import Fraction
from test_c4_knockout import n32, adj32, w32
from test_canonical_su import canonical_su_check

# Fix the C4[C3] adversarial test where ALL of block k -> ALL of block k+1 EXCEPT
# NO: we want block k+1 -> block k+2, and for block k -> block k+1:
#   ONLY X[0] -> all of Y, and Y -> X[1], X[2] IS NOT symmetric if we also want Y to NOT beat X[0]!
#   Wait: in my previous loop, for k=3 (X=D, Y=A): D[0] -> A AND A -> D[1], D[2]!
#   So A[0] had arcs to D[1], D[2]! That's why A[0] 2-dominated D!
#   To make ALL of D -> ALL of A (so NO vertex of A has an arc to D!), we need:
#   - Between A and B: ALL of A -> ALL of B
#   - Between B and C: ALL of B -> ALL of C
#   - Between C and D: ONLY c0 -> ALL of D, while ALL of D -> c1, c2?
#     Wait: if ALL of D -> c1, c2, then c1 does NOT 2-dominate D (c1 -> c2 -> c0 -> D is dist 3!)
#     AND ALL of D -> ALL of A, so A does NOT 2-dominate D either!
#   - Let's check ALL 4 blocks with:
#     k=0..3: ONLY X[0] -> Y[0], Y[1], Y[2] AND X[1], X[2] have NO arc to Y? No, we need alpha=2, so every pair between X and Y MUST have an arc!
#     If Y -> X[1], X[2], then X[1] has an arc FROM Y, which means when we look at Y, Y -> X[1], X[2] helps Y 2-dominate X!
#     WAIT A SECOND!!
#     THAT MEANS: in any C4[C3] with alpha=2, you CANNOT simultaneously make Y -> X[1], X[2] (to block X[1] from reaching Y)
#     WITHOUT giving Y arcs to X[1], X[2] (which lets Y reach X)!!
#   - Let's test BOTH! Make A -> B (all), B -> C (all), C -> D (c0 -> D, D -> c1, c2), D -> A (all)!
#     Wait: then for a in A, S_a = {a, c1} misses D!
#     What about b in B? M(b) = D, and D -> A, while B -> C -> ... so {b, d} IS a QK!
#     Aha! To ALSO kill {b, d}, we need B -> C to have ONLY b0 -> C (C -> b1, b2), OR D -> A to have ONLY d0 -> A (A -> d1, d2)!
#     If C -> b1, b2 AND D -> c1, c2, then for b in B, M(b) = D, and {b, d1} misses A (if only d0 -> A)!
#     Wait: if A -> d1, d2, then for a in A, a -> d1, d2 -> ... -> d0! So a 2-dominates ALL of D!!
#     Let's test if we make ONLY c0 -> d0 (and d1, d2 -> c0? No, D -> c1, c2 and c0 -> d0, d1, d2):
#     Let's just run a quick randomized search over orientations of C4[C3] (keeping A-C and B-D non-adjacent)!

import random
random.seed(12345)
blocks = [[12, 32, 33], [34, 35, 36], [37, 38, 39], [40, 41, 42]]
g12 = [x for blk in blocks for x in blk]
n43 = 43
W12 = w32[12]

# Base arcs outside g12
base_adj = [0] * n43
for u in range(n32):
    if u == 12: continue
    for v in range(n32):
        if v == 12:
            if (adj32[u] >> 12) & 1:
                for x in g12: base_adj[u] |= (1 << x)
        else:
            if (adj32[u] >> v) & 1:
                base_adj[u] |= (1 << v)
for v in range(n32):
    if v != 12 and ((adj32[12] >> v) & 1):
        for x in g12: base_adj[x] |= (1 << v)

w43 = w32[:] + [Fraction(0)] * 11
for k in range(4):
    X = blocks[k]
    w43[X[0]] = W12 * Fraction(1, 20)
    w43[X[1]] = W12 * Fraction(1, 20)
    w43[X[2]] = W12 * Fraction(3, 20)

fails = 0
for trial in range(500):
    adj = base_adj[:]
    # Random tournament inside each block, random orientation between adjacent blocks (k, k+1)
    for k in range(4):
        X = blocks[k]
        Y = blocks[(k + 1) % 4]
        # C3 inside X
        adj[X[0]] |= (1 << X[1]); adj[X[1]] |= (1 << X[2]); adj[X[2]] |= (1 << X[0])
        for x in X:
            for y in Y:
                if random.random() < 0.7:
                    adj[x] |= (1 << y)
                else:
                    adj[y] |= (1 << x)
    ok, info = canonical_su_check(n43, adj, w43)
    if not ok:
        fails += 1
        print(f"FOUND CE for Canonical S_u at trial {trial}!")
        break
print(f"Canonical S_u on 500 random C4[C3] blowups of T32: {fails} failures!")
