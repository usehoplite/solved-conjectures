from fractions import Fraction
from test_c4_knockout import n32, adj32, w32, np_set, npp_set_in_sub
from test_canonical_su import canonical_su_check

# Replace vertex 12 in T32 by a 8-vertex gadget G8 (alpha(G8) = 2):
#   A = {a0, a1, a2} (C_3: a0->a1->a2->a0)
#   b (single vertex)
#   C = {c0, c1, c2} (C_3: c0->c1->c2->c0)
#   d (single vertex)
# Arcs in G8:
#   - A -> b -> C -> d -> A, EXCEPT:
#     ONLY a0 -> b (while b -> a1, a2)? No, we want A and C to be non-adjacent (so alpha=2!),
#     and b and d non-adjacent, and every vertex in A adjacent to b, d, and every vertex in C adjacent to b, d!
#   - Specifically:
#     A -> b (all), b -> C (all),
#     c0 -> d, while d -> c1, c2 (so only c0 beats d; c1, c2 lose to d! Thus I(a_i) = {d}, and ONLY c0 2-dominates d?
#     Wait: c2 -> c0 -> d IS a 2-path! So c2 ALSO 2-dominates d! What about c1? c1 -> c2 -> c0 -> d is dist 3!
#     So in C, c1 does NOT 2-dominate d!!
#     Now put slightly more weight on c2 than c0, c1? Then c1 -> c2 has highest weight in C, so king(M(a_i)) = c1,
#     which FAILS to 2-dominate d!!
#     Symmetrically, make d -> A (all) EXCEPT a1, a2 -> d? No, we want I(c_i) = {b}:
#     make a0 -> b, while b -> a1, a2 (so a1 does NOT 2-dominate b! Put more weight on a2 so king(M(c_i)) = a1!).
#   - Check alpha(G8):
#     Non-edges in G8 are ONLY (A, C) and (b, d)! That's a bipartite non-edge graph (triangle-free!), so alpha(G8) = 2!!
#   - Check: b -> a1, a2 -> ... -> b? Wait: does b have a non-neighbor d? M(b) = {d}, and d -> a0, a1, a2 -> ...
#     Let's just build G8 and test canonical_su_check!!

# Indices: 0..31 except 12 is replaced by:
#   a0=12, a1=32, a2=33, b=34, c0=35, c1=36, c2=37, d=38  (total n = 39)
n39 = 39
g8 = [12, 32, 33, 34, 35, 36, 37, 38]
a0, a1, a2, b, c0, c1, c2, d = g8
adj39 = [0] * n39
for u in range(n32):
    if u == 12: continue
    for v in range(n32):
        if v == 12:
            if (adj32[u] >> 12) & 1:
                for x in g8: adj39[u] |= (1 << x)
        else:
            if (adj32[u] >> v) & 1:
                adj39[u] |= (1 << v)
for v in range(n32):
    if v != 12 and ((adj32[12] >> v) & 1):
        for x in g8: adj39[x] |= (1 << v)

# Internal G8 arcs:
# C3 on A: a0->a1->a2->a0; C3 on C: c0->c1->c2->c0
adj39[a0] |= (1 << a1); adj39[a1] |= (1 << a2); adj39[a2] |= (1 << a0)
adj39[c0] |= (1 << c1); adj39[c1] |= (1 << c2); adj39[c2] |= (1 << c0)
# A vs b: a0 -> b; b -> a1, a2
adj39[a0] |= (1 << b); adj39[b] |= (1 << a1) | (1 << a2)
# b vs C: b -> c0, c1, c2
adj39[b] |= (1 << c0) | (1 << c1) | (1 << c2)
# C vs d: c0 -> d; d -> c1, c2
adj39[c0] |= (1 << d); adj39[d] |= (1 << c1) | (1 << c2)
# d vs A: d -> a0, a1, a2
adj39[d] |= (1 << a0) | (1 << a1) | (1 << a2)

# Weights: split w32[12] = 63/442 across G8 so that a2 has more weight than a0, a1 and c2 has more weight than c0, c1,
# and b, d have small weight (so {b, d} is NOT a QK? Wait: is {b, d} a QK? b -> C, d -> A, so {b, d} IS a QK!!
# Wait: then S_b = {b, d} IS a QK, and w(N^+[{b, d}]) = w32(N^+[12]) = 149/221!!
# HAHA! Even {b, d} works! Let's check!
w39 = w32[:] + [Fraction(0)] * 7
W12 = w32[12]
w39[a0] = W12 * Fraction(1, 10)
w39[a1] = W12 * Fraction(1, 10)
w39[a2] = W12 * Fraction(3, 10)
w39[c0] = W12 * Fraction(1, 10)
w39[c1] = W12 * Fraction(1, 10)
w39[c2] = W12 * Fraction(3, 10)
w39[b] = Fraction(0)
w39[d] = Fraction(0)
assert sum(w39) == 1

ok, info = canonical_su_check(n39, adj39, w39)
print("Adversarial G8 blowup canonical_su_check:", ok, info)

# Now ALSO replace b and d by C3's (Wait: then ALL FOUR sides A, B, C, D are C3's, and {a1, c1} fails, {b1, d1} fails!!):
# Let's test 4-block blowup of C4 where each block of C4 is a C3! (12 vertices replacing 12 -> n = 43, STILL alpha = 2!!)
# Wait: if A->B->C->D->A where ONLY x0 -> Y (and Y -> x1, x2), then:
#   For ANY u in A: M(u) = C, king(M(u)) = c1 (if c2 has highest weight in C),
#   and does {u, c1} 2-dominate D?!
#   - u in A has NO arc to D (D -> A) and its out-neighbors in B only reach C (not D)!
#   - c1 in C has NO arc to D (D -> c1), and its ONLY out-neighbor in C is c2 (which ALSO has D -> c2)!
#   - So {u, c1} DOES NOT 2-DOMINATE D!!
#   AND BY 4-FOLD SYMMETRY, NONE OF THE 12 VERTICES IN THE C4[C3] GADGET HAS A VALID S_u!!
#   WHOA!! TEST THAT RIGHT NOW!!
n43 = 31 + 12
blocks = [[12, 32, 33], [34, 35, 36], [37, 38, 39], [40, 41, 42]]
g12 = [x for blk in blocks for x in blk]
adj43 = [0] * n43
for u in range(n32):
    if u == 12: continue
    for v in range(n32):
        if v == 12:
            if (adj32[u] >> 12) & 1:
                for x in g12: adj43[u] |= (1 << x)
        else:
            if (adj32[u] >> v) & 1:
                adj43[u] |= (1 << v)
for v in range(n32):
    if v != 12 and ((adj32[12] >> v) & 1):
        for x in g12: adj43[x] |= (1 << v)

for k in range(4):
    X = blocks[k]
    Y = blocks[(k + 1) % 4]
    # C3 inside X: X[0] -> X[1] -> X[2] -> X[0]
    adj43[X[0]] |= (1 << X[1]); adj43[X[1]] |= (1 << X[2]); adj43[X[2]] |= (1 << X[0])
    # Between X and Y: X[0] -> all of Y; all of Y -> X[1], X[2]
    for y in Y:
        adj43[X[0]] |= (1 << y)
        adj43[y] |= (1 << X[1]) | (1 << X[2])

# Check alpha(D43) == 2 (non-edges only between blocks[0]&blocks[2] and blocks[1]&blocks[3], bipartite => triangle-free => alpha=2!)
w43 = w32[:] + [Fraction(0)] * 11
for k in range(4):
    X = blocks[k]
    w43[X[0]] = W12 * Fraction(1, 20)
    w43[X[1]] = W12 * Fraction(1, 20)
    w43[X[2]] = W12 * Fraction(3, 20)
assert sum(w43) == 1

ok43, info43 = canonical_su_check(n43, adj43, w43)
print("Adversarial C4[C3] blowup (n=43, alpha=2) canonical_su_check:", ok43, info43)
