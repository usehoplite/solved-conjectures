from fractions import Fraction
import random

# Let's build W30_noncop (and W26_noncop) from scratch and test the FULL QK LP (including {u, m} for u in T)!
# Recall W30_noncop structure from sc_26340de92f163b571d14d3bc98288f0ed99075bb36d7c8cddf8a0b1f4e36272b:
# T = {0, 1, 2} (a directed 3-cycle 0->1->2->0),
# For each u in T, k_u = |B(u)| = 2, disjoint B(u) subseteq S_ok:
# Say B(0) = {3, 4}, B(1) = {5, 6}, B(2) = {7, 8} (so X = {3,4,5,6,7,8}, |X|=6).
# M(b) cap T = empty, and two K_{3,3} non-edge blocks X x Y!
# Wait: |X| = 6 split into X1={3,4,5} and X2={6,7,8}, and Y = Y1 u Y2 (|Y|=6: Y1={9,10,11}, Y2={12,13,14}),
# with non-edges X1 x Y1 and X2 x Y2 (each vertex in X u Y has non-degree 3!).
# And for u in T to have B(u) = {b1, b2}:
#   b1 -> u, b2 -> u, and every w in N^+(u) must NOT beat b1 or b2!
# Wait: for u=0, N^+(0) = {1} u ... if 0->1, then 1 must NOT beat 3 or 4, so 3->1, 4->1 (or non-edge, impossible since M(b) cap T = empty).
# And to make b1, b2 be the ONLY blockers of 0, 0 needs an out-neighbor? Wait: if 0 beats some z, z can't beat 3 or 4.
# What about M(0)? If M(0) has vertices in S_ok (say Z = remaining vertices), then u in T has non-edges to M(u) subseteq Z!
# Let's construct a clean family of B-covered-irreducible alpha<=2, Delta(D_bar)<=3 digraphs with k_u=2!

def analyze_digraph(n, adj, name=""):
    # adj[u] = set of out-neighbors
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    M = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and v not in adj[u] and u not in adj[v]:
                M[u].add(v)
    max_M = max(len(M[u]) for u in range(n))
    # check alpha <= 2 (no triangle in M)
    tri = 0
    for u in range(n):
        for v in M[u]:
            if v > u and (M[u] & M[v]):
                tri += 1
    # compute 2-reachability and B(u)
    reach2 = [set() for _ in range(n)]
    B = [set() for _ in range(n)]
    for u in range(n):
        r = {u} | adj[u]
        for w in adj[u]:
            r |= adj[w]
        reach2[u] = r
        B[u] = set(range(n)) - r
    S_ok = [u for u in range(n) if not B[u]]
    T = [u for u in range(n) if B[u]]
    M_QK = {u: [m for m in M[u] if not (B[u] & B[m])] for u in T}
    print(f"{name}: n={n} Delta(D_bar)={max_M} alpha<=2:{tri==0} |S_ok|={len(S_ok)} |T|={len(T)} "
          f"|B(u)|={[len(B[u]) for u in T]} |M_QK(u)|={[len(M_QK[u]) for u in T]}")
    return M, B, S_ok, T, M_QK

# Let's build a W_k2 gadget with n = 18:
# T = {0, 1, 2} (3-cycle 0->1->2->0)
# X = {3,4,5,6,7,8} (B(0)={3,4}, B(1)={5,6}, B(2)={7,8})
# Y = {9,10,11,12,13,14} (non-edges X1 x Y1 and X2 x Y2)
# M_T = {15, 16, 17}: non-edges 0-15, 1-16, 2-17!
# Arcs:
# - T -> T: 0->1->2->0
# - X -> T: ALL of X beats ALL of T! (So for u in T, N^+(u) cap X = empty, and B(u) gets {b1,b2} if Y beats u except...)
#   Wait: if ALL of X beats T, then u=0 needs to 2-reach X \ {3,4} = {5,6,7,8}!
#   Since 0->1, 1 doesn't beat X, so 0 needs out-neighbors in Y or M_T that beat {5,6,7,8} and do NOT beat {3,4}!
#   Specifically: 0 -> y in Y1={9,10,11}? Notice Y1 has NON-EDGES to {3,4,5}! So y in Y1 does NOT beat {3,4}, and CAN beat {6,7,8}!
#   And for 5: 0 -> 16 (in M_T), 16 -> 5 (and 3->16, 4->16)!
# Let's verify this 18-vertex construction!
def build_k2_gadget():
    n = 18
    adj = [set() for _ in range(n)]
    T = [0, 1, 2]
    X1, X2 = [3, 4, 5], [6, 7, 8]
    Y1, Y2 = [9, 10, 11], [12, 13, 14]
    Z = [15, 16, 17] # non-edges: 0-15, 1-16, 2-17
    non_edges = set()
    for x in X1:
        for y in Y1:
            non_edges.add((x, y)); non_edges.add((y, x))
    for x in X2:
        for y in Y2:
            non_edges.add((x, y)); non_edges.add((y, x))
    for i in range(3):
        non_edges.add((i, Z[i])); non_edges.add((Z[i], i))

    def set_arc(u, v):
        assert (u, v) not in non_edges and u != v
        adj[u].add(v)
        adj[v].discard(u)

    # Start with a default tournament on all adjacent pairs, then override carefully
    # T: 0->1->2->0
    set_arc(0, 1); set_arc(1, 2); set_arc(2, 0)
    # X: tournament (say cyclic / regular)
    X = X1 + X2
    for i in range(6):
        for j in range(i+1, 6):
            if (j - i) % 6 in (1, 2, 3): set_arc(X[i], X[j])
            else: set_arc(X[j], X[i])
    # Y: tournament
    Y = Y1 + Y2
    for i in range(6):
        for j in range(i+1, 6):
            if (j - i) % 6 in (1, 2, 3): set_arc(Y[i], Y[j])
            else: set_arc(Y[j], Y[i])
    # Z: 15->16->17->15
    set_arc(15, 16); set_arc(16, 17); set_arc(17, 15)
    # X -> T (all of X beats T)
    for x in X:
        for t in T:
            set_arc(x, t)
    # T -> Y: 0->9, 1->10, 2->11 (and Y -> T for others? Wait: if 0->9, 9 has non-edges to 3,4,5 so 9 doesn't beat 3,4!)
    # Wait: for 1 (B(1)={5,6}): 1->12? 12 has non-edges to {6,7,8}, and 5->12!
    # Let's just set:
    # B(0)={3,4}, B(1)={5,6}, B(2)={7,8}
    # Give 0 -> {9} (and Y\{9} -> 0), 1 -> {12} (and Y\{12} -> 1), 2 -> {13} (and Y\{13} -> 2)
    # And T -> Z: 0->16, 17->0; 1->17, 15->1; 2->15, 16->2
    # Wait: for B(0)={3,4} to be NOT 2-reached by 0:
    # N^+(0) = {1, 9, 16}. None of {1, 9, 16} may beat 3 or 4!
    # 1: 3->1, 4->1 (already set!). 9: non-edge to 3,4! 16: set 3->16, 4->16!
    # And {1, 9, 16} MUST beat {5,6,7,8} and Y\{9} and {15,17}!
    # For B(1)={5,6}: N^+(1) = {2, 12, 17}. None may beat 5 or 6!
    # 2: 5->2, 6->2. 12: non-edge to 6, set 5->12! 17: set 5->17, 6->17!
    # For B(2)={7,8}: N^+(2) = {0, 13, 15}. None may beat 7 or 8!
    # 0: 7->0, 8->0. 13: non-edge to 7,8! 15: set 7->15, 8->15!
    for y in Y:
        for t in T:
            set_arc(y, t)
    set_arc(0, 9); set_arc(1, 12); set_arc(2, 13)
    set_arc(0, 16); set_arc(17, 0)
    set_arc(1, 17); set_arc(15, 1)
    set_arc(2, 15); set_arc(16, 2)
    # X <-> Y (for adjacent pairs: X1 x Y2 and X2 x Y1):
    # Default Y -> X, then set 5->12 so 12 doesn't beat 5
    for x in X1:
        for y in Y2:
            set_arc(y, x)
    for x in X2:
        for y in Y1:
            set_arc(y, x)
    set_arc(5, 12)
    # X <-> Z:
    # 16: 3,4 -> 16; 16 -> 5,6,7,8
    # 17: 5,6 -> 17; 17 -> 3,4,7,8
    # 15: 7,8 -> 15; 15 -> 3,4,5,6
    for x in X:
        set_arc(16, x); set_arc(17, x); set_arc(15, x)
    set_arc(3, 16); set_arc(4, 16)
    set_arc(5, 17); set_arc(6, 17)
    set_arc(7, 15); set_arc(8, 15)
    # Y <-> Z: Z -> Y
    for z in Z:
        for y in Y:
            set_arc(z, y)
    return n, adj

n, adj = build_k2_gadget()
analyze_digraph(n, adj, "W18_k2")
