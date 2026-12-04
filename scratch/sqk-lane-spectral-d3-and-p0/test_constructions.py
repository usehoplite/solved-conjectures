#!/usr/bin/env python3
"""
Test two constructive designs in B-covered-irreducible Delta(D_bar)<=3, alpha(D)<=2 digraphs:
1. Can B(u) cap S_ok = empty (or size <= 1)?
2. Can lambda_max(N) > 1 via shared blocker b with i in M(b) and d copies of u_j in T?
"""
from fractions import Fraction
import math

def analyze_graph(name, n, out):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            assert u != v
            inn[v].add(u)
    M = [set(range(n)) - out[u] - inn[u] - {u} for u in range(n)]
    n2 = []
    B = []
    for u in range(n):
        r = {u} | out[u]
        for y in out[u]:
            r |= out[y]
        n2.append(r)
        B.append(set(range(n)) - r - M[u])

    max_M = max(len(M[u]) for u in range(n))
    alpha_ok = all(len(M[u] & M[x]) == 0 for u in range(n) for x in M[u])
    bcov_viol = [(u, b) for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0]

    S_ok, T = [], []
    mqk = {}
    for u in range(n):
        if not M[u]:
            ok = (len(B[u]) == 0)
            mqk[u] = set()
        else:
            mq = {m for m in M[u] if len(n2[u] | n2[m]) == n}
            mqk[u] = mq
            ok = any(M[u].issubset({m} | out[m]) for m in mq) or \
                 any(M[u].issubset({m1, m2} | out[m1] | out[m2]) for m1 in mq for m2 in mq if m1 < m2)
        if ok: S_ok.append(u)
        else: T.append(u)

    Sset, Tset = set(S_ok), set(T)
    print(f"=== {name} (n={n}) ===")
    print(f"  max|M|={max_M}, alpha<=2: {alpha_ok}, bcov_viol={len(bcov_viol)} {bcov_viol[:5]}")
    print(f"  |T|={len(T)} (T={T[:12]}), |S_ok|={len(S_ok)}")
    for u in T[:5]:
        bsok = sorted(B[u] & Sset)
        bt = sorted(B[u] & Tset)
        print(f"    u={u}: M={sorted(M[u])}, mqk={sorted(mqk[u])}, B cap S_ok={bsok}, B cap T={bt}")
    return max_M <= 3 and alpha_ok and len(bcov_viol) == 0, S_ok, T, M, B, inn

# Construction 2: Shared blocker b with i in M(b) and d copies of u_j in T!
# Wait: for each j in 0..d-1:
#   u_j has M(u_j) = {a_j, c_j, e_j} with a_j -> c_j -> e_j -> a_j (C_3).
#   b is a blocker of u_j with M(u_j) cap N^-(b) = {a_j}, and b -> c_j, b -> e_j.
#   We also need a second (and third) blocker of u_j! Say b2_j (or shared b2, b3!).
#   WAIT: We can share ALL THREE blockers b0, b1, b2 across ALL u_0, ..., u_{d-1},
#   AND have a vertex i in M(b0) cap M(b1) cap M(b2) (so |M(i)| = 3, |M(b_r)| = 1)!!
#   HOLD ON! If i in M(b0) cap M(b1) cap M(b2) AND u_j -> i for ALL j=0..d-1:
#   Then for EVERY j: H_{i, u_j} = Q_{i, u_j} + Q_{u_j, i} = 0 + (-1/2) = -1/2!!
#   SO N_{i, u_j} = 1/2 FOR EVERY j = 0..d-1!!
#   Then with just d = 5, row_sum(N)[i] = 5/2 = 2.5 and lambda_max(N) >= sqrt(5)/2 = 1.118 > 1!!
#   WAIT A SECOND! Let's check if that graph satisfies ALL constraints:
#   - Delta(D_bar) <= 3:
#       M(i) = {b0, b1, b2} (deg 3)
#       M(b_r) = {i} (deg 1)
#       M(u_j) = {a_j, c_j, e_j} (deg 3)
#       M(a_j) = {u_j}, M(c_j) = {u_j}, M(e_j) = {u_j} (deg 1)
#     Triangle-free? YES! It's a disjoint union of stars K_{1,3}! So alpha(D) <= 2 ALWAYS!
#   - What arcs do we orient between everything else?
#     Vertices:
#       i = 0
#       b0 = 1, b1 = 2, b2 = 3  (make {b0,b1,b2} a digon clique or C_3 so they are kings!)
#       For each j in 0..d-1: u_j, a_j, c_j, e_j (4 vertices per copy)
#     Arcs needed for b0, b1, b2 in B(u_j):
#       - b0, b1, b2 -> u_j (strictly)
#       - u_j -> i (strictly); and i is non-adjacent to b0, b1, b2, so u_j -> i does NOT reach b_r!
#       - Make u_j have NO OTHER out-neighbors! Wait: if N^+(u_j) = {i}, then every other vertex v -> u_j!
#       - Then N^{++}[u_j] = {u_j, i} U N^+(i).
#       - Just make N^+(i) NOT contain b0, b1, b2 (already non-adjacent to i!), and wait:
#         if i -> a_j, c_j, e_j? Wait: a_j -> b0! So if i -> a_j then u_j -> i -> a_j (dist 2, NOT dist 2 to b0! Dist to b0 is 3!).
#         YES!! u_j -> i -> a_j -> b0 is distance 3, NOT 2!!
#       - For b0, b1, b2 to be representative blockers of u_j:
#         a_j -> b0 (and b0 -> c_j, b0 -> e_j)
#         c_j -> b1 (and b1 -> e_j, b1 -> a_j)
#         e_j -> b2 (and b2 -> a_j, b2 -> c_j)
#       - To prevent a_j from reaching b1 in 2 steps (wait: a_j -> c_j -> b1 IS distance 2! So a_j reaches b1 in 2 steps,
#         and a_j MUST NOT reach b2 in 2 steps! Let's check: a_j's out-neighbors are c_j and b0.
#         Make b0 -> b1 -> b2? No, if b0 -> b2 then a_j -> b0 -> b2!
#         So make b2 -> b0, b0 -> b1? Wait: if b0 -> b1, a_j -> b0 -> b1 (still doesn't reach b2).
#         In fact, orient b0 <- b1 <- b2 <- b0? Wait:
#         a_j -> b0 -> b2? NO! Make b0 -> b1, b1 -> b2, b2 -> b0!
#         Check:
#           a_j -> b0 (b0 -> b1, NOT b2), a_j -> c_j (c_j -> b1, NOT b2). Does a_j reach b2 in 2 steps?
#           Only if a_j has some other out-neighbor y with y -> b2!
#           Make all other vertices v -> a_j (except a_j -> {c_j, b0, u_j? no u_j in M(a_j)})!
#           Wait: we want b0, b1, b2 in S_ok AND a_j, c_j, e_j in S_ok AND i in S_ok!
#           Wait: if ALL other vertices point to u_j, then u_j is only in N^+(v), so N^+(u_j) = {i}.
#           What about between copies j != k? Make copy j and copy k have digons or any orientation that doesn't let a_j reach b2!
#           Even simpler: make a_j -> {c_j, b0} ONLY? Then every other vertex points to a_j!
#           Wait: if every other vertex points to a_j, is a_j a king? No, a_j has M(a_j) = {u_j}, so a_j in S_ok iff u_j -> B(a_j),
#           Wait: B-covered-irreducible for a_j requires that for every b in B(a_j), u_j -> b!
#           Since N^+(u_j) = {i}, u_j ONLY points to i! So B(a_j) MUST be empty or {i}!
#           Make a_j -> i! Wait: if a_j -> i, does a_j reach b2? i is non-adjacent to b2, so NO!
#           And to make B(a_j) = empty (so a_j is a king!), a_j just needs to reach everything in <=2 steps EXCEPT maybe u_j (which is in M(a_j))!
#           Wait: a_j -> b0, and b0 -> {u_k, c_k, e_k, b1} for ALL k!
#           And a_j -> c_j -> b1 -> {u_k, e_k, a_k, b2}! Wait: if c_j -> b1 -> b2, that's dist 3 from a_j!
#           And a_j -> b0 -> c_k -> ... dist 3!
#           So a_j reaches: {a_j, c_j, b0, i} in 1 step, and {e_j, b1, all u_k, all c_k, all e_k} in 2 steps!
#           What doesn't a_j reach in 2 steps? b2 and a_k (k != j)!
#           Can a_j -> a_k? If a_j -> a_k, a_k -> b0, c_k, still doesn't reach b2! So make all a_k a digon clique (a_j <-> a_k)!
#           Then the ONLY vertex a_j doesn't reach in 2 steps is b2!
#           Wait: if b2 in B(a_j), then B-covered-irreducible requires M(a_j) cap N^-(b2) != empty, i.e., u_j -> b2 — FALSE!
#           WHOA!! HOLD ON!!
#           READ THAT AGAIN!!
#           If a_j does NOT reach b2 in <= 2 steps, then b2 in B(a_j) (since b2 -> a_j)!
#           AND B-covered-irreducibility AT a_j requires SOME m in M(a_j) with m -> b2!!
#           Since u_j in M(a_j) and u_j NOT-> b2 (because b2 in B(u_j)!),
#           a_j MUST have ANOTHER non-neighbor m' in M(a_j) with m' -> b2!!
#           (Which is allowed since |M(a_j)| <= 3!)

def build_shared_blocker_star(d):
    # Vertices:
    # 0 = i
    # 1, 2, 3 = b0, b1, b2
    # 4, 5, 6 = helper vertices h0, h1, h2? Wait: if h2 -> b2 and h2 in M(a_j), then |M(h2)| = d > 3!
    # So each copy j gets its OWN helper or we just give each a_j, c_j, e_j a vertex in M(a_j) that points to b2!
    # Wait: even simpler! Give each copy j THREE extra vertices x_j, y_j, z_j?
    # Or pair them up: in copy j, let x_j in M(a_j) with x_j -> b2 (and x_j -> everything else so x_j is a king!).
    # Wait: x_j can ALSO be in M(c_j) and M(e_j)? No, a_j -> c_j is an edge, so M(x_j) = {a_j, c_j, e_j} IS triangle-free in D_bar!
    # Wait: M(x_j) = {a_j, c_j, e_j} has size 3, and {a_j, c_j, e_j} is a C_3 in D (independent set in D_bar), so NO triangles in D_bar!
    # AND x_j -> b0, b1, b2, i, u_k, and everything else!
    # Then x_j is a KING (only M(x_j) = {a_j,c_j,e_j}, wait: x_j -> u_j -> i? No, x_j -> b0 -> c_j, e_j, and x_j -> b1 -> a_j! So B(x_j) = empty, and x_j -> everything outside M(x_j), Wait: is x_j in S_ok?
    # Check x_j: M(x_j) = {a_j, c_j, e_j}, N^{++}[x_j] ALREADY contains ALL vertices EXCEPT maybe a_j, c_j, e_j? No, x_j -> b0 -> c_j, e_j and x_j -> b1 -> a_j, so N^{++}[x_j] = V!!
    # So EVERY m in M(x_j) is in M_QK(x_j)! Hence x_j in S_ok!!
    # AND for a_j: M(a_j) = {u_j, x_j}, and x_j -> b2! So B(a_j) = {b2} IS covered by x_j in M(a_j)!
    # Check alpha(D) <= 2:
    #   Edges in D_bar:
    #     0 -- 1, 0 -- 2, 0 -- 3
    #     For each j:
    #       u_j -- a_j, u_j -- c_j, u_j -- e_j
    #       x_j -- a_j, x_j -- c_j, x_j -- e_j
    #   This is a bipartite graph (K_{1,3} union d copies of K_{2,3})!
    #   Max degree in D_bar is 3! And bipartite => triangle-free => alpha(D) <= 2!!
    n = 4 + 5 * d
    out = [set() for _ in range(n)]
    i = 0
    b = [1, 2, 3]
    # b0 -> b1 -> b2 -> b0
    out[1].add(2); out[2].add(3); out[3].add(1)

    def idx(j, offset):
        # offset: 0=u, 1=a, 2=c, 3=e, 4=x
        return 4 + 5 * j + offset

    # Helper to add arc if not already opposite, or explicit
    for j in range(d):
        u, a, c, e, x = idx(j,0), idx(j,1), idx(j,2), idx(j,3), idx(j,4)
        # C_3 on a, c, e
        out[a].add(c); out[c].add(e); out[e].add(a)
        # u -> i
        out[u].add(i)
        # b0, b1, b2 -> u
        for r in range(3): out[b[r]].add(u)
        # a -> b0, b0 -> c, e; c -> b1, b1 -> e, a; e -> b2, b2 -> a, c
        out[a].add(b[0]); out[b[0]].add(c); out[b[0]].add(e)
        out[c].add(b[1]); out[b[1]].add(e); out[b[1]].add(a)
        out[e].add(b[2]); out[b[2]].add(a); out[b[2]].add(c)
        # i <-> a, c, e? Wait: if a -> i, does a reach b2 in 2 steps? i has no arc to b2.
        # Make a, c, e -> i and i -> x; and x -> u, i, b0, b1, b2
        out[a].add(i); out[c].add(i); out[e].add(i)
        out[x].add(i); out[x].add(u)
        for r in range(3): out[x].add(b[r])
        # Wait: make i -> x? If a -> i -> x -> b2, that's dist 3, safe!
        # Wait: if i -> x, then u -> i -> x, still dist 2 to x, dist 3 to b_r, SAFE!
        out[i].add(x)

    # Between different copies j != k:
    # Make everything safe so a_j never reaches b2 in 2 steps!
    # Specifically, if v in {a_j, c_j, e_j}, v should ONLY point to vertices that do NOT point to b2 (for a_j), b0 (for c_j), b1 (for e_j):
    # - u_k only points to i (safe!)
    # - a_k only points to c_k, b0, i, u_*, a_* (never b2!)
    # - c_k only points to e_k, b1, i, u_*, c_* (never b0!)
    # - e_k only points to a_k, b2, i, u_*, e_* (never b1!)
    # - x_k points to b0, b1, b2! So a_j, c_j, e_j must NOT point to x_k! Instead x_k -> {a_j, c_j, e_j, u_j, x_j}!
    for j in range(d):
        uj, aj, cj, ej, xj = [idx(j, t) for t in range(5)]
        for k in range(d):
            if j == k: continue
            uk, ak, ck, ek, xk = [idx(k, t) for t in range(5)]
            # xj -> everything in copy k
            out[xj].update([uk, ak, ck, ek, xk])
            # aj -> uk, ak (digon with ak); ck -> aj? Wait: between aj and ck, need an arc:
            # If ck -> aj, does ck reach b0 in 2 steps? ck -> aj -> b0! YES, BAD!
            # So aj -> ck! Does aj -> ck reach b2 in 2 steps? ck -> {ek, b1, i, ...}, NO b2! SAFE!
            # Symmetrically: cj -> ek, ej -> ak!
            out[aj].update([uk, ak, ck])
            out[cj].update([uk, ck, ek])
            out[ej].update([uk, ek, ak])
            # uj <-> uk (digon between u_j and u_k? Wait: u_j -> u_k -> i, still doesn't reach b_r!)
            out[uj].add(uk)
    return n, out

for d in [3, 5, 6]:
    n, out = build_shared_blocker_star(d)
    ok, S_ok, T, M, B, inn = analyze_graph(f"SharedBlockerStar(d={d})", n, out)
    if ok:
        # Compute exact H, N, row_sum, lambda_max(N)
        Sset = set(S_ok)
        def Fh(v, x):
            if v == x or v in out[x]: return Fraction(1, 2)
            if v in M[x]: return Fraction(0)
            return Fraction(-1, 2)
        beta = {}
        for u in T:
            bs = sorted(B[u] & Sset)
            chosen, seen = [], set()
            for b in bs:
                inm = M[u] & inn[b]
                if len(inm) == 1 and not (inm & seen):
                    chosen.append(b); seen |= inm
            beta[u] = {b: Fraction(1, len(chosen)) for b in chosen}
        Q = [[Fraction(0)] * n for _ in range(n)]
        for v in range(n):
            for u in range(n):
                if u in Sset: Q[v][u] = Fh(v, u)
                else: Q[v][u] = sum(beta[u][b] * Fh(v, b) for b in beta[u])
        Nmat = [[0.0]*n for _ in range(n)]
        for v in range(n):
            for u in range(n):
                if v != u:
                    h = Q[v][u] + Q[u][v]
                    if h < 0: Nmat[v][u] = float(-h)
        max_row = max(sum(row) for row in Nmat)
        # Power iteration
        vec = [1.0 / math.sqrt(n)] * n
        for _ in range(60):
            nxt = [sum(Nmat[r][c] * vec[c] for c in range(n)) for r in range(n)]
            nm = math.sqrt(sum(x*x for x in nxt))
            if nm < 1e-15: break
            vec = [x / nm for x in nxt]
        lmax = nm
        print(f"  >>> max_row(N) = {max_row:.6f}, lambda_max(N) = {lmax:.6f} <<<")
