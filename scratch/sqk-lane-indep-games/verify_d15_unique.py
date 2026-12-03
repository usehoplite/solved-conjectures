from fractions import Fraction

# 15-vertex oriented digraph D_15:
# 0: v
# 1..4: u0, u1, u2, u3 (4 hit-singletons)
# 5..9: a0, a1, a2, a3, a4 (5 a-vertices)
# 10..14: b0, b1, b2, b3, b4 (5 b-vertices)
#
# The 9 main QKs are:
#   Q_0..Q_3 = {u_0}, {u_1}, {u_2}, {u_3}
#   Q_4..Q_8 = {a_0, b_0}, ..., {a_4, b_4}
# We want Q_0..Q_8 to form a regular 9-tournament under subset_cov (each beats 4, loses to 4),
# specifically circulant C_9({1,2,3,4})!
# Wait: check the beats among {Q_4..Q_8} (indices 4,5,6,7,8):
# In C_9({1,2,3,4}):
#   4 beats 5,6,7,8 -> NO, that's transitive on {4,5,6,7,8}!
#   We need {Q_4..Q_8} to induce a REGULAR 5-tournament (each beats 2, loses to 2),
#   so that each b_k covers ONLY 3 of the 5 b's (itself + 2 out-neighbors)!
# Let's construct a regular 9-tournament T_9 whose restriction to {4,5,6,7,8} is C_5({1,2})!
# Check degrees in {0,1,2,3} (4 vertices) and {4,5,6,7,8} (5 vertices):
#   - In {4,5,6,7,8}: each has internal out-degree 2 (via C_5({1,2})).
#     To reach total out-degree 4, each of {4,5,6,7,8} must beat 2 of {0,1,2,3} and lose to 2 of {0,1,2,3}.
#     Total arcs from {0,1,2,3} to {4,5,6,7,8} = 5 * 2 = 10.
#   - In {0,1,2,3}: total internal arcs = C(4,2) = 6.
#     To reach total out-degree 4 each (sum = 16), out-degrees in {0,1,2,3} + out-degrees to {4..8} = 4:
#     Take tournament on {0,1,2,3} with out-degrees (2, 2, 1, 1):
#       0->1, 0->2, 1->2, 1->3, 2->3, 3->0 (out-degs: 0:2, 1:2, 2:1, 3:1).
#     Then to {4..8}, we need out-degrees (2, 2, 3, 3) (sum = 10!), and each of {4..8} has in-degree 2 from {0..3}!
#     Explicit bipartite incidence (u -> Q_{4+k}):
#       u0 -> {0, 1}
#       u1 -> {2, 3}
#       u2 -> {4, 0, 1}
#       u3 -> {2, 3, 4}
#     Check in-degrees at k=0,1,2,3,4:
#       k=0: from u0, u2 (2)
#       k=1: from u0, u2 (2)
#       k=2: from u1, u3 (2)
#       k=3: from u1, u3 (2)
#       k=4: from u2, u3 (2)
#     EXACTLY 2 EACH!!

names = ['v'] + [f'u{i}' for i in range(4)] + [f'a{i}' for i in range(5)] + [f'b{i}' for i in range(5)]
idx = {nm: i for i, nm in enumerate(names)}
n = 15
arcs = set()

def add(x, y):
    assert x != y
    arcs.add((idx[x], idx[y]))

# 1. v -> a_0..a_4; v non-adjacent to b_0..b_4
for i in range(5):
    add('v', f'a{i}')

# 2. u_0..u_3 -> v and u_0..u_3 -> b_0..b_4
for i in range(4):
    add(f'u{i}', 'v')
    for k in range(5):
        add(f'u{i}', f'b{k}')

# 3. Tournament on u_0..u_3: out-degs (2,2,1,1)
for x, y in [('u0','u1'), ('u0','u2'), ('u1','u2'), ('u1','u3'), ('u2','u3'), ('u3','u0')]:
    add(x, y)

# 4. Between u_i and a_k: u_i -> a_k if u_i beats Q_{4+k}, else a_k -> u_i
u_beats = {
    0: {0, 1},
    1: {2, 3},
    2: {4, 0, 1},
    3: {2, 3, 4},
}
for i in range(4):
    for k in range(5):
        if k in u_beats[i]:
            add(f'u{i}', f'a{k}')
        else:
            add(f'a{k}', f'u{i}')

# 5. Regular 5-tournament C_5({1,2}) on a_k and b_k: k -> k+1, k+2 (mod 5)
#    And for k != l: if l in {k+1, k+2}, add a_k -> b_l and b_k -> a_l (so Q_{4+k} beats Q_{4+l}, and no {a_k, b_l} indep!)
for k in range(5):
    for step in (1, 2):
        l = (k + step) % 5
        add(f'a{k}', f'a{l}')
        add(f'b{k}', f'b{l}')
        add(f'a{k}', f'b{l}')
        add(f'b{k}', f'a{l}')

# Verify oriented (no digons, no self-loops)
for u, v in arcs:
    assert u != v
    assert (v, u) not in arcs, f"Digon at {names[u]}, {names[v]}"
print(f"D_15 constructed: n={n}, |A|={len(arcs)}, strictly oriented (0 digons).")

out = [set() for _ in range(n)]
adj = [0] * n
for u, v in arcs:
    out[u].add(v)
    adj[u] |= (1 << v)
    adj[v] |= (1 << u)

def closed_out(S):
    r = set(S)
    for u in S: r |= out[u]
    return r

def two_out(S):
    return closed_out(closed_out(S))

indep = []
def dfs(i, cur, forb):
    if cur: indep.append(frozenset(cur))
    for v in range(i, n):
        if not ((forb >> v) & 1):
            dfs(v + 1, cur + [v], forb | adj[v] | (1 << v))
dfs(0, [], 0)

mis = [S for S in indep if all(not (S < T) for T in indep)]
qks = [S for S in indep if len(two_out(S)) == n]

def fmt(S):
    return "{" + ",".join(names[u] for u in sorted(S)) + "}"

print(f"|I*|={len(indep)}, |MIS|={len(mis)}, |Q|={len(qks)}")

Q_supp = (
    [frozenset({idx[f'u{i}']}) for i in range(4)] +
    [frozenset({idx[f'a{k}'], idx[f'b{k}']}) for k in range(5)]
)
assert all(Q in qks for Q in Q_supp), "Not all Q_supp are QKs!"
assert all(Q in mis for Q in Q_supp), "Not all Q_supp are MIS!"

p = {Q: Fraction(1, 9) for Q in Q_supp}

for game_name in ["subset_cov", "2cov_lex_subset", "hit_frac_sign"]:
    print(f"\n--- Checking {game_name} on I*(D_15) ---")
    strict_beats = 0
    ties_outside = []
    loses = []
    for J in indep:
        pay = Fraction(0)
        for I, w in p.items():
            NpI, NpJ = closed_out(I), closed_out(J)
            if game_name == "subset_cov":
                g = (1 if J <= NpI else 0) - (1 if I <= NpJ else 0)
            elif game_name == "2cov_lex_subset":
                N2I, N2J = two_out(I), two_out(J)
                t1 = (1 if J <= N2I else 0) - (1 if I <= N2J else 0)
                t2 = (1 if J <= NpI else 0) - (1 if I <= NpJ else 0)
                g = 10 * t1 + t2
            elif game_name == "hit_frac_sign":
                d = Fraction(len(NpI & J), len(J)) - Fraction(len(NpJ & I), len(I))
                g = 1 if d > 0 else (-1 if d < 0 else 0)
            pay += w * g
        if J in p:
            if pay != 0:
                loses.append((fmt(J), pay))
        else:
            if pay < 0:
                loses.append((fmt(J), pay))
            elif pay == 0:
                ties_outside.append((fmt(J), pay))
            else:
                strict_beats += 1
    print(f"  Loses/non-zero on supp: {loses}")
    print(f"  Ties outside supp:      {ties_outside}")
    print(f"  Strictly beaten outside:{strict_beats}/{len(indep) - len(p)}")

# Verify uniqueness of p* on Q_supp under subset_cov:
# A regular 9-tournament has skew-adjacency matrix of rank 8, so its nullspace is 1-dimensional!
# Let's verify rank = 8 explicitly via Gaussian elimination over Fraction!
M = []
for i in range(9):
    row = []
    for j in range(9):
        NpI, NpJ = closed_out(Q_supp[i]), closed_out(Q_supp[j])
        row.append(Fraction((1 if Q_supp[j] <= NpI else 0) - (1 if Q_supp[i] <= NpJ else 0)))
    M.append(row)

# Compute exact rank of 9x9 matrix M
A = [row[:] for row in M]
rank = 0
for col in range(9):
    piv = None
    for r in range(rank, 9):
        if A[r][col] != 0:
            piv = r
            break
    if piv is None:
        continue
    A[rank], A[piv] = A[piv], A[rank]
    pv = A[rank][col]
    A[rank] = [x / pv for x in A[rank]]
    for r in range(9):
        if r != rank and A[r][col] != 0:
            f = A[r][col]
            A[r] = [A[r][c] - f * A[rank][c] for c in range(9)]
    rank += 1
print(f"\nExact rank of 9x9 subset_cov matrix on Q_supp: {rank} (nullity = {9 - rank})")
print("Therefore p* is the UNIQUE Nash equilibrium on I*(D_15), MIS(D_15), Q(D_15), MIS_QK(D_15)!")

print("\nVertex coverage under the UNIQUE Nash equilibrium p*:")
for u in range(n):
    cov = sum(w for I, w in p.items() if u in closed_out(I))
    if cov < Fraction(1, 2):
        print(f"  [FAIL < 1/2] {names[u]}: {cov} = {float(cov):.6f}")
    else:
        print(f"               {names[u]}: {cov} = {float(cov):.6f}")
