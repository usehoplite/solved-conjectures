import random
from fractions import Fraction
from analyze_ce import analyze
from check_fh_and_1cov import solve_fh_exact

# G11_cobip: S1 = {0, 1, 2, 3, 10}, S2 = {4, 5, 6, 7, 8, 9}
arcs_g11_cobip = [
    (0,1), (0,2), (0,3),
    (1,2), (2,3), (3,1),
    (1,10), (2,10), (3,10), (10,0),
    (4,0), (5,0), (6,0),
    (4,5), (5,6), (6,4),
    (7,8), (8,9), (9,7),
    (7,4), (8,5), (9,6),
    (4,8), (4,9), (5,9), (5,7), (6,7), (6,8),
    (10,4), (10,5), (10,6),
]

# Add N+(0) -> M(0) to see if we can also kill weak_indom and outdom!
arcs_g11_cobip_strong = arcs_g11_cobip + [(1,7), (2,8), (3,9)]

for name, arcs in [("G11_cobip", arcs_g11_cobip), ("G11_cobip_strong", arcs_g11_cobip_strong)]:
    # Verify co-bipartite: S1={0,1,2,3,10}, S2={4,5,6,7,8,9}
    S1, S2 = {0,1,2,3,10}, {4,5,6,7,8,9}
    adj = set((min(u,v), max(u,v)) for u,v in arcs)
    assert all((min(u,v), max(u,v)) in adj for u in S1 for v in S1 if u < v), "S1 not clique"
    assert all((min(u,v), max(u,v)) in adj for u in S2 for v in S2 if u < v), "S2 not clique"
    analyze(name, 11, arcs)
    vf = solve_fh_exact(11, arcs, restrict_1cov=False)
    print(f"  EXACT val_FH(Q_1) = {vf} ({float(vf):.4f})")

# Test |B(0)| = 1 with t(0) < 1 in co-bipartite indom-free!
# Use S1 = {0, 1, 2, 3, 10} (0->{1,2,3}, 1->2->3->1, {1,2,3}->10, 10->0),
# S2 = {4} (single blocker 4->0, 10->4) U M = {5, 6, 7, 8, 9} (5-vertex tournament).
# Pick M so that the unique in-neighbor of 4 in M is 5 (so 5->4, and 4->{6,7,8,9}),
# and in M, 5 is beaten by 6,7? Wait: we want K_4 = {m in M : m 2-dominates 4 AND m is king of M}
# to fail to 1-dominate some z in M (or fail 1/2)!
# Wait: if 5 is the ONLY vertex in M with 5->4, then m in M 2-dominates 4 iff m in N^-_M[5]!
# Take M = {5, 6, 7, 8, 9} where N^-_M[5] = {5, 6}, and {5, 6} does NOT 1-dominate 9!
# E.g. 5 -> {7, 8}, 6 -> {5, 7}, 9 -> {5, 6}? Wait: if 9->5 then 9 in N^-_M[5]!
# So 5 -> 9 (then 5 1-dominates 9!). Wait: if 5 -> 9, then 5 covers 9!
# To leave 9 uncovered by N^-_M[5]: 9 must beat EVERY vertex in N^-_M[5], which implies 9 -> 5,
# contradiction (then 9 IS in N^-_M[5])!!
# WAIT A SECOND! STOP AND READ THAT!
# In a tournament M, for ANY vertex p in M, N^-_M[p] 1-DOMINATES ALL OF M (except wait: if z in M is not in N^+[N^-_M[p]], then z -> p, so z IS in N^-_M[p]!!).
# What about 1/2-covering M by K_w = {k in K(M) : k in N^-_M[p]}?
# Let's test if a 5- or 6-vertex tournament M has K_w failing 1/2-coverage (like Lane 37's 2/5 < 1/2)!
print("\n=== Test |B(0)|=1 Co-bipartite with u=10 -> w=4 ===")
rng = random.Random(123)
found_b1 = None
for kM in [5, 6, 7]:
    for trial in range(10000):
        # Random tournament on M = {0..kM-1}, where 0 is the unique in-neighbor of w in M
        m_out = [0] * kM
        m_arcs = []
        for i in range(kM):
            for j in range(i + 1, kM):
                if rng.random() < 0.5:
                    m_out[i] |= 1 << j; m_arcs.append((i, j))
                else:
                    m_out[j] |= 1 << i; m_arcs.append((j, i))
        # good_m = kings of M that are in N^-_M[0]
        nminus0 = [0] + [i for i in range(1, kM) if (m_out[i] >> 0) & 1]
        good_m = []
        for m in nminus0:
            p1 = (1 << m) | m_out[m]
            p2 = p1
            tmp = p1
            while tmp:
                u = (tmp & -tmp).bit_length() - 1
                tmp &= tmp - 1
                p2 |= m_out[u]
            if p2 == (1 << kM) - 1:
                good_m.append(m)
        if not good_m:
            continue
        # Check maximin of N^+_M[good_m] on M
        from analyze_ce import exact_maximin
        rows = [[Fraction(1) if ((m_out[m] | (1 << m)) >> z) & 1 else Fraction(0) for m in good_m]
                for z in range(kM)]
        val = exact_maximin(rows)
        if val < Fraction(1, 2):
            # Build full co-bipartite digraph with S1={0,1,2,3,4+1+kM}, B={4}, M={5..4+kM}
            u_extra = 5 + kM
            n = 6 + kM
            arcs = [(0,1),(0,2),(0,3),(1,2),(2,3),(3,1),
                    (1,u_extra),(2,u_extra),(3,u_extra),(u_extra,0),
                    (4,0),(u_extra,4),(5,4)]
            for j in range(1, kM):
                arcs.append((4, 5 + j))
            for a, b in m_arcs:
                arcs.append((5 + a, 5 + b))
            for j in range(kM):
                arcs.append((1 + (j % 3), 5 + j))
            # Check indom-free
            out = [set() for _ in range(n)]
            inn = [set() for _ in range(n)]
            for a, b in arcs: out[a].add(b); inn[b].add(a)
            indom = [(a,b) for a in range(n) for b in out[a] if inn[a].issubset(inn[b])]
            if not indom:
                found_b1 = (n, arcs, val)
                print(f"FOUND |B(0)|=1 CO-BIPARTITE INDOM-FREE t(0) < 1! n={n}, K_w val={val}")
                break
    if found_b1:
        break

if found_b1:
    n, arcs, val = found_b1
    analyze(f"G{n}_cobip_B1_indomfree", n, arcs)
    vf = solve_fh_exact(n, arcs, restrict_1cov=False)
    print(f"  EXACT val_FH(Q_1) = {vf} ({float(vf):.4f})")
else:
    print("No |B(0)|=1 co-bipartite indom-free failure found.")
