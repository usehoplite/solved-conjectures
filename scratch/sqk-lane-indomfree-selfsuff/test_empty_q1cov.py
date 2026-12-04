from analyze_ce import analyze
from check_fh_and_1cov import solve_fh_exact

# G10_4col_strong: weak-indom-free, outdom-free, 4-colorable, oriented, sf, Q_1cov(0) = empty!
arcs_g10_strong = [
    (0,1), (0,2), (0,3),
    (1,2), (2,3), (3,1),
    (4,0), (5,0), (6,0),
    (4,5), (5,6), (6,4),
    (7,8), (8,9), (9,7),
    (7,4), (8,5), (9,6),
    (1,7), (2,8), (3,9),
]
analyze("G10_4col_strong", 10, arcs_g10_strong)
print("  EXACT val_FH(Q_1) =", solve_fh_exact(10, arcs_g10_strong, restrict_1cov=False))

# Now check co-bipartite with S1={0,1,2,3} (0->{1,2,3}, 1->2->3->1) and S2 = B U M
# where B = {4..4+k-1}, M = {4+k..4+2k-1}, both regular tournaments of odd size k=5,7,
# and M -> B has circulant offsets S_MB (so B -> M has complement offsets).
def test_cobip_circ(k, S_B, S_M, S_MB, add_Nplus_to_M=True):
    n = 4 + 2 * k
    arcs = [(0,1), (0,2), (0,3), (1,2), (2,3), (3,1)]
    for i in range(k):
        arcs.append((4 + i, 0))  # B -> 0
    for i in range(k):
        for d in S_B:
            arcs.append((4 + i, 4 + (i + d) % k))
        for d in S_M:
            arcs.append((4 + k + i, 4 + k + (i + d) % k))
        for j in range(k):
            if ((j - i) % k) in S_MB:
                arcs.append((4 + k + i, 4 + j))
            else:
                arcs.append((4 + j, 4 + k + i))
    if add_Nplus_to_M:
        for i in range(k):
            arcs.append((1 + (i % 3), 4 + k + i))
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v)
        inn[v].add(u)
    indom = [(u, v) for u in range(n) for v in out[u] if inn[u].issubset(inn[v])]
    if indom:
        return None
    # Check if ANY m in M 2-dominates all of B inside D[S2] (since 0 can't reach B in 2 steps)
    for i in range(k):
        m = 4 + k + i
        p1 = {m} | out[m]
        p2 = set(p1)
        for u in p1:
            p2 |= out[u]
        B = set(range(4, 4 + k))
        if B.issubset(p2):
            return None
    # Success! Since B has no arcs to {1,2,3} and M has no arcs to {1,2,3},
    # and {1,2,3} is a 3-cycle, NO QK without 0 can 1-dominate {1,2,3},
    # and NO {0, m} 2-dominates B!
    return n, arcs

found = False
for k in [5, 7]:
    # For k=5: regular tournament offsets {1,2}; for k=7: QR {1,2,4} or {1,2,3}
    t_sets = [[1, 2]] if k == 5 else [[1, 2, 4], [1, 2, 3]]
    for S_B in t_sets:
        for S_M in t_sets:
            for mask in range(1, 1 << k):
                S_MB = [d for d in range(k) if (mask >> d) & 1]
                if len(S_MB) > 3:
                    continue
                res = test_cobip_circ(k, S_B, S_M, S_MB, add_Nplus_to_M=True)
                if res is not None:
                    n, arcs = res
                    print(f"\nFOUND CO-BIPARTITE INDOM-FREE EMPTY Q_1cov(0) at k={k} (n={n}), S_B={S_B}, S_M={S_M}, S_MB={S_MB}!")
                    if n <= 14:
                        analyze(f"G{n}_cobip_empty_1cov", n, arcs)
                    else:
                        out = [set() for _ in range(n)]
                        inn = [set() for _ in range(n)]
                        for u, v in arcs: out[u].add(v); inn[v].add(u)
                        weak = [(u,v) for u in range(n) for v in range(n) if u!=v and inn[u].issubset(inn[v])]
                        outd = [(u,v) for u in range(n) for v in range(n) if u!=v and (out[v]|{v}).issubset(out[u]|{u})]
                        print(f"  n={n}, |A|={len(arcs)}, indom=[], weak_indom={weak}, outdom={outd}")
                    found = True
                    break
            if found: break
        if found: break
    if found: break
if not found:
    print("No circulant k=5,7 co-bipartite hit found.")
