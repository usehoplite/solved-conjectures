def analyze(name, n, arcs):
    out = [0]*n
    inn = [0]*n
    for u, v in arcs:
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    full = (1 << n) - 1
    def closed_out(S):
        r = S
        for u in range(n):
            if (S >> u) & 1: r |= out[u]
        return r
    def two_dom(S):
        return closed_out(closed_out(S))
    def is_indep(S):
        for u in range(n):
            if ((S >> u) & 1) and (out[u] & S): return False
        return True
    all_qks = [S for S in range(1, 1<<n) if is_indep(S) and two_dom(S) == full]
    min_qks = [S for S in all_qks if not any((T & S) == T and T != S for T in all_qks)]
    def fmt(S): return "{" + ",".join(str(i) for i in range(n) if (S>>i)&1) + "}"
    print(f"=== {name} (n={n}, |allQ|={len(all_qks)}, |minQ|={len(min_qks)}) ===")
    print("  minQ:", [fmt(q) for q in min_qks])
    disj = [(q1, q2) for i, q1 in enumerate(min_qks) for q2 in min_qks[i+1:] if (q1 & q2) == 0]
    print(f"  disjoint minQ pairs ({len(disj)}):", [(fmt(a), fmt(b)) for a, b in disj[:10]])
    if n <= 8:
        lifted = []
        for S in all_qks:
            cov = closed_out(S)
            leaves = (~cov) & full
            lifted.append((S, leaves))
        min_hp = []
        for S, L in lifted:
            Q = S | (L << n)
            if not any(((S2 | (L2 << n)) & Q) == (S2 | (L2 << n)) and (S2 | (L2 << n)) != Q for S2, L2 in lifted):
                min_hp.append((S, L))
        print(f"  H+ minQ ({len(min_hp)}):", [(fmt(S), "L:"+fmt(L)) for S, L in min_hp])
        disj_hp = [(a, b) for i, a in enumerate(min_hp) for b in min_hp[i+1:] if ((a[0]&b[0])==0 and (a[1]&b[1])==0)]
        print(f"  H+ disjoint pairs ({len(disj_hp)}):", [((fmt(a[0]),fmt(a[1])), (fmt(b[0]),fmt(b[1]))) for a,b in disj_hp[:6]])

analyze("Break n=6 M12(H+) fail (T={0,1,2}, S={3,4,5})", 6, [(0,4),(1,0),(1,3),(2,0),(2,1),(3,5),(5,2)])
analyze("Break n=5 M2(H) fail (T={0,1,2}, S={3,4})", 5, [(0,2),(0,3),(1,0),(2,1),(3,2),(3,4),(4,1)])
analyze("3col n=10 allcol fail", 10, [(0,1),(0,8),(1,6),(2,0),(2,4),(2,9),(3,1),(4,5),(4,9),(5,0),(6,8),(7,0),(7,2),(7,6),(8,1),(8,3),(8,4),(8,9),(9,5),(9,7)])
analyze("3col n=12 peel fail", 12, [(0,1),(0,11),(1,2),(1,3),(1,6),(2,3),(2,4),(2,7),(3,11),(4,0),(5,3),(5,4),(5,6),(6,4),(6,11),(7,9),(8,0),(8,4),(8,7),(8,10),(9,2),(9,4),(9,8),(9,11),(10,2),(10,3),(10,5),(10,6),(10,9),(11,1),(11,4),(11,7),(11,10)])
