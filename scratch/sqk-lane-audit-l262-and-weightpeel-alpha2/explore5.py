from fractions import Fraction

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return [(full ^ (1 << u)) & ~(adj[u] | in_adj[u]) for u in range(n)]

def nplus_closed(adj, mask):
    cov = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        cov |= adj[u]
        m ^= lb
    return cov

def npp_closed(adj, mask):
    return nplus_closed(adj, nplus_closed(adj, mask))

def indep_sets(adj):
    n = len(adj)
    res = []
    for mask in range(1, 1 << n):
        ok = True
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if adj[u] & mask:
                ok = False
                break
            m ^= lb
        if ok:
            res.append(mask)
    return res

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [m for m in indep_sets(adj) if npp_closed(adj, m) == full]

def check_g9_plus_arcs():
    # G_9^KR plus 4->1, 5->2, 6->3 (so Delta(D_bar) = 3!)
    adj = [384, 260, 264, 258, 161, 193, 145, 270, 112]
    adj[4] |= (1 << 1)
    adj[5] |= (1 << 2)
    adj[6] |= (1 << 3)
    n = 9
    comp = complement_adj(adj)
    print("G_9^KR + {4->1,5->2,6->3}:")
    print("  Delta(D_bar):", max(bin(c).count("1") for c in comp))
    # Check alpha <= 2
    tri = False
    for u in range(n):
        for v in range(u+1, n):
            if ((comp[u] >> v) & 1) and (comp[u] & comp[v]):
                tri = True
    print("  alpha<=2:", not tri)
    qks = set(all_qks(adj))
    for b in [1, 2, 3]:
        print(f"  P={{0,{b}}} is QK:", ((1<<0)|(1<<b)) in qks)
    # Test w = (0, 7/31, 7/31, 7/31, 10/93, 10/93, 10/93, 0, 0)
    w = [Fraction(0), Fraction(7,31), Fraction(7,31), Fraction(7,31),
         Fraction(10,93), Fraction(10,93), Fraction(10,93), Fraction(0), Fraction(0)]
    iss = indep_sets(adj)
    best_is = max(sum(w[v] for v in range(n) if (nplus_closed(adj, s)>>v)&1) for s in iss)
    best_s_list = [[v for v in range(n) if (s>>v)&1] for s in iss
                   if sum(w[v] for v in range(n) if (nplus_closed(adj, s)>>v)&1) == best_is]
    print("  Under G_9^KR weight w: max IS cov =", best_is, "maximizers =", best_s_list)
    # Check {4, 2}:
    p42 = (1<<4) | (1<<2)
    print("  {4, 2} indep:", p42 in iss, "QK:", p42 in qks,
          "cov:", sum(w[v] for v in range(n) if (nplus_closed(adj, p42)>>v)&1))

check_g9_plus_arcs()
