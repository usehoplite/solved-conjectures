from fractions import Fraction
import itertools

def analyze_digraph(name, n, adj):
    print(f"=== {name} (n={n}) adj={adj} ===")
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    full = (1 << n) - 1
    out2 = [0]*n
    for u in range(n):
        m = (1 << u) | adj[u]
        for v in range(n):
            if (adj[u] >> v) & 1:
                m |= adj[v]
        out2[u] = m
    # Check alpha(D)
    max_is = 0
    all_qks = []
    for mask in range(1, 1 << n):
        ok = True
        cov = 0
        for u in range(n):
            if (mask >> u) & 1:
                if (adj[u] & mask) != 0:
                    ok = False
                    break
                cov |= out2[u]
        if ok:
            sz = bin(mask).count('1')
            if sz > max_is: max_is = sz
            if cov == full:
                all_qks.append([u for u in range(n) if (mask >> u) & 1])
    print(f"  alpha(D) = {max_is}, #QKs = {len(all_qks)}, QKs = {all_qks}")
    for u in range(n):
        M = [v for v in range(n) if v != u and not ((adj[u]>>v)&1) and not ((in_adj[u]>>v)&1)]
        B = [v for v in range(n) if ((in_adj[u]>>v)&1) and not ((out2[u]>>v)&1)]
        Mcov = [x for x in M if all((out2[x]>>b)&1 for b in B)]
        out_n = [v for v in range(n) if (adj[u]>>v)&1]
        in_n = [v for v in range(n) if (in_adj[u]>>v)&1]
        print(f"  v={u}: out={out_n} in={in_n} M={M} B={B} Mcov={Mcov}")
    # Print skew-symmetric matrix M
    print("  Skew matrix M:")
    for u in range(n):
        row = []
        for v in range(n):
            uv = (adj[u]>>v)&1
            vu = (adj[v]>>u)&1
            row.append(1 if (uv and not vu) else (-1 if (vu and not uv) else 0))
        print(f"    {u}: {row}")

analyze_digraph("Smallest_no_unb_opt_p", 6, [8,32,1,18,3,4])
