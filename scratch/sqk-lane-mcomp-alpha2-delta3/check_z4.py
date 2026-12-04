def check_z4(name, adj):
    n = len(adj)
    out = [set(v for v in range(n) if (adj[u] >> v) & 1) for u in range(n)]
    inn = [set(u for u in range(n) if v in out[u]) for v in range(n)]
    loopless = all(u not in out[u] for u in range(n))
    oriented = all(not (v in out[u] and u in out[v]) for u in range(n) for v in range(n))
    alpha2 = True
    for u in range(n):
        M = set(range(n)) - {u} - out[u] - inn[u]
        for v in M:
            for w in M:
                if v < w and w not in out[v] and v not in out[w]:
                    alpha2 = False
    def reach(g):
        vis = {0}; stack = [0]
        while stack:
            x = stack.pop()
            for y in g[x]:
                if y not in vis: vis.add(y); stack.append(y)
        return len(vis) == n
    sc = reach(out) and reach(inn)
    def N2(S):
        r = set(S)
        for u in S: r |= out[u]
        for u in list(r): r |= out[u]
        return r
    kings = [u for u in range(n) if len(N2({u})) == n]
    print(f"=== {name} (n={n}) ===")
    print(f"  loopless={loopless}, oriented={oriented}, alpha<=2={alpha2}, SC={sc}, kings={kings}")
    for u in range(4):
        M = set(range(n)) - {u} - out[u] - inn[u]
        Bu = inn[u] - N2({u})
        degs = {v: len(out[v] & M) for v in M}
        maxd = max(degs.values())
        max_vs = [v for v, d in degs.items() if d == maxd]
        nxt = (u + 1) % 4
        fail_max = [v for v in max_vs if nxt not in N2({v})]
        print(f"  u={u}: B={sorted(Bu)}, |M|={len(M)}, maxd={maxd}, max_vs={max_vs}, fail_nxt={fail_max}")

check_z4("Z4_Canon_Tie12", [2312,769,1538,3076,3206,2332,809,1603,2192,304,608,1216])
check_z4("Z4_Canon_Strict20", [638984,233473,405506,811012,846470,644380,244265,423235,428105,790915,598550,214060,232464,399648,795456,607872,148368,296496,531552,76224])
