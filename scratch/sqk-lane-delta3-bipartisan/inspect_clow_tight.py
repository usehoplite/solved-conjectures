def inspect_clow(name, adj):
    n = len(adj)
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    print(f"=== {name} (n={n}) ===")
    for v in range(n):
        out_v = [u for u in range(n) if (adj[v]>>u)&1]
        in_v = [u for u in range(n) if (in_adj[v]>>u)&1]
        Npv = (1 << v) | adj[v]
        Sv = [u for u in range(n) if not ((Npv>>u)&1) and (in_adj[u] & ~Npv) == 0]
        NpSv = 0
        for s in Sv: NpSv |= adj[s]
        Ev = adj[v] | NpSv
        E_list = [u for u in range(n) if (Ev>>u)&1]
        v_in = (NpSv >> v) & 1
        margin = len(E_list) - len(Sv) - (0 if v_in else 1)
        print(f"  v={v}: out={out_v} in={in_v} S(v)={Sv} E(v)={E_list} v_in_NpS={v_in} margin={margin}")

inspect_clow("n=6 oriented", [6,32,10,18,3,0])
inspect_clow("n=6 digons", [2,21,0,16,42,16])
inspect_clow("n=8 oriented", [16,32,8,146,64,148,0,1])
