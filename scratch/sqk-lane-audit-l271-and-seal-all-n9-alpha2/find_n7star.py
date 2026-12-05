from verify_all import gen_tournaments, is_two_okp, get_qks, exact_wlqk_lp

t6 = gen_tournaments(6)
for idx, g6 in enumerate(t6):
    for ne_v in range(6):
        # add vertex 6 non-adjacent to ne_v, oriented to the other 5
        others = [u for u in range(6) if u != ne_v]
        for mask in range(32):
            adj = list(g6) + [0]
            for i, u in enumerate(others):
                if (mask >> i) & 1:
                    adj[6] |= 1 << u
                else:
                    adj[u] |= 1 << 6
            if not is_two_okp(7, adj):
                qks = get_qks(7, adj)
                t, _, _ = exact_wlqk_lp(7, [c for _, c in qks])
                print("FOUND N_7^*:", adj, "ne=(6,", ne_v, ") t_WLQK=", t)
                raise SystemExit(0)
