def is_qr(d): return (d % 7) in (1, 2, 4)

def test_35(name, r_to_r_mode="none", r_to_q_mode="qi"):
    # U = 0..6, Q = 7..13, C_i = {14+3i, 14+3i+1, 14+3i+2}
    n = 35
    out = [0] * n
    inn = [0] * n
    def add(u, v):
        if u == v: return
        out[u] |= (1 << v)
        inn[v] |= (1 << u)

    for i in range(7):
        for j in range(7):
            if is_qr(j - i): add(i, j)
        add(i, 7 + i)

    for i in range(7):
        c = [14 + 3*i + a for a in range(3)]
        # 3-cycle
        add(c[0], c[1]); add(c[1], c[2]); add(c[2], c[0])
        for v in c:
            add(v, i)             # C_i -> u_i
            add((i + 3) % 7, v)   # u_{i+3} -> C_i
            add((i + 5) % 7, v)   # u_{i+5} -> C_i
            if r_to_q_mode == "qi":
                add(v, 7 + i)
            elif r_to_q_mode == "q_all_in":
                for q in range(7): add(7 + q, v)
            elif r_to_q_mode == "q_in_Ei":
                for off in (0, 1, 2, 4): add(7 + (i + off) % 7, v)

    if r_to_r_mode == "paley":
        for i in range(7):
            for j in range(7):
                if is_qr(j - i):
                    for a in range(3):
                        for b in range(3):
                            add(14 + 3*i + a, 14 + 3*j + b)
    elif r_to_r_mode == "anti_paley":
        for i in range(7):
            for j in range(7):
                if is_qr(i - j):
                    for a in range(3):
                        for b in range(3):
                            add(14 + 3*i + a, 14 + 3*j + b)

    adj = [out[u] | inn[u] for u in range(n)]
    sf = all(inn[u] != 0 for u in range(n))

    # Check alpha <= 7? (Only fast if r_to_r_mode != none)
    in2 = [0] * n
    out2 = [0] * n
    for u in range(n):
        r1 = inn[u] | (1 << u); r2 = r1; t = r1
        while t:
            w = (t & -t).bit_length() - 1; t &= t - 1; r2 |= inn[w]
        in2[u] = r2
        o1 = out[u] | (1 << u); o2 = o1; t = o1
        while t:
            w = (t & -t).bit_length() - 1; t &= t - 1; o2 |= out[w]
        out2[u] = o2

    all_mask = (1 << n) - 1
    def exists_qk_avoiding(forbid):
        nodes = 0
        def dfs(S, cand, dom):
            nonlocal nodes
            nodes += 1
            if nodes > 200000: return -1
            uncov = all_mask & ~dom
            if uncov == 0: return S
            best_u, best_c = -1, 100
            t = uncov
            while t:
                u = (t & -t).bit_length() - 1; t &= t - 1
                c = (cand & in2[u]).bit_count()
                if c == 0: return None
                if c < best_c:
                    best_c, best_u = c, u
                    if c == 1: break
            opts = cand & in2[best_u]
            while opts:
                v = (opts & -opts).bit_length() - 1; opts &= opts - 1
                res = dfs(S | (1 << v), cand & ~adj[v] & ~(1 << v), dom | out2[v])
                if res is not None: return res
                cand &= ~(1 << v)
            return None
        return dfs(0, all_mask & ~forbid, 0)

    # Check king 0 (symmetric by Z_7!)
    Ei = 0
    for off in (0, 1, 2, 4): Ei |= (1 << (7 + off))
    F = exists_qk_avoiding(Ei)
    if F == -1:
        print(f"{name}: sf={sf}, TIMEOUT")
    elif F is None:
        print(f"{name}: sf={sf}, *** KING 0 HAS NO QK AVOIDING E_0! (0/7 KINGS AVOIDABLE BY Z_7 SYMMETRY!) ***")
    else:
        verts = [v for v in range(n) if (F >> v) & 1]
        print(f"{name}: sf={sf}, king 0 avoidable via F={verts}")

test_35("R=paley, r->q_i", "paley", "qi")
test_35("R=anti_paley, r->q_i", "anti_paley", "qi")
test_35("R=paley, E_i->r", "paley", "q_in_Ei")
test_35("R=anti_paley, E_i->r", "anti_paley", "q_in_Ei")
