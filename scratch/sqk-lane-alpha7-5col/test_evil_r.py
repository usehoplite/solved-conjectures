from itertools import combinations

def is_qr(d): return (d % 7) in (1, 2, 4)

def test_gadget(name, r_to_q_offsets, r_clique=True, q_to_u_offsets=()):
    # U = 0..6, Q = 7..13, R = 14..20
    n = 21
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
        for off in q_to_u_offsets:
            add(7 + (i + off) % 7, i)

    for i in range(7):
        ri = 14 + i
        add(ri, i)             # r_i -> u_i (blocks king i)
        add((i + 3) % 7, ri)   # u_{i+3} -> r_i
        add((i + 5) % 7, ri)   # u_{i+5} -> r_i
        for off in r_to_q_offsets:
            add(ri, 7 + (i + off) % 7)

    if r_clique:
        for i in range(7):
            for j in range(7):
                if is_qr(j - i): add(14 + i, 14 + j)

    adj = [out[u] | inn[u] for u in range(n)]
    sf = all(inn[u] != 0 for u in range(n))

    # Check alpha <= 7
    def has_is(k, cand):
        if k == 0: return True
        if cand.bit_count() < k: return False
        v = (cand & -cand).bit_length() - 1
        rest = cand & ~(1 << v)
        if has_is(k - 1, rest & ~adj[v]): return True
        return has_is(k, rest)
    alpha_ok = not has_is(8, (1 << n) - 1)

    # Precompute in2, out2
    in2 = [0] * n
    out2 = [0] * n
    for u in range(n):
        r1 = inn[u] | (1 << u)
        r2 = r1
        t = r1
        while t:
            w = (t & -t).bit_length() - 1
            t &= t - 1
            r2 |= inn[w]
        in2[u] = r2
        o1 = out[u] | (1 << u)
        o2 = o1
        t = o1
        while t:
            w = (t & -t).bit_length() - 1
            t &= t - 1
            o2 |= out[w]
        out2[u] = o2

    all_mask = (1 << n) - 1
    def exists_qk_avoiding(forbid):
        def dfs(S, cand, dom):
            uncov = all_mask & ~dom
            if uncov == 0: return S
            best_u, best_c = -1, 100
            t = uncov
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                c = (cand & in2[u]).bit_count()
                if c == 0: return None
                if c < best_c:
                    best_c, best_u = c, u
                    if c == 1: break
            opts = cand & in2[best_u]
            while opts:
                v = (opts & -opts).bit_length() - 1
                opts &= opts - 1
                res = dfs(S | (1 << v), cand & ~adj[v] & ~(1 << v), dom | out2[v])
                if res is not None: return res
                cand &= ~(1 << v)
            return None
        return dfs(0, all_mask & ~forbid, 0)

    avoided_kings = []
    sample_F = None
    for i in range(7):
        Ei = 0
        for off in (0, 1, 2, 4): Ei |= (1 << (7 + (i + off) % 7))
        F = exists_qk_avoiding(Ei)
        if F is not None:
            avoided_kings.append(i)
            if sample_F is None:
                sample_F = (i, [v for v in range(n) if (F >> v) & 1])
    print(f"{name}: sf={sf}, alpha<=7={alpha_ok}, avoidable_kings={len(avoided_kings)}/7, sample={sample_F}")

test_gadget("r_i -> q_i (Paley R)", [0], True)
test_gadget("r_i -> q_i (indep R)", [0], False)
test_gadget("r_i -> E_i (Paley R)", [0,1,2,4], True)
test_gadget("r_i -> Q\\E_i (Paley R)", [3,5,6], True)
test_gadget("r_i -> q_i + q_{i+3}->u_i (Paley R)", [0], True, [3])
test_gadget("r_i -> q_i + all Q\\E_i->u_i (Paley R)", [0], True, [3,5,6])
