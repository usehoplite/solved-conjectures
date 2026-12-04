def is_qr(d): return (d % 7) in (1, 2, 4)

def test_type_in(name, use_3cycle=False, r_to_r="none", q_in_offsets=(1,), u_in_offsets=(3, 5), q_to_u=()):
    k_per = 3 if use_3cycle else 1
    n = 14 + 7 * k_per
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
        for off in q_to_u:
            add(7 + (i + off) % 7, i)

    for i in range(7):
        c = [14 + k_per * i + a for a in range(k_per)]
        if use_3cycle:
            add(c[0], c[1]); add(c[1], c[2]); add(c[2], c[0])
        for v in c:
            add(v, i)
            for off in u_in_offsets:
                add((i + off) % 7, v)
            for off in q_in_offsets:
                add(7 + (i + off) % 7, v)

    if r_to_r == "paley":
        for i in range(7):
            for j in range(7):
                if is_qr(j - i):
                    for a in range(k_per):
                        for b in range(k_per):
                            add(14 + k_per * i + a, 14 + k_per * j + b)
    elif r_to_r == "anti_paley":
        for i in range(7):
            for j in range(7):
                if is_qr(i - j):
                    for a in range(k_per):
                        for b in range(k_per):
                            add(14 + k_per * i + a, 14 + k_per * j + b)

    adj = [out[u] | inn[u] for u in range(n)]
    sf = all(inn[u] != 0 for u in range(n))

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
            if nodes > 500000: return -1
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

    Ei = 0
    for off in (0, 1, 2, 4): Ei |= (1 << (7 + off))
    F = exists_qk_avoiding(Ei)
    # Also check alpha <= 7 for n <= 21
    alpha_str = "?"
    if n <= 21:
        def has_is(k, cand):
            if k == 0: return True
            if cand.bit_count() < k: return False
            v = (cand & -cand).bit_length() - 1
            rest = cand & ~(1 << v)
            if has_is(k - 1, rest & ~adj[v]): return True
            return has_is(k, rest)
        alpha_str = str(not has_is(8, all_mask))
    if F == -1:
        print(f"{name}: sf={sf}, alpha<=7={alpha_str}, TIMEOUT")
    elif F is None:
        print(f"{name}: sf={sf}, alpha<=7={alpha_str}, *** 0/7 KINGS AVOIDABLE! ***")
    else:
        verts = [v for v in range(n) if (F >> v) & 1]
        print(f"{name}: sf={sf}, alpha<=7={alpha_str}, king 0 avoidable via F={verts}")

test_type_in("21v indep R, q_{i+1}->r_i, u_{i+3,5}->r_i", False, "none", (1,), (3,5))
test_type_in("21v paley R, q_{i+1}->r_i, u_{i+3,5}->r_i", False, "paley", (1,), (3,5))
test_type_in("21v anti_paley R, q_{i+1}->r_i, u_{i+3,5}->r_i", False, "anti_paley", (1,), (3,5))
test_type_in("21v indep R, q_{i+1}->r_i, NO u->r", False, "none", (1,), ())
test_type_in("21v paley R, q_{i+1}->r_i, NO u->r", False, "paley", (1,), ())
test_type_in("21v indep R, q_{i+1,2,4}->r_i, u_{i+3,5}->r_i", False, "none", (1,2,4), (3,5))
test_type_in("35v 3cyc indep R, q_{i+1}->C_i, u_{i+3,5}->C_i", True, "none", (1,), (3,5))
test_type_in("35v 3cyc paley R, q_{i+1}->C_i, u_{i+3,5}->C_i", True, "paley", (1,), (3,5))
test_type_in("35v 3cyc indep R, q_{i+1}->C_i, NO u->C", True, "none", (1,), ())
test_type_in("21v indep R, q_{i+1}->r_i, u_{i+3,5}->r_i, q_{i+3}->u_i", False, "none", (1,), (3,5), (3,))

def test_r_circ(name, q_offs, r_offs, u_offs=(), q_to_u=()):
    n = 21
    out = [0]*n; inn = [0]*n
    def add(u, v):
        if u != v: out[u] |= (1<<v); inn[v] |= (1<<u)
    for i in range(7):
        for j in range(7):
            if is_qr(j-i): add(i, j)
        add(i, 7+i)
        add(14+i, i)
        for o in q_offs: add(7+(i+o)%7, 14+i)
        for o in r_offs: add(14+(i+o)%7, 14+i)
        for o in u_offs: add((i+o)%7, 14+i)
        for o in q_to_u: add(7+(i+o)%7, i)
    adj = [out[u]|inn[u] for u in range(n)]
    sf = all(inn[u] != 0 for u in range(n))
    all_mask = (1<<n)-1
    def has_is(k, cand):
        if k == 0: return True
        if cand.bit_count() < k: return False
        v = (cand & -cand).bit_length()-1
        rest = cand & ~(1<<v)
        return has_is(k-1, rest & ~adj[v]) or has_is(k, rest)
    alpha7 = not has_is(8, all_mask)
    in2 = [0]*n; out2 = [0]*n
    for u in range(n):
        r1 = inn[u]|(1<<u); r2 = r1; t = r1
        while t: w=(t&-t).bit_length()-1; t&=t-1; r2|=inn[w]
        in2[u] = r2
        o1 = out[u]|(1<<u); o2 = o1; t = o1
        while t: w=(t&-t).bit_length()-1; t&=t-1; o2|=out[w]
        out2[u] = o2
    def find_qk(forbid):
        def dfs(S, cand, dom):
            uncov = all_mask & ~dom
            if uncov == 0: return S
            bu, bc = -1, 100
            t = uncov
            while t:
                u=(t&-t).bit_length()-1; t&=t-1
                c=(cand & in2[u]).bit_count()
                if c == 0: return None
                if c < bc: bc, bu = c, u
            opts = cand & in2[bu]
            while opts:
                v=(opts&-opts).bit_length()-1; opts&=opts-1
                res = dfs(S|(1<<v), cand & ~adj[v] & ~(1<<v), dom | out2[v])
                if res is not None: return res
                cand &= ~(1<<v)
            return None
        return dfs(0, all_mask & ~forbid, 0)
    Ei = sum(1<<(7+o) for o in (0,1,2,4))
    F = find_qk(Ei)
    fv = None if F is None else [v for v in range(n) if (F>>v)&1]
    print(f"{name}: sf={sf}, alpha<=7={alpha7}, F={fv}")

print("\n--- Circulant R_in tests ---")
test_r_circ("q_{i+1,4}->r_i, r_{i+3}->r_i", (1,4), (3,))
test_r_circ("q_{i+1,4}->r_i, r_{i+3,5}->r_i", (1,4), (3,5))
test_r_circ("q_{i+1,4}->r_i, r_{i+3}->r_i, u_{i+3,5}->r_i", (1,4), (3,), (3,5))
test_r_circ("q_{i+1,2}->r_i, r_{i+5}->r_i", (1,2), (5,))
test_r_circ("q_{i+2,4}->r_i, r_{i+6}->r_i", (2,4), (6,))
