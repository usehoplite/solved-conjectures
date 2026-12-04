from fractions import Fraction

def test_gadget(shift, r_mode):
    n = 21
    out = [0] * n
    inn = [0] * n
    def add(u, v):
        out[u] |= (1 << v)
        inn[v] |= (1 << u)

    qr = {1, 2, 4}
    for i in range(7):
        add(7 + i, i)                   # u_i -> q_i
        add(14 + i, 7 + i)              # r_i -> u_i
        add((i + shift) % 7, 14 + i)    # q_{i+shift} -> r_i
        for d in qr:
            j = (i + d) % 7
            add(7 + i, 7 + j)           # U = Paley_7
            if r_mode == "paley":
                add(14 + i, 14 + j)     # R = Paley_7
            elif r_mode == "rev_paley":
                add(14 + j, 14 + i)
            if r_mode != "no_ur":
                add(7 + i, 14 + j)      # u_i -> r_j whenever u_i -> u_j

    def nplus_closed(S):
        res = S
        tmp = S
        while tmp:
            lb = tmp & -tmp
            res |= out[lb.bit_length() - 1]
            tmp ^= lb
        return res

    def npp_closed(S):
        return nplus_closed(nplus_closed(S))

    all_m = (1 << n) - 1
    adj = [out[i] | inn[i] for i in range(n)]
    qks = []
    def dfs(cur, avail):
        if npp_closed(cur) == all_m:
            qks.append(cur)
        if npp_closed(cur | avail) != all_m:
            return
        while avail:
            lb = avail & -avail
            v = lb.bit_length() - 1
            avail ^= lb
            dfs(cur | lb, avail & ~adj[v])
    dfs(0, all_m)

    q_mask = (1 << 7) - 1
    E0 = (1<<0)|(1<<1)|(1<<2)|(1<<4)
    avE0 = [F for F in qks if (F & E0) == 0]
    min_fq = min((F & q_mask).bit_count() for F in qks)
    # Check alpha(D)
    max_is = 0
    def dfs_is(sz, avail):
        nonlocal max_is
        if sz + avail.bit_count() <= max_is: return
        if sz > max_is: max_is = sz
        while avail:
            lb = avail & -avail
            v = lb.bit_length() - 1
            avail ^= lb
            dfs_is(sz + 1, avail & ~adj[v])
    dfs_is(0, all_m)
    print(f"shift={shift} r_mode={r_mode:10s}: sf={all(inn[i]!=0 for i in range(n))} alpha={max_is} |Q(D)|={len(qks):4d} avoidE0={len(avE0):3d} min|F&Q|={min_fq}")
    if avE0:
        F = avE0[0]
        print("  sample avoidE0:", [i for i in range(7) if (F>>i)&1], [i for i in range(7) if (F>>(7+i))&1], [i for i in range(7) if (F>>(14+i))&1])

for shift in (0, 1, 2, 4):
    for r_mode in ("paley", "rev_paley", "indep", "no_ur"):
        test_gadget(shift, r_mode)
