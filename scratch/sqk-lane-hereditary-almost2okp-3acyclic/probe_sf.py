def ok_acyclic(n, adj, S):
    S = set(S)
    indeg = {u: 0 for u in S}
    for u in S:
        for v in adj[u]:
            if v in S:
                indeg[v] += 1
    rem = set(S)
    K = set()
    while rem:
        srcs = sorted([u for u in rem if indeg[u] == 0])
        if not srcs:
            return None
        u = srcs[0]
        K.add(u)
        to_del = {u} | (adj[u] & rem)
        for w in to_del:
            rem.remove(w)
            for z in adj[w]:
                if z in rem:
                    indeg[z] -= 1
    return K

def two_set_2okp(n, adj, V, A1, A2):
    V = set(V)
    A1 = set(A1) & V
    A2 = set(A2) & V
    def Np(S):
        res = set()
        for u in S:
            res |= (adj[u] & V)
        return res
    X = A2 - Np(A1)
    tA1 = A1 | X
    tA2 = A2 - X
    U = tA1 - Np(tA2)
    KU = ok_acyclic(n, adj, U)
    Wp = tA2 - Np(KU)
    KWp = ok_acyclic(n, adj, Wp)
    Q1 = KU | KWp
    B1 = tA1 - KU
    Y = tA2 - KWp
    Y0 = Y - Np(B1)
    KY0 = ok_acyclic(n, adj, Y0)
    B1p = B1 - Np(KY0)
    KB1p = ok_acyclic(n, adj, B1p)
    Q2 = KY0 | KB1p
    return Q1, Q2

def is_qk(n, adj, Q):
    for u in Q:
        for v in Q:
            if v in adj[u]:
                return False
    r1 = set(Q)
    for u in Q:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    return len(r2) == n

def peel_sf(n, adj, V):
    rem = set(V)
    I, S_iso = set(), set()
    while rem:
        in_d = {u: 0 for u in rem}
        for u in rem:
            for v in adj[u]:
                if v in rem:
                    in_d[v] += 1
        srcs = sorted([u for u in rem if in_d[u] == 0])
        if not srcs:
            break
        act = [u for u in srcs if (adj[u] & rem)]
        if act:
            u = act[0]
            I.add(u)
            rem -= ({u} | (adj[u] & rem))
        else:
            u = srcs[0]
            S_iso.add(u)
            rem.remove(u)
    return I, S_iso, rem

def build_sf_a2okp(k, p, oriented=False):
    idx = 6
    if oriented:
        z1, z2 = 6, 7
        idx = 8
    S0 = list(range(idx, idx + k)); idx += k
    U1 = list(range(idx, idx + p)); idx += p
    U2 = list(range(idx, idx + p)); idx += p
    n = idx
    adj = [set() for _ in range(n)]
    x, a, b, c, y1, y2 = 0, 1, 2, 3, 4, 5
    adj[x].update([a, y1, y2] + S0)
    adj[a].add(b)
    adj[b].update([c, x])
    adj[c].add(y1)
    for s in S0:
        adj[s].add(b)
    if not oriented:
        adj[y1].add(y2)
        adj[y2].add(y1)
        A1 = {a, c, y1} | set(U2)
        A2 = {b, y2} | set(S0) | set(U1)
    else:
        adj[y1].add(z1)
        adj[z1].add(y2)
        adj[y2].add(z2)
        adj[z2].add(y1)
        A1 = {a, c, y1, z1} | set(U2)
        A2 = {b, y2, z2} | set(S0) | set(U1)
    for u in U1:
        adj[y1].add(u)
        adj[u].add(c)
    for u in U2:
        adj[y2].add(u)
        adj[u].add(c)
    return n, adj, x, A1, A2

def build_sf_ori_c3(k, p):
    # x=0, a=1, b=2, c1=3, c2=4
    # C3_1: y1=5 -> v1=6 -> w1=7 -> y1=5
    # C3_2: y2=8 -> v2=9 -> w2=10 -> y2=8
    idx = 11
    S0 = list(range(idx, idx + k)); idx += k
    U1 = list(range(idx, idx + p)); idx += p
    U2 = list(range(idx, idx + p)); idx += p
    n = idx
    adj = [set() for _ in range(n)]
    x, a, b, c1, c2 = 0, 1, 2, 3, 4
    y1, v1, w1 = 5, 6, 7
    y2, v2, w2 = 8, 9, 10
    adj[x].update([a, y1, y2] + S0)
    adj[a].add(b)
    adj[b].update([c1, c2, x])
    adj[c1].add(w1)
    adj[c2].add(w2)
    for s in S0:
        adj[s].add(b)
    adj[y1].add(v1); adj[v1].add(w1); adj[w1].add(y1)
    adj[y2].add(v2); adj[v2].add(w2); adj[w2].add(y2)
    adj[v1].add(x); adj[v2].add(x)
    for u in U1:
        adj[y1].add(u)
        adj[u].add(c1)
    for u in U2:
        adj[y2].add(u)
        adj[u].add(c2)
    # A1: {a, c1, y1, v2, w2} u U2 (acyclic: v2->w2; c1,y1,U2 isolated in A1)
    # A2: {b, c2, v1, w1, y2} u S0 u U1 (acyclic: S0->b; v1->w1; c2,y2,U1 isolated in A2)
    A1 = {a, c1, y1, v2, w2} | set(U2)
    A2 = {b, c2, v1, w1, y2} | set(S0) | set(U1)
    return n, adj, x, A1, A2

def check_witness(name, n, adj, x, A1, A2, ori=False):
    H = set(range(n)) - {x}
    assert A1 | A2 == H and not (A1 & A2)
    assert ok_acyclic(n, adj, A1) is not None, f"{name}: A1 not acyclic"
    assert ok_acyclic(n, adj, A2) is not None, f"{name}: A2 not acyclic"
    indeg = [0]*n
    digons = 0
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
            if u in adj[v] and u < v:
                digons += 1
    assert all(d > 0 for d in indeg), f"{name}: not source-free"
    assert all(len(adj[u]) > 0 for u in range(n)), f"{name}: not sink-free"
    if ori:
        assert digons == 0, f"{name}: has digons"
    Rx = H - adj[x]
    Ix, Sx, Rsx = peel_sf(n, adj, Rx)
    in_x = {u for u in range(n) if x in adj[u]}
    best_rx = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsx, a1, a2)
        for Q in (Q1, Q2):
            B = Ix | Q
            if not (B & in_x):
                K = B | {x}
            else:
                r1 = B | set().union(*(adj[u] for u in B))
                r2 = r1 | set().union(*(adj[u] for u in r1))
                K = B | (Sx - r2)
            assert is_qk(n, adj, K)
            best_rx = min(best_rx, len(K))
    Ih, Sh, Rsh = peel_sf(n, adj, H)
    r1I = Ih | (set().union(*(adj[u] for u in Ih)) & H if Ih else set())
    r2I = r1I | (set().union(*(adj[u] for u in r1I)) & H if r1I else set())
    S0 = Sh - r2I
    best_hp = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsh, a1, a2)
        for Q in (Q1, Q2):
            B = Ih | Q
            for K in [B | S0, (B - adj[x]) | {x}]:
                if is_qk(n, adj, K):
                    best_hp = min(best_hp, len(K))
    print(f"{name}: n={n}, half={n//2}, digons={digons}, peel_Rx={best_rx}, peel_H+={best_hp}, Q1={len(Q1)}, Q2={len(Q2)}, BREAK={min(best_rx, best_hp) > n//2}")

for name, k, p in [("SF_ORI_C3_k3_p5", 3, 5), ("SF_ORI_C3_k4_p6", 4, 6), ("SF_ORI_C3_k5_p7", 5, 7), ("SF_ORI_C3_k3_p4", 3, 4)]:
    check_witness(name, *build_sf_ori_c3(k, p), ori=True)

for name, k, p, ori in [
    ("SF_17_digon", 3, 4, False),
    ("SF_20_even_digon", 4, 5, False),
    ("SF_21_ori", 3, 5, True),
    ("SF_24_even_ori", 4, 6, True),
]:
    n, adj, x, A1, A2 = build_sf_a2okp(k, p, ori)
    H = set(range(n)) - {x}
    assert A1 | A2 == H and not (A1 & A2)
    assert ok_acyclic(n, adj, A1) is not None
    assert ok_acyclic(n, adj, A2) is not None
    indeg = [0]*n
    digons = 0
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
            if u in adj[v] and u < v:
                digons += 1
    assert all(d > 0 for d in indeg), "not source-free"
    assert all(len(adj[u]) > 0 for u in range(n)), "not sink-free"
    if ori:
        assert digons == 0

    Rx = H - adj[x]
    Ix, Sx, Rsx = peel_sf(n, adj, Rx)
    in_x = {u for u in range(n) if x in adj[u]}
    best_rx = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsx, a1, a2)
        for Q in (Q1, Q2):
            B = Ix | Q
            if not (B & in_x):
                K = B | {x}
            else:
                r1 = B | set().union(*(adj[u] for u in B))
                r2 = r1 | set().union(*(adj[u] for u in r1))
                K = B | (Sx - r2)
            assert is_qk(n, adj, K)
            best_rx = min(best_rx, len(K))

    Ih, Sh, Rsh = peel_sf(n, adj, H)
    r1I = Ih | (set().union(*(adj[u] for u in Ih)) & H if Ih else set())
    r2I = r1I | (set().union(*(adj[u] for u in r1I)) & H if r1I else set())
    S0 = Sh - r2I
    best_hp = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsh, a1, a2)
        for Q in (Q1, Q2):
            B = Ih | Q
            for K in [B | S0, (B - adj[x]) | {x}]:
                if is_qk(n, adj, K):
                    best_hp = min(best_hp, len(K))
    print(f"{name}: n={n}, half={n//2}, digons={digons}, peel_Rx={best_rx}, peel_H+={best_hp}, BREAK={min(best_rx, best_hp) > n//2}")
