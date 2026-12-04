from fractions import Fraction

def eval_graph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v and v not in inn[u], f"not oriented: {u}->{v}"
        out[u].add(v)
        inn[v].add(u)
    assert all(1 <= len(inn[v]) <= 4 for v in range(n)), f"d_in out of range: {[len(inn[v]) for v in range(n)]}"
    assert all(len(out[v]) >= 1 for v in range(n)), "sink found"

    S = [set() for _ in range(n)]
    T = [set() for _ in range(n)]
    U = [set() for _ in range(n)]
    a1 = [1] * n
    m1 = [0] * n
    A = [set() for _ in range(n)]
    Tinv = [set() for _ in range(n)]

    for v in range(n):
        Npv = out[v]
        Npv_c = Npv | {v}
        for s in range(n):
            if s not in Npv_c and inn[s].issubset(Npv):
                S[v].add(s)
        NpS = set()
        for s in S[v]:
            NpS |= out[s]
        T[v] = NpS - (Npv_c | S[v])
        U[v] = Npv_c | S[v] | T[v]
        a1[v] = 0 if (S[v] & inn[v]) else 1
        m1[v] = len(Npv) + len(T[v]) - len(S[v]) - 1 + 2 * (1 - a1[v])
        for s in S[v]:
            A[s].add(v)
        for t in T[v]:
            Tinv[t].add(v)

    lh_pen = [0] * n
    max_lh = -999
    for u in range(n):
        if len(out[u]) == 1:
            v = next(iter(out[u]))
            base = {u, v} | out[u] | out[v]
            Np = out[u] | out[v]
            Suv = {s for s in range(n) if s not in base and inn[s].issubset(Np)}
            NpS = set()
            for s in Suv:
                NpS |= out[s]
            Uuv = base | Suv | NpS
            a_arc = 0 if ((Suv & inn[u]) and (Suv & inn[v])) else 1
            mlh = len(Uuv) - 2 * (len(Suv) + a_arc)
            max_lh = max(max_lh, mlh)
            if a1[v] == 1 and u not in U[v]:
                lh_pen[v] = 1

    phi_loc = [Fraction(0)] * n
    for v in range(n):
        phi_loc[v] = sum(Fraction(len(A[u]), len(out[u])) for u in inn[v]) - len(inn[v]) - len(Tinv[v])
    phi_star = list(phi_loc)
    for u in range(n):
        if len(out[u]) == 1 and len(inn[u]) == 1:
            v = next(iter(out[u]))
            phi_star[u] += 1
            phi_star[v] -= 1
    phi_net = [phi_star[v] - 2 * (1 - a1[v]) - lh_pen[v] for v in range(n)]
    return m1, max_lh, phi_loc, phi_star, phi_net, A, Tinv, a1, lh_pen

C = 3
n = 10 * C
arcs = set()
def vid(i, r): return 10 * (i % C) + r
for i in range(C):
    v = vid(i, 0)
    p = vid(i, 1)
    u1, u2 = vid(i, 2), vid(i, 3)
    w1, w2 = vid(i, 4), vid(i, 5)
    m1, m2 = vid(i, 6), vid(i, 7)
    s1, s2 = vid(i, 8), vid(i, 9)
    vp, pp = vid(i - 1, 0), vid(i - 1, 1)
    arcs.add((p, u1)); arcs.add((p, u2))
    arcs.add((u1, v)); arcs.add((u2, v))
    arcs.add((w1, v)); arcs.add((w1, p))
    arcs.add((w2, v)); arcs.add((w2, p))
    arcs.add((vp, p)); arcs.add((pp, p))
    for x in (vp, pp):
        for m in (m1, m2):
            arcs.add((x, m))
    for m in (m1, m2):
        for w in (w1, w2):
            arcs.add((m, w))
    arcs.add((v, s1)); arcs.add((v, s2))
    arcs.add((s1, vid(i + 1, 6))); arcs.add((s2, vid(i + 1, 7)))

m1, max_lh, phi_loc, phi_star, phi_net, A, Tinv, a1, lh_pen = eval_graph(n, arcs)
print(f"Layered q=2 gadget (n={n}): max_t1={max(m1)}, max_lh={max_lh}, max_phi_net={max(phi_net)}")
names = ["v", "p", "u1", "u2", "w1", "w2", "m1", "m2", "s1", "s2"]
for r in range(10):
    print(f"  {names[r]:>2}: m1={m1[r]:>3}, |A|={len(A[r])}, |T^-1|={len(Tinv[r])}, phi_loc={str(phi_loc[r]):>6}, phi_star={str(phi_star[r]):>6}, phi_net={str(phi_net[r]):>6}")
print(f"Sum phi_star = {sum(phi_star)}, Sum phi_net = {sum(phi_net)}")
