from fractions import Fraction

def eval_disch_exact(n, arcs, name=""):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v and v not in inn[u], f"not oriented: {u}->{v}"
        out[u].add(v)
        inn[v].add(u)
    assert all(1 <= len(inn[v]) <= 4 for v in range(n)), f"d_in bad: {[len(inn[v]) for v in range(n)]}"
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

    phi0 = [Fraction(0)] * n
    for v in range(n):
        phi0[v] = sum(Fraction(len(A[u]), len(out[u])) for u in inn[v]) - len(inn[v]) - len(Tinv[v]) - 2 * (1 - a1[v]) - lh_pen[v]
    # Exact conservation check:
    lhs = sum(len(S[w]) - len(out[w]) - len(T[w]) - 2 * (1 - a1[w]) - lh_pen[w] for w in range(n))
    assert sum(phi0) == lhs, f"Conservation failed: {sum(phi0)} != {lhs}"

    # Rule 1 + Rule 3
    p13 = list(phi0)
    for u in range(n):
        if len(out[u]) == 1 and phi0[u] < 0:
            v = next(iter(out[u]))
            p13[v] += phi0[u]
            p13[u] -= phi0[u]
        elif len(out[u]) >= 2 and len(inn[u]) == 1 and phi0[u] < 0:
            p = next(iter(inn[u]))
            p13[p] += phi0[u]
            p13[u] -= phi0[u]
    assert sum(p13) == lhs

    # Rule 2 (EXACT conservation: p123[p] -= p13[p])
    p123 = list(p13)
    for p in range(n):
        if p13[p] >= 0:
            continue
        targets = []
        for u in out[p]:
            if len(out[u]) == 1:
                targets.append(next(iter(out[u])))
        if targets:
            share = p13[p] / len(targets)
            p123[p] -= p13[p]
            for v in targets:
                p123[v] += share
    assert sum(p123) == lhs
    print(f"[{name}] n={n}: max_t1={max(m1):>2}, max_lh={max_lh:>2}, max_p13={str(max(p13)):>6}, max_p123={str(max(p123)):>6}, sum={lhs}")
    return m1, max_lh, p13, p123

# 1. 15-vertex q=4 cycle: h_i -> {u_{i,1..4}} -> h_{i+1}
arcs1 = set()
for i in range(3):
    hi, hn = i, (i + 1) % 3
    for j in range(4):
        u = 3 + 4 * i + j
        arcs1.add((hi, u))
        arcs1.add((u, hn))
eval_disch_exact(15, arcs1, "q=4 15v cycle")

# 2. C_3[I_2]+2partner PLUS an extra q=4 sink-hub v_i receiving 4 leaves from hub (i,0)
# (to test unconstrained p123 > 0!)
k = 3
arcs2 = set()
# 0..5: hubs (i,a)
# 6..17: 2 partner leaves per hub
# 18..20: extra hub v_i receiving 4 leaves from (i,0)? Wait: (i,0) already has 2 leaves to (i,1).
# Let (i,0) send 4 NEW V1-leaves to v_i, and v_i sends 2 V1-leaves back? No, just v_i -> (i+1,0)? d^-((i+1,0)) is 4.
# Instead, replace the 2 leaves from (i,0) to (i,1) with 4 leaves from (i,0) to v_i, and v_i -> 2 leaves -> (i,1)!
# Actually simpler: C_3[I_2] where (i,0) has d^-=4 (from (i-1,0),(i-1,1) and 2 leaves from (i,1)),
# AND (i,0) ALSO has 4 leaves -> v_i, and v_i -> (i+1,0)?? No, d^-<=4.
# Just let v_i -> 2 leaves -> w_i, where w_i -> v_{i+1}? No, just 3-cycle of v_i's? Wait: d^-(v_i) = 4 already!
# Let v_i -> z_i -> z_{i+1} (a 3-cycle of z_i's, d^- = 2)!
n2 = 6 * k + 4 * k + 2 * k  # 18 + 12 + 6 = 36
def hub(i, a): return 2 * (i % k) + a
def pleaf(i, a, b): return 6 + 4 * (i % k) + 2 * a + b
def xleaf(i, b): return 18 + 4 * (i % k) + b
def vnode(i): return 30 + (i % k)
def znode(i): return 33 + (i % k)
for i in range(k):
    for a in range(2):
        h = hub(i, a)
        arcs2.add((h, hub(i + 1, 0)))
        arcs2.add((h, hub(i + 1, 1)))
        for b in range(2):
            l = pleaf(i, a, b)
            arcs2.add((h, l))
            arcs2.add((l, hub(i, 1 - a)))
    for b in range(4):
        xl = xleaf(i, b)
        arcs2.add((hub(i, 0), xl))
        arcs2.add((xl, vnode(i)))
    arcs2.add((vnode(i), znode(i)))
    arcs2.add((znode(i), znode(i + 1)))
eval_disch_exact(n2, arcs2, "C3[I2]+2p + q=4 extra hub")

# 3. C_3[I_2]+2partner (baseline)
arcs3 = set()
for i in range(k):
    for a in range(2):
        h = hub(i, a)
        arcs3.add((h, hub(i + 1, 0)))
        arcs3.add((h, hub(i + 1, 1)))
        for b in range(2):
            l = pleaf(i, a, b)
            arcs3.add((h, l))
            arcs3.add((l, hub(i, 1 - a)))
eval_disch_exact(18, arcs3, "C3[I2]+2partner")
