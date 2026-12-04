#!/usr/bin/env python3
from fractions import Fraction

def build_digraph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out[u].add(v)
            inn[v].add(u)
    return n, out, inn

def eval_t1(n, out, inn, w):
    Nw = {w} | out[w]
    Sw = {s for s in range(n) if s not in Nw and inn[s].issubset(Nw)}
    NpS = set()
    for s in Sw:
        NpS |= out[s]
    Tw = NpS - Nw - Sw
    a1 = 0 if w in NpS else 1
    U = Nw | Sw | Tw
    margin = len(U) - 2 * (len(Sw) + a1)
    assert len(Sw) - len(out[w]) - len(Tw) - 2 * (1 - a1) == -(margin + 1)
    return margin, Sw, Tw, a1

def eval_arc(n, out, inn, u, v):
    NX = {u, v} | out[u] | out[v]
    SX = {s for s in range(n) if s not in NX and inn[s].issubset(NX)}
    NpS = set()
    for s in SX:
        NpS |= out[s]
    U = NX | SX | NpS
    a = 0 if (u in NpS and v in NpS) else 1
    return len(U) - 2 * (len(SX) + a)

def check_phi_loc(name, n, out, inn):
    S_sets, T_sets, a1s, margins = [], [], [], []
    for w in range(n):
        m, Sw, Tw, a1 = eval_t1(n, out, inn, w)
        S_sets.append(Sw)
        T_sets.append(Tw)
        a1s.append(a1)
        margins.append(m)

    A = [set() for _ in range(n)]
    for w in range(n):
        for u in S_sets[w]:
            A[u].add(w)

    lhs = sum(len(S_sets[w]) - len(out[w]) - len(T_sets[w]) for w in range(n))
    phi_vals = []
    for v in range(n):
        term1 = sum(Fraction(len(A[p]), len(out[p])) for p in inn[v])
        union_A = set()
        for p in inn[v]:
            union_A |= A[p]
        T_inv = union_A - ({v} | inn[v])
        actual_T_inv = {w for w in range(n) if v in T_sets[w]}
        assert T_inv == actual_T_inv, f"Mismatch at v={v}: {T_inv} vs {actual_T_inv}"
        assert (a1s[v] == 0) == (v in union_A)
        phi = term1 - len(inn[v]) - len(T_inv)
        phi_vals.append(phi)

    rhs = sum(phi_vals)
    assert lhs == rhs, f"Identity failed: {lhs} != {rhs}"

    lh_margins = []
    for u in range(n):
        if len(out[u]) == 1:
            v = next(iter(out[u]))
            lh_margins.append((u, v, eval_arc(n, out, inn, u, v)))

    best_t1 = max(margins)
    best_lh = max((m for _, _, m in lh_margins), default=-999)
    max_phi_adj = max(phi_vals[v] - 2 * (1 - a1s[v]) for v in range(n))
    pos_v = [(v, phi_vals[v] - 2 * (1 - a1s[v]), len(inn[v]), len(out[v]), margins[v])
             for v in range(n) if phi_vals[v] - 2 * (1 - a1s[v]) > 0]
    print(f"[{name}] n={n}, max_in={max(len(x) for x in inn)}, best_t1={best_t1}, best_lh={best_lh}, "
          f"sum_phi={rhs}, max(phi-2(1-a1))={max_phi_adj}, #pos_v={len(pos_v)}")
    if pos_v:
        print("  sample pos_v (v, phi_adj, d-, d+, m1):", pos_v[:4])

def ck_i2_2p(k):
    H = 2 * k
    arcs = []
    for i in range(k):
        nxt = (i + 1) % k
        for a in range(2):
            for b in range(2):
                arcs.append((2*i+a, 2*nxt+b))
    for i in range(k):
        for a in range(2):
            h = 2*i+a
            p = 2*i+(1-a)
            for t in range(2):
                lf = H + 2*h + t
                arcs.append((h, lf))
                arcs.append((lf, p))
    return build_digraph(6*k, arcs)

def ck_i2_backleaves(k, m=2):
    H = 2 * k
    arcs = []
    for i in range(k):
        nxt = (i + 1) % k
        for a in range(2):
            for b in range(2):
                arcs.append((2*i+a, 2*nxt+b))
    for i in range(k):
        prev = (i - 1) % k
        for a in range(2):
            h = 2*i+a
            for t in range(m):
                lf = H + m*h + t
                arcs.append((h, lf))
                arcs.append((lf, 2*prev + a))
    return build_digraph(H + H*m, arcs)

def ck_i2_2backleaves(k, m=2):
    H = 2 * k
    arcs = []
    for i in range(k):
        nxt = (i + 1) % k
        for a in range(2):
            for b in range(2):
                arcs.append((2*i+a, 2*nxt+b))
    for i in range(k):
        t2 = (i - 2) % k
        for a in range(2):
            h = 2*i+a
            for t in range(m):
                lf = H + m*h + t
                arcs.append((h, lf))
                arcs.append((lf, 2*t2 + a))
    return build_digraph(H + H*m, arcs)

for k in [3, 4, 5]:
    check_phi_loc(f"C_{k}[I_2]+2partner", *ck_i2_2p(k))
for k in [3, 4, 5]:
    check_phi_loc(f"C_{k}[I_2]+2back", *ck_i2_backleaves(k, 2))
for k in [4, 5]:
    check_phi_loc(f"C_{k}[I_2]+2back2", *ck_i2_2backleaves(k, 2))
