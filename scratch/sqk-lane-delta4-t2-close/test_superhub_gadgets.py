#!/usr/bin/env python3

def eval_graph(name, n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out[u].add(v)
            inn[v].add(u)
    max_in = max(len(x) for x in inn)
    min_in = min(len(x) for x in inn)
    min_out = min(len(x) for x in out)
    dig = sum(1 for u in range(n) for v in out[u] if u in out[v]) // 2
    if max_in > 4 or min_in < 1 or min_out < 1 or dig > 0:
        return
    best_t1 = -999
    best_lh = -999
    best_arc = -999
    for w in range(n):
        Nw = {w} | out[w]
        Sw = {s for s in range(n) if s not in Nw and inn[s].issubset(Nw)}
        NpS = set()
        for s in Sw: NpS |= out[s]
        a1 = 0 if w in NpS else 1
        m = len(Nw | Sw | NpS) - 2 * (len(Sw) + a1)
        if m > best_t1: best_t1 = m
    for u in range(n):
        for v in out[u]:
            NX = {u, v} | out[u] | out[v]
            SX = {s for s in range(n) if s not in NX and inn[s].issubset(NX)}
            NpS = set()
            for s in SX: NpS |= out[s]
            a = 0 if (u in NpS and v in NpS) else 1
            m = len(NX | SX | NpS) - 2 * (len(SX) + a)
            if m > best_arc: best_arc = m
            if len(out[u]) == 1 and m > best_lh: best_lh = m
    if max(best_t1, best_lh) <= 0 or best_t1 < 0:
        print(f"[{name}] n={n} max_in={max_in} | t1={best_t1} lh={best_lh} t2_arc={best_arc}")

# Family 1: k layers, each layer has r hubs h_{i,0..r-1} and r absorbers a_{i,0..r-1}.
# h_{i,*} -> h_{i+1,*} (c1 arcs), a_{i,*} -> h_{i+1,*} (c2 arcs) with c1 + c2 <= 4.
# h_{i,j} -> m_h leaves -> a_{i,j} (or a_{i, (j+1)%r})
# a_{i,j} -> m_a leaves -> a_{i, (j+1)%r} (with m_h + m_a <= 4!)
for k in [3, 4, 5]:
    for r in [2, 3]:
        for m_h in [1, 2, 3]:
            for m_a in [0, 1, 2, 3]:
                if m_h + m_a > 4:
                    continue
                for a_to_next in [True, False]:
                    for h_to_next_a in [False, True]:
                        # Check in-degrees of h: r from prev h + (r from prev a if a_to_next else 0)
                        if r + (r if a_to_next else 0) > 4:
                            continue
                        H = k * r
                        A = k * r
                        LH = H * m_h
                        LA = A * m_a
                        n = H + A + LH + LA
                        arcs = []
                        for i in range(k):
                            nxt = (i + 1) % k
                            for j in range(r):
                                h = i * r + j
                                a = H + i * r + j
                                for j2 in range(r):
                                    arcs.append((h, nxt * r + j2))
                                    if a_to_next:
                                        arcs.append((a, nxt * r + j2))
                                if not a_to_next:
                                    # a_{i,j} -> h_{i, (j+1)%r} if doesn't exceed d- <= 4
                                    arcs.append((a, i * r + (j + 1) % r))
                                for t in range(m_h):
                                    lf = H + A + (i * r + j) * m_h + t
                                    arcs.append((h, lf))
                                    ta = H + (nxt if h_to_next_a else i) * r + j
                                    arcs.append((lf, ta))
                                for t in range(m_a):
                                    lf = H + A + LH + (i * r + j) * m_a + t
                                    arcs.append((a, lf))
                                    ta = H + i * r + (j + 1) % r
                                    arcs.append((lf, ta))
                        eval_graph(f"F1(k={k},r={r},mh={m_h},ma={m_a},an={a_to_next},hna={h_to_next_a})", n, arcs)

# Family 2: C_k[I_2] where each hub h has m_h leaves going to partner p, AND partner p has d^-(p) <= 4
# Wait: try C_k[I_3] with 1 leaf per hub + extra absorber? No, d^-=3 leaves 1 slot.
# Try: 2-cycle of layers with 2 hubs + 2 absorbers where absorbers point to BOTH next hubs AND same-layer hubs?
# Let's also test C_k[I_2] + 2partner WITH extra hubs of d^-=4 that have m_1 = -2!
# Wait: how can ANY vertex v in C_k[I_2]+2partner have m_1(v) = -2?
# Add a 3rd leaf to h_{i,0} going to a new vertex? No, that increases d+(h_{i,0}) by 1 AND increases |S(prev)| by 1 -> net 0!
# WAIT A SECOND! If h_{i,0} has 3 leaves (2 to partner h_{i,1}, 1 to h_{i+1,0}?? No, d^-(h_{i+1,0})=4 already!)
# What if h_{i,0} has 2 core out-arcs (to layer i+1) + 2 leaves to partner h_{i,1}, AND h_{i,1} has 2 core out-arcs + 2 leaves to h_{i,0}
# AND we replace ONE core arc with 3 leaves? Wait: test random/exhaustive small modifications of C_3[I_2]+2partner!
print("Done Family 1.")
