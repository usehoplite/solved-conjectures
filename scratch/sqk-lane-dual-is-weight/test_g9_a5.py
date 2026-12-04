#!/usr/bin/env python3
from fractions import Fraction
from sqk_exact import out_adj, enumerate_qks, solve_fsqk_exact, is_source_free, dom2, is_qk


def check_a5_per_pivot(n, adj, Q, w):
    all_mask = (1 << n) - 1
    Qmask = 0
    for q in Q:
        Qmask |= (1 << q)
    U = [v for v in range(n) if not ((Qmask >> v) & 1)]

    def weight_of(mask):
        return sum(w[q] for q in Q if (mask >> q) & 1)

    def best_sub_qk(F):
        fq = [q for q in Q if (F >> q) & 1]
        base = F & ~Qmask
        best = weight_of(F)
        k = len(fq)
        for m in range(1 << k):
            cand = base
            cw = Fraction(0)
            for i in range(k):
                if (m >> i) & 1:
                    cand |= (1 << fq[i])
                    cw += w[fq[i]]
            if cw < best and dom2(cand, adj, all_mask) == all_mask:
                best = cw
        return best

    res = {}
    for u in U:
        sub = all_mask & ~((1 << u) | adj[u])
        qks_sub = enumerate_qks(n, adj, sub)
        best_u = Fraction(2)
        for qp in qks_sub:
            out_qp = 0
            m = qp
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                out_qp |= adj[v]
                m ^= lsb
            F_raw = qp | (0 if ((out_qp >> u) & 1) else (1 << u))
            assert is_qk(F_raw, n, adj)
            bu = best_sub_qk(F_raw)
            if bu < best_u:
                best_u = bu
        res[u] = best_u
    return res


# G9: U={0,1,2} (K_3^<->), Q={3,4,5}, R={6,7,8}
arcs = []
for i in range(3):
    for j in range(3):
        if i != j:
            arcs.append((i, j))
            arcs.append((i, 6 + j))
    arcs.append((i, 3 + i))
    arcs.append((6 + i, i))
adj = out_adj(9, arcs)
Q = [3, 4, 5]
w = {3: Fraction(1, 3), 4: Fraction(1, 3), 5: Fraction(1, 3)}
res = check_a5_per_pivot(9, adj, Q, w)
print("G9 (n=9, sf=", is_source_free(9, adj), ") per-pivot A5-pruned:", {u: str(v) for u, v in res.items()})
qks = enumerate_qks(9, adj)
val_Q, _, _ = solve_fsqk_exact(Q, qks)
print("G9 val_Q =", val_Q, "|Q(D)| =", len(qks))

# What if we add r_j -> q_j? Then H_{r_0} = {u_1,u_2,q_1,q_2,r_1,r_2} still has u_1.
# What if we add r_j -> r_k (for all k != j) AND r_j -> u_j?
arcs2 = list(arcs)
for i in range(3):
    for j in range(3):
        if i != j:
            arcs2.append((6 + i, 6 + j))
adj2 = out_adj(9, arcs2)
res2 = check_a5_per_pivot(9, adj2, Q, w)
print("G9+R_clique per-pivot A5-pruned:", {u: str(v) for u, v in res2.items()})
