#!/usr/bin/env python3
"""Exact Fraction analysis of Target 3 hard digraphs and A5-pruned."""

from fractions import Fraction
from sqk_exact import (
    out_adj, enumerate_qks, solve_fsqk_exact,
    build_lane47_21v_c7, dom2, is_qk
)


def build_H_plus(m, arcs):
    full_arcs = list(arcs) + [(u, m + u) for u in range(m)]
    return 2 * m, out_adj(2 * m, full_arcs), list(range(m, 2 * m))


def check_a5_pruned_exact(n, adj, Q, w):
    all_mask = (1 << n) - 1
    Qmask = 0
    for q in Q:
        Qmask |= (1 << q)
    U = [v for v in range(n) if not ((Qmask >> v) & 1)]

    def weight_of(mask):
        return sum(w[q] for q in Q if (mask >> q) & 1)

    def end_prune(F):
        fq = [q for q in Q if (F >> q) & 1]
        fq.sort(key=lambda q: w[q], reverse=True)
        for q in fq:
            cand = F & ~(1 << q)
            if dom2(cand, adj, all_mask) == all_mask:
                F = cand
        return F

    best_unpruned = Fraction(2)
    best_pruned = Fraction(2)
    for u in U:
        sub = all_mask & ~((1 << u) | adj[u])
        qks_sub = enumerate_qks(n, adj, sub)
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
            w_raw = weight_of(F_raw)
            if w_raw < best_unpruned:
                best_unpruned = w_raw
            F_pr = end_prune(F_raw)
            assert is_qk(F_pr, n, adj)
            w_pr = weight_of(F_pr)
            if w_pr < best_pruned:
                best_pruned = w_pr
    return best_unpruned, best_pruned


if __name__ == "__main__":
    T7_arcs = [(0,2),(0,4),(0,6),(1,0),(1,4),(1,5),(2,1),(2,3),(2,6),(3,0),(3,1),(3,5),(4,2),(4,3),(4,5),(5,0),(5,2),(5,6),(6,1),(6,3),(6,4)]
    T8_arcs = [(0,2),(0,3),(0,5),(1,0),(1,4),(1,5),(1,7),(2,1),(2,3),(2,6),(2,7),(3,1),(3,4),(3,5),(3,7),(4,0),(4,2),(4,6),(5,2),(5,4),(5,6),(6,0),(6,1),(6,3),(6,7),(7,0),(7,4),(7,5)]
    T9_arcs = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(1,6),(2,4),(2,6),(2,7),(2,8),(3,2),(3,4),(3,5),(3,7),(4,1),(4,7),(4,8),(5,0),(5,2),(5,4),(5,6),(5,7),(6,0),(6,3),(6,4),(6,8),(7,0),(7,1),(7,6),(7,8),(8,0),(8,1),(8,3),(8,5)]

    for name, m, arcs in [("T7^+", 7, T7_arcs), ("T8^+", 8, T8_arcs), ("T9^+", 9, T9_arcs)]:
        n, adj, Q = build_H_plus(m, arcs)
        qks = enumerate_qks(n, adj)
        val_Q, mu_Q, w_Q = solve_fsqk_exact(Q, qks)
        val_all, _, w_all = solve_fsqk_exact(list(range(n)), qks)
        supp_w = {q - m: str(w_Q[q]) for q in Q if w_Q[q] > 0}
        print(f"{name}: n={n}, |Q(D)|={len(qks)}, val_FSQK={val_all} ({float(val_all):.5f}), val_Q={val_Q} ({float(val_Q):.5f})")
        print(f"   worst w*_Q (indexed by 0..{m-1}): {supp_w}")
        u_unp, u_pr = check_a5_pruned_exact(n, adj, Q, w_Q)
        print(f"   at w*_Q: A5-unpruned={u_unp} ({float(u_unp):.5f}), A5-pruned={u_pr} ({float(u_pr):.5f})")

    n2, adj2, Q2 = build_lane47_21v_c7()
    qks2 = enumerate_qks(n2, adj2)
    val2_Q, _, w2_Q = solve_fsqk_exact(Q2, qks2)
    u_unp, u_pr = check_a5_pruned_exact(n2, adj2, Q2, w2_Q)
    print(f"Lane47 21v C_7: val_Q={val2_Q}, A5-unpruned={u_unp}, A5-pruned={u_pr}")

    sa_graphs = [
        ("G7_indomF_chi5", 7, [(0,1),(0,6),(1,2),(1,5),(2,0),(2,5),(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3),(4,5),(5,3),(5,6),(6,4)]),
        ("G8_indomF_chi5", 8, [(0,2),(0,5),(1,6),(2,1),(2,3),(2,6),(2,7),(3,0),(3,1),(3,6),(4,0),(4,2),(4,3),(4,6),(4,7),(5,4),(6,0),(6,7),(7,1),(7,3),(7,5)]),
        ("G9_indomF_chi5", 9, [(0,1),(0,4),(0,7),(1,2),(1,3),(2,0),(2,3),(2,4),(2,5),(2,6),(3,0),(3,2),(3,5),(3,6),(4,1),(4,3),(4,5),(5,0),(5,2),(5,4),(6,7),(7,8),(8,1),(8,6),(8,7)]),
    ]
    for name, n, arcs in sa_graphs:
        adj = out_adj(n, arcs)
        qks = enumerate_qks(n, adj)
        val_all, _, w_all = solve_fsqk_exact(list(range(n)), qks)
        supp = {v: str(w_all[v]) for v in range(n) if w_all[v] > 0}
        print(f"{name}: n={n}, |Q(D)|={len(qks)}, val_FSQK={val_all}, w*={supp}")
