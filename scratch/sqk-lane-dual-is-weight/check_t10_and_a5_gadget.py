#!/usr/bin/env python3
from fractions import Fraction
from sqk_exact import out_adj, enumerate_qks, solve_fsqk_exact, is_source_free, dom2, is_qk
from analyze_target3_and_a5 import build_H_plus, check_a5_pruned_exact

# 1. Exact LP on T10^+ and 5-col K_{2,2,2,2,1}^+
T10_arcs = [(0,3),(0,4),(0,7),(0,8),(1,0),(1,4),(1,6),(1,8),(1,9),(2,0),(2,1),(2,4),(2,6),(2,9),(3,1),(3,2),(3,5),(3,9),(4,3),(4,7),(4,8),(4,9),(5,0),(5,1),(5,2),(5,4),(5,8),(6,0),(6,3),(6,4),(6,5),(7,1),(7,2),(7,3),(7,5),(7,6),(8,2),(8,3),(8,6),(8,7),(8,9),(9,0),(9,5),(9,6),(9,7)]
H5_arcs = [(0,4),(0,5),(0,6),(0,7),(1,3),(1,4),(2,0),(2,1),(2,4),(2,5),(2,7),(3,0),(3,7),(4,3),(4,6),(4,7),(4,8),(5,1),(5,3),(6,1),(6,2),(6,3),(6,5),(6,8),(7,1),(7,5),(8,0),(8,1),(8,2),(8,3),(8,5),(8,7)]

for name, m, arcs in [("T10^+", 10, T10_arcs), ("5col_K22221^+", 9, H5_arcs)]:
    n, adj, Q = build_H_plus(m, arcs)
    qks = enumerate_qks(n, adj)
    val_Q, _, w_Q = solve_fsqk_exact(Q, qks)
    val_all, _, _ = solve_fsqk_exact(list(range(n)), qks)
    supp = {q - m: str(w_Q[q]) for q in Q if w_Q[q] > 0}
    print(f"{name}: n={n}, |Q(D)|={len(qks)}, val_FSQK={val_all} ({float(val_all):.5f}), val_Q={val_Q} ({float(val_Q):.5f})")
    print(f"  w*_Q: {supp}")

# Also regular 9-tournament C_9(1,2,3,4)^+ and regular 11-tournament C_11(1..5)^+
for m in [7, 9]:
    arcs = [(i, (i + d) % m) for i in range(m) for d in range(1, (m + 1) // 2)]
    n, adj, Q = build_H_plus(m, arcs)
    qks = enumerate_qks(n, adj)
    val_Q, _, w_Q = solve_fsqk_exact(Q, qks)
    print(f"RegT_{m}^+ (C_{m}(1..{(m-1)//2})^+): |Q(D)|={len(qks)}, val_Q={val_Q} ({float(val_Q):.5f})")

# 2. Test Paley_7^+ + 21 back-arcs gadget for A5-pruned(opt1v)
# Wait: to stop q_{j+1} -> u_j -> q_j from letting Q 2-dominate itself,
# what if we ONLY add back-arcs to u_i from q_{i+1}, q_{i+2}, q_{i+4} via a buffer?
# First test direct 21 back-arcs, and test 7 back-arcs q_{i+1} -> u_i.
for name, ds in [("Paley7+7back(d=1)", [1]), ("Paley7+14back(d=1,2)", [1, 2]), ("Paley7+21back(d=1,2,4)", [1, 2, 4])]:
    arcs = []
    for i in range(7):
        for d in [1, 2, 4]:
            arcs.append((i, (i + d) % 7))
        arcs.append((i, 7 + i))
        for d in ds:
            arcs.append((7 + (i + d) % 7, i))
    adj = out_adj(14, arcs)
    Q = list(range(7, 14))
    w = {q: Fraction(1, 7) for q in Q}
    u_unp, u_pr = check_a5_pruned_exact(14, adj, Q, w)
    qks = enumerate_qks(14, adj)
    val_Q, _, _ = solve_fsqk_exact(Q, qks)
    print(f"{name}: |Q(D)|={len(qks)}, val_Q={val_Q}, A5-unpruned={u_unp}, A5-pruned={u_pr}")
