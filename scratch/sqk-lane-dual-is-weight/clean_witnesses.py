#!/usr/bin/env python3
from fractions import Fraction
from itertools import combinations
from sqk_exact import out_adj, in_adj, is_source_free, is_indep, enumerate_qks, solve_fsqk_exact, dom2, is_qk


def max_is_val(n, adj, qks):
    best_val = Fraction(0)
    best_Q = None
    best_w = None
    for r in range(1, n + 1):
        for comb in combinations(range(n), r):
            mask = 0
            for v in comb:
                mask |= (1 << v)
            if not is_indep(mask, adj):
                continue
            val, _, w = solve_fsqk_exact(list(comb), qks)
            if val > best_val:
                best_val = val
                best_Q = comb
                best_w = w
    return best_val, best_Q, best_w


G9_arcs = [(0,1),(1,2),(1,5),(1,8),(2,5),(2,6),(2,7),(3,0),(3,6),(4,0),(4,1),(4,2),(4,7),(5,4),(5,8),(6,1),(6,4),(6,5),(7,5),(8,3)]
G10_arcs = [(0,2),(0,4),(0,6),(0,9),(1,0),(1,2),(1,3),(1,4),(1,7),(1,9),(2,3),(3,0),(3,5),(3,7),(4,3),(4,6),(4,7),(4,9),(5,0),(5,4),(6,8),(7,0),(7,5),(7,9),(8,1),(9,2),(9,5),(9,6)]

for name, n, arcs in [("G9_tight", 9, G9_arcs), ("G10_tight", 10, G10_arcs)]:
    adj = out_adj(n, arcs)
    qks = enumerate_qks(n, adj)
    bv, bQ, bw = max_is_val(n, adj, qks)
    print(f"{name}: max_IS val = {bv}, Q = {bQ}, w* = { {k: str(v) for k, v in bw.items() if v > 0} }")

# Check our 6-vertex A5-pruned(opt-IS) counterexample
G6_a5_arcs = [(0,1),(0,2),(0,4),(1,0),(1,2),(1,5),(2,0),(2,1),(2,3),(3,1),(3,2),(4,2),(5,0),(5,1)]
adj6 = out_adj(6, G6_a5_arcs)
qks6 = enumerate_qks(6, adj6)
val6_all, _, _ = solve_fsqk_exact(list(range(6)), qks6)
val6_Q, _, _ = solve_fsqk_exact([3, 4, 5], qks6)
print(f"G6_A5: n=6, sf={is_source_free(6, adj6)}, |Q(D)|={len(qks6)}, val_FSQK={val6_all}, val_Q={val6_Q}")

# Check if G6_A5 also refutes A1a, A1b, A2, A3-peel, A4a, A4c?
# Wait: A4c starts from L_Q(Q') = Q (since Q={3,4,5} has no arcs inside and 3->1,2; 4->2; 5->0,1 so Q dominates U!)
# Wait: in G6_A5, A1a, A1b, A2, A3-peel all start with some S subseteq U={0,1,2} (which is a clique -> S={u}),
# and then lift L_{u}(Q') + end-prune!
# SO G6_A5 AUTOMATICALLY REFUTES ALL OF A1a, A1b, A2, A3-peel(1v), A3-peel(IS), AND A5-pruned(opt-IS) AT ONCE!!
print("Notice: In G6_A5, U={0,1,2} is K_3^<->, so EVERY CL-based algorithm (A1a, A1b, A2, A3-peel, A5-pruned) gets 2/3!")
