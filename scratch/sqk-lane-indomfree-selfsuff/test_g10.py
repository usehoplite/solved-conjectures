from analyze_ce import analyze
from check_fh_and_1cov import solve_fh_exact

# G10 (4-colorable):
# 0 -> {1,2,3}
# {1,2,3} is 3-cycle 1->2->3->1
# {4,5,6} -> 0, and 4->5->6->4
# {7,8,9} is 3-cycle 7->8->9->7, and 7->4, 8->5, 9->6
arcs_g10 = [
    (0,1), (0,2), (0,3),
    (1,2), (2,3), (3,1),
    (4,0), (5,0), (6,0),
    (4,5), (5,6), (6,4),
    (7,8), (8,9), (9,7),
    (7,4), (8,5), (9,6),
]

# G10_cobip (co-bipartite: S1={0,1,2,3}, S2={4,5,6,7,8,9}):
# Add remaining arcs inside S2 from B(0) to M(0): 4->{8,9}, 5->{9,7}, 6->{7,8}
arcs_g10_cobip = arcs_g10 + [
    (4,8), (4,9), (5,9), (5,7), (6,7), (6,8),
]

for name, arcs in [("G10_4col", arcs_g10), ("G10_cobip", arcs_g10_cobip)]:
    analyze(name, 10, arcs)
    vf = solve_fh_exact(10, arcs, restrict_1cov=False)
    print(f"  EXACT val_FH(Q_1) = {vf} ({float(vf):.4f})")
