from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t
from probe_relaxed_hd import is_sc

P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]

# Inspect OriK2 Strong P pair
adj_ok2 = [set() for _ in range(14)]
for i in range(7):
    for j in P7_adj[i]:
        adj_ok2[i].add(j)
    adj_ok2[7 + i].add(i)
    adj_ok2[i].add(7 + (i + 1) % 7)

qks = find_qks(14, adj_ok2)
all_v = set(range(14))
for i in range(len(qks)):
    Q1, N1 = qks[i]
    for j in range(i + 1, len(qks)):
        Q2, N2 = qks[j]
        if Q1.isdisjoint(Q2) and (N1 | N2) == all_v:
            print("OriK2 Strong P pair:", sorted(Q1), "and", sorted(Q2))
            break
    else:
        continue
    break

# Now test 3-cycle gadget: P7 on 0..6, B on 7..13, K on 14..20:
# k_i -> i, i -> b_i -> k_i, and k_{(i-1)%7} -> b_i (so K is out-kernel, D^(2)[K] = C7, and k_i -> i doesn't reach b_j!)
# Wait: let's check if {0..6} u {7..13} u {14..20} (21 vertices) is too big for Python bt, so let's check a smaller version or C++!
# Actually, why did OriK2 have a Strong P pair? Look at the output first!
