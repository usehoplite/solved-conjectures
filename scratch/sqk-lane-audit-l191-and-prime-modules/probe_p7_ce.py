from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t

def test_sub(name, nS, adjS, v_sub, H_name, nH, adjH):
    N, adj = substitute(nS, adjS, v_sub, nH, adjH)
    qks = find_qks(N, adj)
    print(f"=== {name}[v{v_sub} <- {H_name}] (N={N}, #QKs={len(qks)}) ===")
    for mode in ["jss", "jss_sym", "joint_sim", "strong_sim", "plain_sim"]:
        t, mu = solve_lp_max_t(N, qks, mode)
        print(f"  {mode:10s}: t* = {t}")
    return N, adj, qks

P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
C3_adj = [{1}, {2}, {0}]

# Trial 596: nS=6, v=2, adjS=[[1, 3, 5], [5], [0, 1], [5], [], [2, 4]]
adj596 = [{1, 3, 5}, {5}, {0, 1}, {5}, set(), {2, 4}]
print("QKs of S596:")
for Q, Np in find_qks(6, adj596):
    print("  Q =", sorted(Q), "N+[Q] =", sorted(Np))
test_sub("S596", 6, adj596, 2, "C3", 3, C3_adj)
test_sub("S596", 6, adj596, 2, "P7", 7, P7_adj)

# Also test T4 + (2 -> z):
# T4 = tournament on {0,1,2,3} where 0->1->2->0, 0->3, 1->3, 2->3? Wait: if 3 is a sink of T4, then T4 has a sink.
# Standard SC T4: 0->1->2->3->0, 0->2, 1->3 (kings are 0,1,2; 3 is NOT a king? Wait: 3->0->1, 3->0->2 so 3 IS a king!).
# In fact, unique SC T4 has score sequence (2,2,1,1): 0->1, 0->2, 1->2, 1->3, 2->3, 3->0, 3->1? No, 1->3 and 3->1 is digon.
# Oriented SC T4: 0->1, 0->2, 1->2, 1->3, 2->3, 3->0 (scores: 0:2, 1:2, 2:1, 3:1). Wait: 3->0->1, 3->0->2 (king); 2->3->0, 2->3 no 2-path to 1! So 2 is NOT a king!
# Add sink z=4 with 2 -> 4! Wait: in T4 + (2 -> 4), 2 is not in any QK of T4, so z=4 has N-(4) = {2} in 0 QKs? Wait: {0, 4} IS a QK!
T4z_adj = [{1, 2}, {2, 3}, {3, 4}, {0}, set()]
print("\nQKs of T4+(2->4):")
for Q, Np in find_qks(5, T4z_adj):
    print("  Q =", sorted(Q), "N+[Q] =", sorted(Np))
test_sub("T4+(2->4)", 5, T4z_adj, 4, "C3", 3, C3_adj)
test_sub("T4+(2->4)", 5, T4z_adj, 4, "P7", 7, P7_adj)
