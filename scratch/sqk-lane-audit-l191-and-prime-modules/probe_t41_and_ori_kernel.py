from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t
from probe_relaxed_hd import is_sc

P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
H_sP7 = [set()] + [{x + 1 for x in s} for s in P7_adj]
H_sC3 = [set(), {2}, {3}, {1}]

# Trial 41: nS=6, v=2, adjS=[[1, 4, 5], [4, 5], [], [0, 5], [2, 3, 5], [2]]
adj41 = [{1, 4, 5}, {4, 5}, set(), {0, 5}, {2, 3, 5}, {2}]
print("QKs of S41:")
for Q, Np in find_qks(6, adj41):
    print("  Q =", sorted(Q), "N+[Q] =", sorted(Np))

N, adj = substitute(6, adj41, 2, 8, H_sP7)
qks = find_qks(N, adj)
print(f"\nS41[v2 <- s+P7] (N={N}, #QKs={len(qks)}):")
for mode in ["jss", "jss_sym", "joint_sim", "strong_sim", "plain_sim"]:
    t, _ = solve_lp_max_t(N, qks, mode)
    print(f"  {mode:10s}: t* = {t}")

# Also test Target 3: Oriented analogue of DMK(P7)!
# In DMK(P7): P7 on 0..6, kernel K = {7..13} with digon i <-> 7+i.
# Oriented analogue 1: Replace each digon i <-> k_i with a directed C3: i -> a_i -> k_i -> i!
# Wait: here K = {k_i} has k_i -> i, so K 1-reaches P7, NOT a_i! Wait: K is an OUT-kernel?
# Let's check: in DMK(H), K is an OUT-kernel (every v in V\K has an in-arc FROM K, i.e., K -> V\K? Wait:
# an out-kernel (kernel in standard digraph theory) is an independent set K such that every v not in K has an arc TO K (in-kernel) or FROM K (out-kernel).
# In Lane 191, DMK(H) has digons v <-> k_v, so K is BOTH an in-kernel and an out-kernel!
# For an ORIENTED digraph to have an out-kernel K (every v not in K has an arc FROM K, i.e. K -> v, so K is a 1-dominating independent set = QK of radius 1!):
# Let's test: P7 on 0..6, K = {7..13} with k_i -> i, and i -> k_{i+1} (or i -> k_j for j in N^+_{P7}(i)!)
# Wait: if k_i -> i AND i -> k_j for j != i, then {k_0..k_6} is independent, and EVERY v in P7 has an arc FROM K (k_v -> v), so K is an out-kernel!
def test_ori_kernel(name, n, adj, K):
    # Verify oriented, SC, K is independent and out-kernel (every v not in K has in-neighbor in K)
    for u in range(n):
        for v in adj[u]:
            assert u not in adj[v], f"{name}: digon {u}<->{v}"
    for u in K:
        for v in K:
            assert v not in adj[u], f"{name}: K not indep"
    for v in range(n):
        if v not in K:
            assert any(v in adj[k] for k in K), f"{name}: {v} not out-dominated by K"
    sc = is_sc(n, adj)
    qks = find_qks(n, adj)
    # Check Strong P: exists disjoint Q1, Q2 with N+[Q1] u N+[Q2] = V
    has_disjoint = False
    has_sp = False
    all_v = set(range(n))
    for i in range(len(qks)):
        Q1, N1 = qks[i]
        for j in range(i + 1, len(qks)):
            Q2, N2 = qks[j]
            if Q1.isdisjoint(Q2):
                has_disjoint = True
                if (N1 | N2) == all_v:
                    has_sp = True
                    break
        if has_sp:
            break
    print(f"{name} (n={n}, SC={sc}, #QKs={len(qks)}): disjoint_pair={has_disjoint}, StrongP={has_sp}")

# Test 1: P7 (0..6) + K (7..13), k_i -> i, and i -> k_j for j in N+_{P7}(i)
adj_ok1 = [set() for _ in range(14)]
for i in range(7):
    for j in P7_adj[i]:
        adj_ok1[i].add(j)
        adj_ok1[i].add(7 + j)
    adj_ok1[7 + i].add(i)
test_ori_kernel("OriK1(P7, i->k_N+)", 14, adj_ok1, set(range(7, 14)))

# Test 2: P7 (0..6) + K (7..13), k_i -> i, and i -> k_{(i+1)%7}
adj_ok2 = [set() for _ in range(14)]
for i in range(7):
    for j in P7_adj[i]:
        adj_ok2[i].add(j)
    adj_ok2[7 + i].add(i)
    adj_ok2[i].add(7 + (i + 1) % 7)
test_ori_kernel("OriK2(P7, i->k_{i+1})", 14, adj_ok2, set(range(7, 14)))

# Test 3: P7 (0..6) + K (7..13), k_i -> i, and i -> k_j for j in N-_{P7}(i)
adj_ok3 = [set() for _ in range(14)]
for i in range(7):
    for j in P7_adj[i]:
        adj_ok3[i].add(j)
    for j in range(7):
        if i in P7_adj[j]:
            adj_ok3[i].add(7 + j)
    adj_ok3[7 + i].add(i)
test_ori_kernel("OriK3(P7, i->k_N-)", 14, adj_ok3, set(range(7, 14)))

# Test 4: P7 (0..6) + K (7..13), k_i -> i, and i -> k_j for ALL j != i!
adj_ok4 = [set() for _ in range(14)]
for i in range(7):
    for j in P7_adj[i]:
        adj_ok4[i].add(j)
    for j in range(7):
        if j != i:
            adj_ok4[i].add(7 + j)
    adj_ok4[7 + i].add(i)
test_ori_kernel("OriK4(P7, i->k_{!=i})", 14, adj_ok4, set(range(7, 14)))
