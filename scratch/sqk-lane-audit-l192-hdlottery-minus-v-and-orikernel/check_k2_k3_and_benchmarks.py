import random
from fractions import Fraction
from test_3copy_ce import enum_qks, exact_hdl_minus_v

# 1. Test |K|=2: does EVERY oriented source-free |K|=2 digraph have, for each i in {0, 1},
#    a QK Q* such that either (i in Q* and (1-i) not in Q*) OR (Q* cap K == empty and i in N+(Q*))?
random.seed(42)
k2_tested = 0
k2_fail = 0
for it in range(3000):
    n = 5 + (it % 5)
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add_e(u, v): out[u].add(v); inn[v].add(u)
    for v in range(2, n): add_e(random.randrange(2), v)
    ok = True
    for u in range(2):
        cands = [v for v in range(2, n) if v not in out[u]]
        if not cands: ok = False; break
        add_e(random.choice(cands), u)
    if not ok: continue
    for u in range(2):
        for v in range(2, n):
            if v in out[u] or u in out[v]: continue
            if random.random() < 0.4:
                if random.randrange(2): add_e(u, v)
                else: add_e(v, u)
    for u in range(2, n):
        for v in range(u + 1, n):
            if random.random() < 0.5:
                if random.randrange(2): add_e(u, v)
                else: add_e(v, u)
    if any(len(inn[u]) == 0 for u in range(n)): continue
    adj = [(u, v) for u in range(n) for v in out[u]]
    qks, _, _ = enum_qks(n, adj)
    k2_tested += 1
    for i in (0, 1):
        j = 1 - i
        good = any(
            (i in Q and j not in Q) or (i not in Q and j not in Q and (Q & inn[i]))
            for Q in qks
        )
        if not good:
            k2_fail += 1
            print(f"|K|=2 HDLottery_{{-{i}}} 2-QK witness FAIL! n={n}, adj={adj}")
            break
    if k2_fail: break
print(f"|K|=2 2-QK HDLottery_{{-k_i}} check: tested={k2_tested}, fail={k2_fail}")

# 2. Inspect the |K|=3 n=10 no_disj_from_K example from probe_k2_k3.cpp
adj_k3 = [(0,5), (0,7), (1,6), (1,9), (2,3), (2,4), (2,8), (3,1), (3,6), (3,8), (3,9),
          (4,1), (4,6), (4,9), (5,3), (6,5), (6,7), (7,2), (7,3), (7,4), (8,5), (8,6),
          (9,0), (9,5), (9,6), (9,7)]
qks_k3, out_k3, inn_k3 = enum_qks(10, adj_k3)
disj_from_K = [Q for Q in qks_k3 if not (Q & {0,1,2})]
disj_pairs = [(Q1, Q2) for i, Q1 in enumerate(qks_k3) for Q2 in qks_k3[i+1:] if not (Q1 & Q2)]
print(f"|K|=3 n=10 example: |qks|={len(qks_k3)}, disj_from_K={len(disj_from_K)}, disj_pairs={len(disj_pairs)}")
if disj_pairs:
    Q1, Q2 = disj_pairs[0]
    print(f"  Sample disjoint pair: Q1={sorted(Q1)}, Q2={sorted(Q2)}")
    print(f"  Q1 cap K = {sorted(Q1 & {0,1,2})}, Q2 cap K = {sorted(Q2 & {0,1,2})}")

# 3. Check HDLottery_{-v} on D4, T4+(2->z), DMK(P7)
# D4: 0->1->2->0, 0->3->1
D4 = [(0,1),(1,2),(2,0),(0,3),(3,1)]
print("D4 HDLottery_{-v}:", [exact_hdl_minus_v(4, D4, v)[0] for v in range(4)])

# T4+(2->z): T4 = 0->1->2->0, 0->3, 1->3, 2->3? Wait: in T4, 3 is a sink? No, T4 is SC!
# SC T4: 0->1->2->3->0, 0->2, 1->3 (kings 0,1,2; non-king 3? Wait: 3->0->1, 3->0->2, so 3 IS a king!
# Wait: T4 with 3 kings {0,1,2} and non-king 3: 0->1->2->0, 0->3, 1->3, 3->2!
# Let's check: 3->2->0, misses 1! And 0->3, 1->3, 2->0->3. Attach sink z=4 with 2->4!)
T4z = [(0,1),(1,2),(2,0),(0,3),(1,3),(3,2),(2,4)]
print("T4+(2->z) HDLottery_{-v}:", [exact_hdl_minus_v(5, T4z, v)[0] for v in range(5)])
