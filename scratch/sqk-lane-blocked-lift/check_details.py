from fractions import Fraction
import random
from probe_both import all_qks, induced_qks, all_nonempty_is
from test_pruned_lemma1 import test_pruned_lemma1, n2_set, out_set
from test_extensions_b3 import local_in_kings

# 1. Check why n=5 printed 2 in dissect_gap7.py (meaning strict repair F_rep wasn't a QK, or no Lemma-1 S worked?)
rng = random.Random(1)
found_n5_fail = 0
max_n5_any = Fraction(0)
for _ in range(2000):
    adj = [0]*5
    for i in range(3):
        for j in range(i+1, 3):
            if rng.random() < 0.8:
                if rng.random() < 0.5: adj[i] |= (1<<j)
                else: adj[j] |= (1<<i)
    adj[0] |= (1<<3); adj[1] |= (1<<4)
    for q in [3, 4]:
        for u in range(3):
            if not ((adj[u]>>q)&1) and rng.random() < 0.4:
                adj[q] |= (1<<u)
    ok = True
    for u in range(3):
        if not any((adj[x]>>u)&1 for x in range(5)):
            cands_in = [x for x in range(5) if x != u and not ((adj[u]>>x)&1)]
            if not cands_in: ok = False; break
            adj[rng.choice(cands_in)] |= (1<<u)
    if not ok: continue
    bs, bp, ba = test_pruned_lemma1(5, adj, (1<<3)|(1<<4), {3: Fraction(1,2), 4: Fraction(1,2)})
    if bp == Fraction(2):
        found_n5_fail += 1
        if found_n5_fail == 1:
            print("n=5 strict repair non-QK example:", adj, "bs,bp,ba =", (bs, bp, ba))
    if ba > max_n5_any:
        max_n5_any = ba
print(f"n=5 (2000 random): strict-non-QK count={found_n5_fail}, max_any={max_n5_any}")

# 2. Construct explicit 0-local-in-king (K(D)=empty) digraphs where Theorem 1.2A (Blocker-Avoidance Lift)
#    proves val_FSQK(D; Q) < 1/2!
# Construction: Take C_3 (0->1->2->0) + outer ring A=(3,4,5) with 3->0, 4->1, 5->2 (so 3 blocks 0, 4 blocks 1, 5 blocks 2),
# AND 3->4->5->3 (or 5->4->3->5) so each blocker 3,4,5 has an in-neighbor outside N++[i] U {blocker}!
# Plus Q = {6,7,8} with 0->6, 1->7, 2->8!
# Check:
#   N++[0] = {0, 1, 2, 6, 7} -> 3 is NOT in N++[0], so 3 in B(0)! Thus 0 is NOT a local-in-king!
#   N++[3] = {3, 4, 0, 5, 1, 6} -> wait, 5->3 so 5 IS in N++[3], making 3 a local-in-king!
#   To make 3 NOT a local-in-king too: make A a 4-cycle or add a second ring / make A={3,4,5,6} or 6->3!
# Let's build a 9-vertex oriented digraph with K(D)=empty (ZERO local-in-kings) where Theorem 1.2A succeeds!
# Take two disjoint C_4's? Wait: in C_4 (0->1->2->3->0), N++[0]={0,1,2}, 3->0 is NOT in N++[0]!
# So EVERY vertex of C_4 is BLOCKED (K(C_4) = empty)!!
# Wait: on C_4^+ (U = C_4 = {0,1,2,3}, Q = {4,5,6,7} with i -> 4+i), EVERY vertex of U is blocked (3 blocks 0, etc.),
# AND Q has no out-arcs, so K(C_4^+) = EMPTY!!
# Check Theorem 1.2A on C_4^+!
# U = {0,1,2,3}, any Lemma-1 IS S subseteq U of size 2 (say S = {0, 2}, since U is bipartite!):
# N++[S] = {0,1,2,3,4,5,6,7} = V(D)!! So B(S) = empty (jointly unblocked)!
# What about C_5(1)^+ (directed 5-cycle 0->1->2->3->4->0 + Q = {5,6,7,8,9}, i -> 5+i)?
# In C_5(1): N++[0] = {0, 1, 2}, so 4 blocks 0 -> K(C_5(1)^+) = EMPTY!!
# Take S = {0, 2} (IS of size 2, w'(N^+_U[S]) = 4/5 > 1/2):
# N++[{0, 2}] = {0, 1, 2, 3, 4, 5, 6, 7, 8} -> 4 IS in N++[{0,2}] (2->3->4)! So B({0,2}) = empty!
# What about C_7(1)^+ (directed 7-cycle + Q = {7..13})?
# S = {0, 2, 4} -> N++[S] = {0..6} U {7..12} -> B(S) = empty!
# What about a graph where B(S) != empty AND K(D) = empty, yet Theorem 1.2A's T avoids B(S)?!
# Take T_core = C_4 = {0,1,2,3}, plus a 4-cycle B_ring = {4,5,6,7} with 4->5->6->7->4 and 4->0, 5->1, 6->2, 7->3,
# and Q = {8,9,10,11} with 0->8, 1->9, 2->10, 3->11!
# Wait: for S = {0, 2}, N++[S] = {0,1,2,3,8,9,10,11}, H2 = {4,5,6,7}, B(S) = {4, 6} != empty!!
# And T = {7, 5} (wait: 7->4 and 5->6! Is {5, 7} an IS in H2 \ B(S)? YES!! 5 and 7 are non-adjacent in C_4!)
# So T = {5, 7} 1-dominates B(S) = {4, 6} in H2 \ B(S)!!
# And K(D) = EMPTY!!
n = 12
adj = [0] * 12
for i in range(4):
    adj[i] |= (1 << ((i + 1) % 4)) | (1 << (8 + i))
    adj[4 + i] |= (1 << (4 + (i + 1) % 4)) | (1 << i)
K, in_adj = local_in_kings(n, adj)
print(f"\n12v 0-local-in-king witness (C4_core + C4_blockers + Q4): K(D) = {K} (EMPTY!)")
S = (1 << 0) | (1 << 2)
N2S = n2_set(n, adj, S)
B_S = (in_adj[0] | in_adj[2]) & ~N2S
H2 = ((1 << n) - 1) ^ N2S
T = (1 << 5) | (1 << 7)
print(f"  S={{0,2}}, B(S)={[v for v in range(n) if (B_S>>v)&1]}, H2={[v for v in range(n) if (H2>>v)&1]}, T={[v for v in range(n) if (T>>v)&1]}")
assert (T & out_set(n, adj, T)) == 0
assert (T & B_S) == 0
assert (B_S & ~out_set(n, adj, T)) == 0
H2_sub = H2 & ~(T | (out_set(n, adj, T) & H2))
Qpp = induced_qks(n, adj, H2_sub)[0]
Qp = Qpp | (T & ~out_set(n, adj, Qpp))
F = S | Qp
assert (F & out_set(n, adj, F)) == 0 and n2_set(n, adj, F) == ((1 << n) - 1)
print(f"  Theorem 1.2A lift F = {[v for v in range(n) if (F>>v)&1]} (valid QK! Q-weight = 0/4 < 1/2!)")

# 3. Test weighted tournament 2-king lift property on 2000 random weighted tournaments (m=5..9):
#    Does there ALWAYS exist u in T and a 2-king x of T[N^-(u)] with w'(N^+_T[x]) > 1/2?
rng2 = random.Random(555)
t_fails = 0
for trial in range(1000):
    m = rng2.randint(5, 9)
    adj_t = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if rng2.random() < 0.5: adj_t[i] |= (1 << j)
            else: adj_t[j] |= (1 << i)
    # make source-free
    for i in range(m):
        if not any((adj_t[j] >> i) & 1 for j in range(m)):
            j = (i + 1) % m
            adj_t[i] &= ~(1 << j); adj_t[j] |= (1 << i)
    # random weights
    ws = [rng2.randint(0, 10) for _ in range(m)]
    if sum(ws) == 0: ws[0] = 1
    tot = sum(ws)
    ok = False
    for u in range(m):
        in_u = [x for x in range(m) if (adj_t[x] >> u) & 1]
        in_mask = sum(1 << x for x in in_u)
        # Find 2-kings of T[in_mask]
        for x in in_u:
            # 2-reach of x inside in_mask
            o = adj_t[x] & in_mask
            r = (1 << x) | o
            for y in in_u:
                if (o >> y) & 1:
                    r |= (adj_t[y] & in_mask)
            if r == in_mask:
                # x is a 2-king of T[N^-(u)]! Check w'(N^+_T[x]) > tot/2
                cov = sum(ws[v] for v in range(m) if v == x or ((adj_t[x] >> v) & 1))
                if 2 * cov > tot:
                    ok = True
                    break
        if ok: break
    if not ok:
        t_fails += 1
print(f"\nWeighted tournament 2-king lift check (1000 random m=5..9): {t_fails} failures!")
