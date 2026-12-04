from fractions import Fraction
import random
from exact_lp import solve_minimax_lp
from test_bipartisan_alpha2 import all_indep_sets_a2, np_set, npp_set, all_qks_a2, bipartisan_set

# 1. Print 2 examples where max-Phi vertex u is NOT in any QK
random.seed(123)
shown = 0
for n in [5, 6]:
    for trial in range(500):
        adj = [0] * n
        adj_non = [0] * n
        p_non = random.uniform(0.1, 0.5)
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        for i, j in pairs:
            if random.random() < p_non and (adj_non[i] & adj_non[j]) == 0:
                adj_non[i] |= (1 << j)
                adj_non[j] |= (1 << i)
        for i in range(n):
            for j in range(i+1, n):
                if (adj_non[i] >> j) & 1:
                    continue
                if random.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        qks = all_qks_a2(n, adj)
        w = [Fraction(1, n)] * n
        def M_mask(u):
            in_u = sum((1 << v) for v in range(n) if (adj[v] >> u) & 1)
            return ((1 << n) - 1) & ~((1 << u) | adj[u] | in_u)
        def w_mask(m):
            return sum(w[v] for v in range(n) if (m >> v) & 1)
        phis = [(w_mask((1 << u) | adj[u]) + Fraction(1, 2) * w_mask(M_mask(u)), u) for u in range(n)]
        mx = max(p for p, _ in phis)
        best_us = [u for p, u in phis if p == mx]
        if not any(any((Q >> u) & 1 for Q in qks) for u in best_us):
            shown += 1
            print(f"=== max-Phi not in any QK #{shown}: n={n}, adj={adj} ===")
            print(f"  best_us={best_us}, max_Phi={mx}")
            for u in best_us:
                print(f"  u={u}: N^+={[v for v in range(n) if (adj[u]>>v)&1]}, M={[v for v in range(n) if (M_mask(u)>>v)&1]}, I(u)={[v for v in range(n) if not ((npp_set(n,adj,1<<u)>>v)&1)]}")
            print(f"  QKs: {[[v for v in range(n) if (Q>>v)&1] for Q in qks]}")
            if shown >= 2:
                break
    if shown >= 2:
        break

# 2. Test a BRAND NEW, SUPER SIMPLE IDEA for alpha <= 2!!
# WAIT A SECOND!!
# Suppose D has alpha(D) <= 2.
# What if we test: "For EVERY alpha<=2 digraph D and EVERY w in Delta(V):
#   Let K_all(D) = union_{Q in Q(D)} Q be the set of vertices that belong to at least one QK of D.
#   WAIT: Is every QK of D[K_all(D)] ALSO a QK of D? NO, not necessarily.
#   Instead: Consider the **Greedy 2-Domination / Tournament Completion**:
#   What if we orient EVERY non-edge {u, v} of D to get a semicomplete digraph T?
#   Specifically, orient {u, v} as u -> v if ... wait: if u -> v in T, a king of T might NOT be a king of D!
#   HOWEVER, what if we ONLY orient non-edges {u, v} where {u, v} is NOT a QK of D?!
#   WAIT A SECOND!! STOP!! FREEZE!!
#   READ WHAT I JUST WROTE!!
#   In an alpha(D) <= 2 digraph D:
#   Suppose you take ANY non-adjacent pair {u, v} in D!
#   EITHER {u, v} IS a QK of D (so we ALREADY have a QK {u, v}!),
#   OR {u, v} is NOT a QK of D (meaning there is some z not in N^{++}[{u, v}])!
#
#   WAIT A SECOND!! Even better:
#   Test on 2,000 random alpha<=2 digraphs (n=4..8) the following:
#   For ANY alpha<=2 digraph D and ANY w in Delta(V), define a **strictly positive** score or check:
#   How many QKs does D have, and what is the structure of the **1-vertex kings** vs **2-vertex QKs**?
#   Specifically, check:
#   (A) If D has NO 1-vertex king, does EVERY maximal IS or EVERY vertex in some simple set work?
#   (B) Does EVERY alpha<=2 digraph have a **Bipartisan-Set QK**? Wait: test on D35 = T32[12 <- C_4] too!
from test_c4_knockout import n35, adj35, w35
p35 = bipartisan_set(n35, adj35)
supp35 = [u for u in range(n35) if p35[u] > 0]
print(f"\nD35 Bipartisan Set support size = {len(supp35)}, C4 in supp? {[x for x in [12,32,33,34] if p35[x] > 0]}")
