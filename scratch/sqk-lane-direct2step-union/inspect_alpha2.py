from fractions import Fraction
import random
from exact_lp import solve_minimax_lp

def all_indep_sets_a2(n, adj):
    res = []
    for i in range(n):
        res.append(1 << i)
        for j in range(i+1, n):
            if not (((adj[i] >> j) & 1) or ((adj[j] >> i) & 1)):
                res.append((1 << i) | (1 << j))
    return res

def np_set(n, adj, S):
    res = S
    tmp = S
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        res |= adj[u]
        tmp ^= lsb
    return res

def npp_set(n, adj, S):
    r1 = np_set(n, adj, S)
    res = r1
    tmp = r1 & ~S
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        res |= adj[u]
        tmp ^= lsb
    return res

def all_qks_a2(n, adj):
    all_m = (1 << n) - 1
    return [S for S in all_indep_sets_a2(n, adj) if npp_set(n, adj, S) == all_m]

# Test a very interesting idea!
# Suppose D has alpha(D) <= 2.
# What if we pick a 1-vertex king or 2-vertex QK via:
#   "Semicomplete Quotient / Maximal-Out-Neighborhood Ascent on V"
# Wait: FIRST, let's check what happens on D = C_4, and on the 14/2000 examples where max_IS is NOT a QK!
random.seed(42)
printed = 0
for n in [5, 6]:
    for trial in range(1000):
        adj = [0] * n
        adj_non = [0] * n
        p_non = random.uniform(0.1, 0.5)
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        for i, j in pairs:
            if random.random() < p_non:
                if (adj_non[i] & adj_non[j]) == 0:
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
        qks = set(all_qks_a2(n, adj))
        best_s = None
        best_key = (-1, -1)
        for S in all_indep_sets_a2(n, adj):
            cov = np_set(n, adj, S)
            key = (cov.bit_count(), S.bit_count())
            if key > best_key:
                best_key = key
                best_s = S
        if best_s not in qks and printed < 3:
            printed += 1
            all_m = (1 << n) - 1
            uncov = all_m & ~npp_set(n, adj, best_s)
            print(f"\nExample {printed}: n={n}, adj={adj}")
            print(f"  best_s={[v for v in range(n) if (best_s>>v)&1]}, |N^+[best_s]|={best_key[0]}/{n}")
            print(f"  uncovered by N^{{++}}[best_s]: {[v for v in range(n) if (uncov>>v)&1]}")
            for q in sorted(qks):
                qv = [v for v in range(n) if (q>>v)&1]
                print(f"  QK {qv}: |N^+[Q]|={np_set(n, adj, q).bit_count()}/{n}")

# NOW TEST A HUGE IDEA FOR PROVING PLAIN WLQK >= 1/2 FOR ALL alpha(D) <= 2!!
# Consider the following algorithm / theorem candidate:
#   Given ANY alpha(D) <= 2 digraph D and ANY w in Delta(V):
#   Define a tournament/semicomplete-like relation or check:
#   1) "Max-Q_CL1 vs Direct-2Step-2": Wait, we know ALL QKs have size <= 2!
#   2) What about: Pick u in V maximizing w(N^+[u]).
#      If {u} is a QK, output {u}.
#      Wait: what if {u} is NOT a QK AND w(N^+[u]) < 1/2 (like C_3 U C_3)?
#   3) WAIT A SECOND!! What about the **Semicomplete-Extension / 2-Coloring** or **Partition into 2 Semicomplete Sets**?
#      No, alpha(D) <= 2 does NOT mean V can be partitioned into 2 cliques (e.g., C_5 complement = C_5 has chi(Gbar) = 3)!
#      WAIT A SECOND!! CHECK D = C_5 (complement is C_5, so alpha(D) = 2)!!
#      In D = C_5 (oriented 5-cycle 0->1->2->3->4->0):
#      alpha(C_5) = 2! Every pair {i, i+2} is a QK, and N^+[{i, i+2}] = {i, i+1, i+2, i+3} has size 4/5!
#      What about the Blowup of C_5?! Or arbitrary orientation of K_n minus a triangle-free graph?!
#   4) WAIT A SECOND!! Test THIS candidate:
#      Suppose we take ANY digraph D with alpha(D) <= 2 and weight w in Delta(V).
#      Does there ALWAYS exist a vertex u in V such that:
#         EITHER u is a 1-vertex QK with w(N^+[u]) >= 1/2,
#         OR there is v in M(u) such that {u, v} is a QK with w(N^+[{u, v}]) >= 1/2?
#      (That's trivially equivalent to Plain WLQK >= 1/2.)
#      NOW: HOW ABOUT **INDUCTION ON |V| BY DELETING A VERTEX**?
#      NO, what about **CL1**? Failed on D35!
#      WHAT ABOUT **2-VERTEX DIRECT-2STEP**? On alpha<=2, EVERY 2-vertex QK {u, v} has N^{++}[{u, v}] = V!
#
#   5) WAIT A SECOND!! TEST THIS CONCRETE, SIMPLE PROOF IDEA!!
#      Let K_1(D) be the set of 1-vertex kings of D, and let K_2(D) be the set of 2-vertex QKs of D.
#      Pick ANY vertex u in V(D) such that:
#         w(N^+[u]) + w(M(u)) / 2 >= 1/2   (we PROVED such a u ALWAYS exists!)
#      Wait: what if we instead pick a **KING OF D**? (D might have NO 1-vertex king, like C_4 or C_3 U C_3!)
#      WAIT: On C_3 U C_3, there are NO 1-vertex kings, and EVERY pair {a, b} (one from each C_3) is a QK!
#
#   6) HOLD EVERYTHING!! TEST **B_frac_2 / Bipartisan Set on V with M(u) tie-break** OR
#      **Greedy / Potential Ascent on (Q(D) vs I(D))**!!
#      Specifically, test:
#      For EVERY alpha(D) <= 2 digraph D, consider the **undirected non-edge graph** H = (V, E_non)
#      (where uv in E_non iff u, v are non-adjacent in D). Since alpha(D) <= 2, H is **triangle-free**!
#      Now let's test the **TRUE MINIMUM** of Plain WLQK over alpha(D) <= 2 on ALL n=5 (and random n=6..10)!
