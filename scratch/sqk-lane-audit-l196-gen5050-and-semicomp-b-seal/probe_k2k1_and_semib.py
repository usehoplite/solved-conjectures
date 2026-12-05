from fractions import Fraction
import random

# Exact simplex / minimax LP solver using Fraction (for small instances)
# Wait: let's write a clean exact 2-phase simplex in Fraction for checking exact minimax t*!
def exact_max_min_cov(rows):
    """
    Given m rows (each a list of n Fractions, representing a_ij),
    find max t s.t. exists mu >= 0, sum mu_i = 1, sum_i mu_i a_ij >= t for all j.
    Equivalently: minimize s = -t? Easier: shift all a_ij by +C so all > 0,
    then maximize 1 / (sum y_i) s.t. A^T y >= 1, y >= 0, i.e., minimize sum y_i s.t. A^T y >= 1, y >= 0!
    """
    m = len(rows)
    n = len(rows[0])
    # Shift so all entries >= 1
    min_val = min(min(r) for r in rows)
    shift = Fraction(1) - min_val if min_val < 1 else Fraction(0)
    # Dual: maximize sum_{j=0}^{n-1} u_j s.t. sum_j a'_ij u_j <= 1 for i=0..m-1, u_j >= 0!
    # Standard form with slack s_0..s_{m-1} >= 0, RHS = 1 >= 0 => Phase 1 NOT NEEDED!!
    # Tableau: m rows, (n + m + 1) cols; last col is RHS.
    # Objective row (row m): maximize sum u_j => minimize -sum u_j (reduced costs -1 for u_j, 0 for slacks)
    T = []
    for i in range(m):
        row = [rows[i][j] + shift for j in range(n)] + [Fraction(1 if i == k else 0) for k in range(m)] + [Fraction(1)]
        T.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    T.append(obj)
    basis = [n + i for i in range(m)]
    cols = n + m
    while True:
        # Bland's rule: first col with negative reduced cost
        enter = -1
        for j in range(cols):
            if T[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            if T[i][enter] > 0:
                ratio = T[i][cols] / T[i][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1, "Unbounded LP"
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for i in range(m + 1):
            if i != leave and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [T[i][j] - f * T[leave][j] for j in range(cols + 1)]
        basis[leave] = enter
    opt_sum_u = T[m][cols]
    t_star = Fraction(1) / opt_sum_u - shift
    return t_star

# 1. Verify W7_K2K1_15_31 exact t* = 15/31
w7_adj = [
    {4, 6},          # 0 (w=9)
    {2, 3},          # 1 (w=5)
    {3, 4, 5},       # 2 (w=7)
    {0, 5, 6},       # 3 (w=3)
    {1, 3, 5, 6},    # 4 (w=4)
    {0, 1},          # 5 (w=1)
    {1, 2, 5},       # 6 (w=2)
]
w7_w = [Fraction(x) for x in [9, 5, 7, 3, 4, 1, 2]]
rows_w7 = []
for u in range(7):
    cov = {u} | w7_adj[u]
    rows_w7.append([Fraction(1 if j in cov else 0) for j in range(7)])
t_w7 = exact_max_min_cov(rows_w7)
print(f"W7_K2K1_15_31 (singletons only, only non-edges are (0,1),(0,2)): exact t* = {t_w7}")

# 2. Now embed W7 into a real source-free alpha<=2 digraph D with B = {0,1,2} by adding z1 (and maybe z2)!
# Wait: try minimal 1-vertex extension D8 = W7 + {7} where 7 = z is in U(0) cap U(1) cap U(2)!
# For 7 in U(0) cap U(1) cap U(2):
#   NO vertex in N^+[0] U N^+[1] U N^+[2] can beat 7!
#   Check N^+[0] U N^+[1] U N^+[2] = {0,4,6} U {1,2,3} U {2,3,4,5} = ALL OF {0,1,2,3,4,5,6}!!
#   WHOA!! STOP!!
#   In W7_K2K1_15_31, N^+[0] U N^+[1] U N^+[2] = {0,1,2,3,4,5,6} = ALL OF P!!
#   So NO vertex in P can beat z!
#   Wait: if z is in U(0) cap U(1) cap U(2), then z's in-neighbor y MUST be OUTSIDE P (so |V| >= 9)!
#   AND what about z1 in U(0) cap U(1) ONLY?
#   N^+[0] U N^+[1] = {0,1,2,3,4,6} (only 5 is outside!).
#   So ONLY 5 (w=1) can beat z1!
#   Let's check ALL possible 8-vertex extensions W7 + {z1} where 5 -> z1 and z1 is in U(0) cap U(1)
#   (and check U(0) cap U(2): N^+[0] U N^+[2] = {0,2,3,4,5,6}, only 1 is outside, and 1->2->... wait 1->z2 would make 1 not beat z2? No, 1 CAN beat z2!).
#   Let's check: in ANY real source-free alpha<=2 digraph D containing W7 with B={0,1,2} and z1 in U(0) cap U(1):
#   Suppose z1 is a king in V\P (with z1 != v*, i.e. q(z1)=0).
#   What is the MINIMUM over all valid alpha<=2 adjacencies of z1 to W7 (with no arc from {0,1,2,3,4,6} to z1)
#   of max_{Q in {{z1}} U {{z1,x}: x not adj z1}} w(N^+_P[Q])?
X1 = {0, 1, 2, 3, 4, 6}
min_best_cov = Fraction(100)
best_N0 = None
for mask in range(1 << 7):
    # mask = set of vertices in W7 that are NON-ADJACENT to z1
    N0 = [v for v in range(7) if (mask >> v) & 1]
    # alpha <= 2 => N0 must be a clique (semicomplete) in W7!
    # In W7, non-edges are (0,1) and (0,2)
    if 0 in N0 and (1 in N0 or 2 in N0):
        continue
    # Every v in X1 \ N0 MUST be beaten by z1 (since X1 cannot beat z1!)
    cov_z1 = set(X1) - set(N0)
    best = sum(w7_w[v] for v in cov_z1)
    for x in N0:
        cov_zx = cov_z1 | {x} | w7_adj[x]
        val = sum(w7_w[v] for v in cov_zx)
        if val > best:
            best = val
    if best < min_best_cov:
        min_best_cov = best
        best_N0 = N0
print(f"On W7_K2K1_15_31, ANY z1 in U(0) cap U(1) guarantees max w(N^+_P[{{z1}} or {{z1,x}}]) >= {min_best_cov}/31 (worst N0={best_N0}) > 15.5/31!")

# 3. WAIT A SECOND! What about GENERAL weighted digraphs (P, w) with K_2 + K_1 forbidden star {(0,1),(0,2)} (1->2)?
# Let's test random + adversarial weighted K_2+K_1 digraphs (n=4..9) to see if adding z1 in U(0) cap U(1)
# AND z2 in U(0) cap U(2) ALWAYS beats W/2!
# Wait: we can test the EXACT worst-case over ALL valid cliques N0_1 (for z1) and N0_2 (for z2)!
print("\n=== Testing general K_2+K_1 (P,w) with z1 in U(0) cap U(1) and z2 in U(0) cap U(2) ===")
random.seed(123)

def check_k2k1_with_z1_z2(n, adj, w_vec):
    # Check if every allowed IS in P (all singletons, all non-edges except (0,1),(0,2)) has w(N^+[I]) < W/2
    W = sum(w_vec)
    # Check singletons
    for u in range(n):
        cov = {u} | adj[u]
        if 2 * sum(w_vec[v] for v in cov) >= W:
            return "singleton_ok"
    # Check allowed non-edges
    for u in range(n):
        for v in range(u+1, n):
            if v in adj[u] or u in adj[v]: continue
            if (u == 0 and v in (1, 2)): continue
            cov = {u, v} | adj[u] | adj[v]
            if 2 * sum(w_vec[x] for x in cov) >= W:
                return "pair_ok"
    # Now EVERY allowed IS in P has < W/2!
    # Check worst-case z1 in U(0) cap U(1): X1 = N^+[0] U N^+[1]
    X1 = {0, 1} | adj[0] | adj[1]
    X2 = {0, 2} | adj[0] | adj[2]
    def worst_z(X):
        # Find a clique N0 in P (since alpha <= 2) minimizing max_{x in N0 U {None}} w((X \ N0) U N^+[x])
        # Enumerate cliques N0 subseteq X
        X_list = sorted(X)
        best_min = W + 1
        def dfs(idx, clique):
            nonlocal best_min
            cov0 = X - set(clique)
            val = sum(w_vec[v] for v in cov0)
            for x in clique:
                c = cov0 | {x} | adj[x]
                vx = sum(w_vec[v] for v in c)
                if vx > val: val = vx
            if val < best_min:
                best_min = val
            if 2 * best_min < W:
                return
            for i in range(idx, len(X_list)):
                u = X_list[i]
                if all((u in adj[c] or c in adj[u]) for c in clique):
                    dfs(i + 1, clique + [u])
        dfs(0, [])
        return best_min
    m1 = worst_z(X1)
    m2 = worst_z(X2)
    return (m1, m2, W)

res = check_k2k1_with_z1_z2(7, w7_adj, [9,5,7,3,4,1,2])
print(f"W7_K2K1_15_31 check_k2k1_with_z1_z2: m1={res[0]}, m2={res[1]}, W={res[2]} (W/2={res[2]/2})")

# Now search for ANY K_2+K_1 digraph (n=5..8) with w(N^+[I]) < W/2 for all allowed I in P,
# AND BOTH m1 < W/2 and m2 < W/2!
found_both_fail = 0
found_abstract_fail = 0
for n in range(5, 9):
    for trial in range(4000):
        adj = [set() for _ in range(n)]
        adj[1].add(2)
        # Tournament minus (0,1), (0,2)
        for i in range(n):
            for j in range(i+1, n):
                if i == 0 and j in (1, 2): continue
                if i == 1 and j == 2: continue
                if random.random() < 0.5: adj[i].add(j)
                else: adj[j].add(i)
        # Quick check: does LP minimax of singletons < 1/2?
        # Use simple random weights or multiplicative weights to find hard weights!
        # Fast MWU for 40 steps:
        w = [1.0]*n
        ok_fail = False
        for step in range(50):
            tot = sum(w)
            # find max singleton
            best_u = max(range(n), key=lambda u: w[u] + sum(w[v] for v in adj[u]))
            cov = {best_u} | adj[best_u]
            val = sum(w[v] for v in cov)
            if val < 0.499 * tot:
                ok_fail = True
                break
            for v in range(n):
                if v not in cov:
                    w[v] *= 1.35
        if ok_fail:
            wi = [max(1, int(round(x * 100 / max(w)))) for x in w]
            r = check_k2k1_with_z1_z2(n, adj, wi)
            if isinstance(r, tuple):
                found_abstract_fail += 1
                m1, m2, W = r
                if 2 * m1 < W and 2 * m2 < W:
                    found_both_fail += 1
                    if found_both_fail <= 3:
                        print(f"  [BOTH m1,m2 < W/2] n={n}: m1={m1}, m2={m2}, W={W}, wi={wi}")
print(f"K_2+K_1 search (n=5..8): abstract_fails={found_abstract_fail}, BOTH_m1_m2_fail={found_both_fail}")
