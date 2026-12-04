from fractions import Fraction
import random
from itertools import combinations

def all_qks(n, adj):
    """Return list of all quasi-kernels (as bitmasks) of digraph (n, adj)."""
    # adj[u] = bitmask of out-neighbors of u
    # n2[u] = bitmask of {u} U N+(u) U N++(u)
    n2 = [0] * n
    for u in range(n):
        m = (1 << u) | adj[u]
        out = adj[u]
        while out:
            lsb = out & -out
            v = lsb.bit_length() - 1
            m |= adj[v]
            out ^= lsb
        n2[u] = m
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    full = (1 << n) - 1
    qks = []

    def dfs(u, cur, dom, forbidden):
        if dom == full:
            qks.append(cur)
            return
        if u == n:
            return
        # Prune: can remaining vertices cover full \ dom?
        rem_cov = dom
        for v in range(u, n):
            if not ((forbidden >> v) & 1):
                rem_cov |= n2[v]
        if rem_cov != full:
            return
        # Try including u if not forbidden
        if not ((forbidden >> u) & 1):
            dfs(u + 1, cur | (1 << u), dom | n2[u], forbidden | undir[u] | (1 << u))
        dfs(u + 1, cur, dom, forbidden)

    dfs(0, 0, 0, 0)
    return qks, n2

def induced_qks(n, adj, mask):
    """Return list of QKs (as bitmasks in original vertex indices) of D[mask]."""
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    if k == 0:
        return [0]
    idx = {v: i for i, v in enumerate(verts)}
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        out = adj[u] & mask
        while out:
            lsb = out & -out
            v = lsb.bit_length() - 1
            sub_adj[i] |= (1 << idx[v])
            out ^= lsb
    sub_qks, _ = all_qks(k, sub_adj)
    res = []
    for sq in sub_qks:
        m = 0
        for i in range(k):
            if (sq >> i) & 1:
                m |= (1 << verts[i])
        res.append(m)
    return res

def all_nonempty_is(n, adj, mask):
    """All nonempty independent sets inside mask."""
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    undir = [0] * k
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if i != j and (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                undir[i] |= (1 << j)
    res = []
    def dfs(i, cur, forb):
        if i == k:
            if cur:
                m = 0
                for j in range(k):
                    if (cur >> j) & 1:
                        m |= (1 << verts[j])
                res.append(m)
            return
        if not ((forb >> i) & 1):
            dfs(i + 1, cur | (1 << i), forb | undir[i] | (1 << i))
        dfs(i + 1, cur, forb)
    dfs(0, 0, 0)
    return res

def exact_lp_game_value(payoffs):
    """
    Given m x k matrix payoffs (rows = vertices of Q, cols = candidate QKs F),
    each entry 0 or 1 (whether q in F).
    Compute max_{w in Delta(m)} min_j sum_i w_i payoffs[i][j] using exact Fraction simplex / vertex enum for small m.
    For small m (<= 8), exact simplex with Fraction is fast!
    """
    m = len(payoffs)
    k = len(payoffs[0])
    # Maximize v s.t. sum_i w_i A_{i,j} >= v (for all j), sum_i w_i = 1, w_i >= 0.
    # Equivalent to: minimize sum_i y_i s.t. A^T y >= 1, y >= 0, then val = 1 / sum y_i (if val > 0).
    # Wait: if some column is all zeros, val = 0!
    for j in range(k):
        if all(payoffs[i][j] == 0 for i in range(m)):
            return Fraction(0), None
    # Dual: minimize t = sum x_j? No, primal is min_x max_i (A x)_i s.t. sum x_j = 1, x >= 0.
    # Let's use exact two-phase simplex on:
    # min sum_{i=0}^{m-1} y_i s.t. sum_i A_{i,j} y_i - s_j = 1 (j=0..k-1), y_i >= 0, s_j >= 0.
    # Wait: k can be large, m is small! Better: dual problem has only m+1 constraints:
    # max sum_{j=0}^{k-1} x_j s.t. sum_j A_{i,j} x_j <= 1 (i=0..m-1), x_j >= 0!
    # Then opt = 1 / max_sum_x, and dual multipliers on the m constraints give w!
    # Let's run standard exact Fraction simplex on the m-constraint LP!
    # Deduplicate columns first:
    cols = []
    seen = set()
    for j in range(k):
        col = tuple(payoffs[i][j] for i in range(m))
        if col not in seen:
            seen.add(col)
            cols.append(col)
    k = len(cols)
    # Variables: x_0..x_{k-1}, slacks s_0..s_{m-1}.
    # Tableau: m rows + 1 objective row; k + m + 1 columns (last col = RHS).
    # Initial basis: slacks k..k+m-1.
    T = []
    for i in range(m):
        row = [Fraction(cols[j][i]) for j in range(k)] + [Fraction(1 if t == i else 0) for t in range(m)] + [Fraction(1)]
        T.append(row)
    # Objective: maximize sum x_j -> row: -1 for x_j, 0 for slacks, 0 RHS
    obj = [Fraction(-1) for _ in range(k)] + [Fraction(0) for _ in range(m)] + [Fraction(0)]
    T.append(obj)
    basis = list(range(k, k + m))

    # Bland's rule for exact termination
    while True:
        # Find entering variable with negative reduced cost
        enter = -1
        for c in range(k + m):
            if T[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        # Find leaving variable
        leave = -1
        best_ratio = None
        for r in range(m):
            a = T[r][enter]
            if a > 0:
                ratio = T[r][-1] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            raise RuntimeError("Unbounded LP")
        # Pivot (leave, enter)
        piv = T[leave][enter]
        T[leave] = [v / piv for v in T[leave]]
        for r in range(m + 1):
            if r != leave and T[r][enter] != 0:
                f = T[r][enter]
                T[r] = [T[r][c] - f * T[leave][c] for c in range(k + m + 1)]
        basis[leave] = enter

    max_sum_x = T[m][-1]
    val = Fraction(1) / max_sum_x
    # Dual variables y_i are in T[m][k + i], sum y_i = max_sum_x, so w_i = y_i / max_sum_x
    w = [T[m][k + i] / max_sum_x for i in range(m)]
    return val, w

def a5_pruned_candidates(n, adj, Q_mask):
    """
    Return the set of all QKs F of D obtainable by A5-pruned(opt-IS):
    F is a QK of D, F subseteq L_S(Q') for some nonempty IS S subseteq V\Q and some Q' in Q(D - N^+[S]).
    """
    full = (1 << n) - 1
    V_minus_Q = full ^ Q_mask
    in_adj = [0] * n
    for u in range(n):
        out = adj[u]
        while out:
            lsb = out & -out
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            out ^= lsb

    all_D_qks, n2 = all_qks(n, adj)
    all_D_qks_set = set(all_D_qks)
    IS_list = all_nonempty_is(n, adj, V_minus_Q)

    lifted = set()
    for S in IS_list:
        closed_out = S
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            closed_out |= adj[u]
            tmp ^= lsb
        H_mask = full ^ closed_out
        qprimes = induced_qks(n, adj, H_mask)
        for Qp in qprimes:
            # S \ N^+(Qp)
            out_Qp = 0
            tmp = Qp
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                out_Qp |= adj[u]
                tmp ^= lsb
            L = Qp | (S & ~out_Qp)
            lifted.add(L)

    # Now all QKs F subseteq L for some L in lifted
    # Optimization: just check which F in all_D_qks are subset of some L in lifted!
    cands = []
    for F in all_D_qks:
        for L in lifted:
            if (F & L) == F:
                cands.append(F)
                break
    return cands, all_D_qks

def test_a5_pruned_exact(n, adj, Q_mask, name=""):
    Q_verts = [v for v in range(n) if (Q_mask >> v) & 1]
    cands, all_D_qks = a5_pruned_candidates(n, adj, Q_mask)
    payoffs = [[1 if ((F >> q) & 1) else 0 for F in cands] for q in Q_verts]
    val, w = exact_lp_game_value(payoffs)
    # Also uniform weight
    unif = min(Fraction(sum((F >> q) & 1 for q in Q_verts), len(Q_verts)) for F in cands)
    if name:
        print(f"{name}: n={n}, |Q|={len(Q_verts)}, |cands|={len(cands)}/{len(all_D_qks)}, unif={unif}, opt-w val={val}, w={w}")
    return val, w, unif

# 1. Verify G6_A5 (digon)
# U = {0,1,2} complete digon K3*, Q = {3,4,5}, i -> i+3, and back-arcs q_j -> i for j != i
adj_g6 = [0] * 6
for i in range(3):
    for j in range(3):
        if i != j:
            adj_g6[i] |= (1 << j)
    adj_g6[i] |= (1 << (i + 3))
    for j in range(3):
        if j != i:
            adj_g6[j + 3] |= (1 << i)
test_a5_pruned_exact(6, adj_g6, (1<<3)|(1<<4)|(1<<5), "G6_A5 (digon)")

# 2. Test C3^+ with back-arcs and C5(1,2)^+ with back-arcs (oriented!)
def make_H_plus(m, out_H, back_arcs):
    # U = 0..m-1, Q = m..2m-1, i -> m+i
    n = 2 * m
    adj = [0] * n
    for i in range(m):
        adj[i] = out_H[i] | (1 << (m + i))
    for q_idx, u in back_arcs:
        adj[m + q_idx] |= (1 << u)
    return n, adj, sum(1 << (m + i) for i in range(m))

# C5(1,2)^+ with all forward-corresponding back-arcs q_j -> i when i -> j
out_c5 = [0] * 5
back_c5 = []
for i in range(5):
    for d in (1, 2):
        j = (i + d) % 5
        out_c5[i] |= (1 << j)
        back_c5.append((j, i))
n, adj, Qm = make_H_plus(5, out_c5, back_c5)
test_a5_pruned_exact(n, adj, Qm, "C5(1,2)^+ (full back)")

# 3. Random oriented source-free digraphs with NON-UNIFORM opt-w A5-pruned(opt-IS) check!
rng = random.Random(42)
best_val = Fraction(0)
best_info = None
for trial in range(400):
    n = rng.randint(6, 10)
    q_sz = rng.randint(3, min(6, n - 3))
    u_sz = n - q_sz
    # oriented: no digons, Q = u_sz..n-1 is independent, source-free
    adj = [0] * n
    p_uu = rng.choice([0.3, 0.5, 0.8, 1.0])
    p_uq = rng.choice([0.2, 0.4, 0.6])
    p_qu = rng.choice([0.0, 0.2, 0.4, 0.7])
    for i in range(u_sz):
        for j in range(i + 1, u_sz):
            if rng.random() < p_uu:
                if rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
    for q in range(u_sz, n):
        # ensure at least one in-neighbor in U
        u0 = rng.randrange(u_sz)
        adj[u0] |= (1 << q)
        for u in range(u_sz):
            if u == u0:
                continue
            r = rng.random()
            if r < p_uq:
                adj[u] |= (1 << q)
            elif r < p_uq + p_qu:
                adj[q] |= (1 << u)
    # ensure U is source-free
    ok = True
    for u in range(u_sz):
        has_in = any((adj[x] >> u) & 1 for x in range(n))
        if not has_in:
            # add an oriented in-arc from another u' or q
            cands_in = [x for x in range(n) if x != u and not ((adj[u] >> x) & 1)]
            if not cands_in:
                ok = False
                break
            x = rng.choice(cands_in)
            adj[x] |= (1 << u)
    if not ok:
        continue
    Q_mask = sum(1 << q for q in range(u_sz, n))
    val, w, unif = test_a5_pruned_exact(n, adj, Q_mask)
    if val > best_val:
        best_val = val
        best_info = (n, q_sz, adj, Q_mask, val, w, unif)
        print(f"New best oriented A5-pruned(opt-IS) opt-w: val={val} (unif={unif}) at n={n}, |Q|={q_sz}, w={w}")
        if val > Fraction(1, 2):
            print("!!! COUNTEREXAMPLE FOUND !!!", adj)
            break

print("Done random probe. Best opt-w:", best_val)
