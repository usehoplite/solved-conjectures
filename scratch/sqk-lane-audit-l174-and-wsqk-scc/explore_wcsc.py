from fractions import Fraction
import itertools, random

def exact_lp_wcsc(n, adj):
    """
    Exact simplex to test if there exists mu in Delta(T(H)) with Pr[v in T] <= 1/2 for all v.
    Equivalently: minimize t s.t. sum_T x_T = 1, x_T >= 0, sum_{T ni v} x_T <= t for all v.
    Returns (min_t, mu_dict_or_None, dual_w_or_None).
    """
    # Find sources B0
    indeg = [0]*n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    B0 = {v for v in range(n) if indeg[v] == 0}
    target = set(range(n)) - B0

    # Enumerate all independent sets T that 2-reach target
    adj_mask = [0]*n
    for u in range(n):
        for v in adj[u]:
            adj_mask[u] |= (1 << v)
    target_mask = 0
    for v in target:
        target_mask |= (1 << v)

    # Precompute 2-reach of each vertex
    reach2 = [0]*n
    for u in range(n):
        r1 = (1 << u) | adj_mask[u]
        r2 = r1
        for v in adj[u]:
            r2 |= adj_mask[v]
        reach2[u] = r2

    # Enumerate minimal valid T (by inclusion) - actually any valid T, minimal suffices
    valid_T = []
    for mask in range(1 << n):
        # check independent
        ok = True
        r = 0
        for u in range(n):
            if (mask >> u) & 1:
                if adj_mask[u] & mask:
                    ok = False
                    break
                r |= reach2[u]
        if ok and (r & target_mask) == target_mask:
            valid_T.append(mask)

    if not valid_T:
        return Fraction(1), None, None

    # Keep only inclusion-minimal valid_T
    valid_T.sort(key=lambda m: m.bit_count())
    min_T = []
    for m in valid_T:
        if not any((m & prev) == prev for prev in min_T):
            min_T.append(m)

    if 0 in min_T:
        return Fraction(0), {0: Fraction(1)}, None

    # Dual LP (equivalently primal):
    # Maximize sum_v w_v * ... wait:
    # Primal: min t s.t. sum_j A_{i,j} x_j - t <= 0 (i=0..n-1), sum_j x_j = 1, x_j >= 0.
    # Let's solve standard simplex on:
    # Dual: max y_0 s.t. sum_i A_{i,j} w_i >= y_0 for all j, sum_i w_i = 1, w_i >= 0.
    # Actually even simpler: maximize sum_{i=0}^{n-1} w_i s.t. sum_i A_{i,j} w_i <= 1 for all j, w_i >= 0?
    # Wait: if min_j w(T_j) / w(V) = opt, then maximizing w(V) s.t. w(T_j) >= 1 is not bounded.
    # Instead: minimize sum_i w_i s.t. sum_i A_{i,j} w_i >= 1 for all j, w_i >= 0!
    # Then opt_w = min (w(V) / min_j w(T_j)) = 1 / t*!
    # Wait: t* = max_{w >= 0, sum w = 1} min_j w(T_j) = 1 / (min_{w >= 0, w(T_j) >= 1} sum w_i)!
    # Let's verify: if t* > 1/2, then min_{w >= 0, w(T_j) >= 1} sum w_i < 2!
    # Dual of (min 1^T w s.t. A^T w >= 1, w >= 0) is:
    # (max 1^T z s.t. A z <= 1, z >= 0)!
    # Wait: THIS IS SUPER CLEAN!
    # Solve: max sum_j z_j s.t. sum_j A_{i,j} z_j <= 1 (for each vertex i), z_j >= 0!
    # Then z_j >= 0 is feasible at z = 0 (NO Phase I needed!!), bounded (since each T_j != empty),
    # and opt = 1 / t*!
    # WCSC holds iff opt >= 2 (i.e. t* = 1/opt <= 1/2)!
    # And the simplex tableau gives BOTH the primal z (giving mu = z / opt) AND the dual w (giving the exact counterexample weights if opt < 2)!

    m = len(min_T)
    # Tableau: n constraints, m variables + n slacks
    # Rows 0..n-1: A z + s = 1
    # Row n: objective -sum z_j = 0 (we want to maximize sum z_j, so reduced costs start at -1)
    T = [[Fraction(0)] * (m + n + 1) for _ in range(n + 1)]
    for i in range(n):
        for j, mask in enumerate(min_T):
            if (mask >> i) & 1:
                T[i][j] = Fraction(1)
        T[i][m + i] = Fraction(1)
        T[i][m + n] = Fraction(1)
    for j in range(m):
        T[n][j] = Fraction(-1)

    basis = [m + i for i in range(n)]
    while True:
        # Bland's rule: first col with negative reduced cost
        enter = -1
        for col in range(m + n):
            if T[n][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        # Leaving row
        leave = -1
        min_ratio = None
        for r in range(n):
            if T[r][enter] > 0:
                ratio = T[r][m + n] / T[r][enter]
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[r] < basis[leave]):
                    min_ratio = ratio
                    leave = r
        if leave == -1:
            raise RuntimeError("Unbounded")
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(n + 1):
            if r != leave and T[r][enter] != 0:
                f = T[r][enter]
                T[r] = [T[r][c] - f * T[leave][c] for c in range(m + n + 1)]
        basis[leave] = enter

    opt = T[n][m + n]
    t_star = Fraction(1, 1) / opt
    # Primal mu
    z = [Fraction(0)] * m
    for r in range(n):
        if basis[r] < m:
            z[basis[r]] = T[r][m + n]
    mu = {min_T[j]: z[j] / opt for j in range(m) if z[j] > 0}
    # Dual w
    w = [T[n][m + i] for i in range(n)]
    return t_star, mu, w

# Test 1: Exhaustive n = 2, 3, 4 (all digraphs including digons, sinks, sources)
for n in [2, 3]:
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
    worst = Fraction(0)
    worst_g = None
    cnt = 0
    for bits in range(1 << len(arcs)):
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(arcs):
            if (bits >> idx) & 1:
                adj[u].append(v)
        t, mu, w = exact_lp_wcsc(n, adj)
        cnt += 1
        if t > worst:
            worst = t
            worst_g = (adj, w)
    print(f"n={n}: tested {cnt} digraphs, worst t* = {worst}")
    if worst > Fraction(1, 2):
        print("  COUNTEREXAMPLE:", worst_g)

# Test 2: All oriented graphs on n = 4 (3^6 = 729)
n = 4
pairs = [(u, v) for u in range(n) for v in range(u+1, n)]
worst = Fraction(0)
worst_g = None
for choice in itertools.product([0, 1, 2], repeat=len(pairs)):
    adj = [[] for _ in range(n)]
    for (u, v), c in zip(pairs, choice):
        if c == 1: adj[u].append(v)
        elif c == 2: adj[v].append(u)
    t, mu, w = exact_lp_wcsc(n, adj)
    if t > worst:
        worst = t
        worst_g = (adj, w)
print(f"n=4 oriented: tested 729 digraphs, worst t* = {worst}")
if worst > Fraction(1, 2):
    print("  COUNTEREXAMPLE:", worst_g)

# Test 3: Random digraphs (oriented + digons + DAGs) on n = 4..8
rng = random.Random(42)
for n in [4, 5, 6, 7]:
    worst = Fraction(0)
    worst_g = None
    trials = 500 if n <= 6 else 150
    for trial in range(trials):
        adj = [[] for _ in range(n)]
        p = rng.choice([0.2, 0.35, 0.5, 0.7])
        dag_mode = (trial % 4 == 0)
        for u in range(n):
            for v in range(n):
                if u == v: continue
                if dag_mode and u > v: continue
                if rng.random() < p:
                    adj[u].append(v)
        t, mu, w = exact_lp_wcsc(n, adj)
        if t > worst:
            worst = t
            worst_g = (adj, w)
    print(f"n={n} random ({trials} trials): worst t* = {worst}")
    if worst > Fraction(1, 2):
        print("  COUNTEREXAMPLE:", worst_g)
