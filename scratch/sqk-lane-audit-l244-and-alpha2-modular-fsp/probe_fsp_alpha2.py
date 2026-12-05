import random
from fractions import Fraction

def exact_simplex_max_t(A_rows, cost_row, max_cost):
    """
    Maximize t subject to:
      sum_j x_j = 1, x_j >= 0
      sum_j A_rows[i][j] * x_j >= t   for i = 0..m-1
      sum_j cost_row[j] * x_j <= max_cost  (if max_cost is not None)
    Returns (t_star: Fraction, x_star: list[Fraction]) using exact Fraction Two-Phase Simplex.
    """
    m = len(A_rows)
    k = len(A_rows[0])
    # Variables: x_0..x_{k-1} (>=0), t (>=0, since t=0 is always feasible if any x_j has cost <= max_cost),
    # slacks s_0..s_{m-1} (>=0) for sum A_ij x_j - t - s_i = 0,
    # slack s_c (>=0) for sum cost_j x_j + s_c = max_cost (if max_cost is not None).
    # Plus artificial variables for equality constraints.
    # Actually, simpler:
    # Constraints:
    # (0) sum_j x_j = 1                                         (art a_0)
    # (1..m) sum_j A_ij x_j - t - s_i = 0  => -sum A_ij x_j + t + s_i = 0? No, RHS=0 so s_i can be basic if sign is +1:
    #        Wait: t - sum_j A_ij x_j + s_i = 0 (s_i >= 0). That has +s_i and RHS=0, so s_i IS an immediate basic variable!
    # (m+1) sum_j cost_j x_j + s_c = max_cost (s_c >= 0, RHS = max_cost >= 0) => s_c IS an immediate basic variable!
    # ONLY constraint (0) needs an artificial variable a_0!
    # Even better: pick ANY column j0 with cost_row[j0] <= max_cost, pivot x_{j0} into basis of row 0?
    # No, let's just use standard Phase I + Phase II with 1 artificial variable a_0!

    use_cost = (max_cost is not None)
    num_rows = 1 + m + (1 if use_cost else 0)
    # Columns: x_0..x_{k-1} (0..k-1), t (k), s_0..s_{m-1} (k+1..k+m), [s_c], a_0
    col_t = k
    col_s0 = k + 1
    col_sc = k + 1 + m if use_cost else None
    col_a0 = k + 1 + m + (1 if use_cost else 0)
    num_cols = col_a0 + 1

    # Build tableau: rows 0..num_rows-1, plus objective row at index num_rows
    # Keep entries as Fraction
    F = Fraction
    tab = [[F(0)] * (num_cols + 1) for _ in range(num_rows + 1)]
    basis = [-1] * num_rows

    # Row 0: sum x_j + a_0 = 1
    for j in range(k):
        tab[0][j] = F(1)
    tab[0][col_a0] = F(1)
    tab[0][num_cols] = F(1)
    basis[0] = col_a0

    # Rows 1..m: -sum A_ij x_j + t + s_i = 0
    for i in range(m):
        r = 1 + i
        for j in range(k):
            if A_rows[i][j]:
                tab[r][j] = F(-A_rows[i][j])
        tab[r][col_t] = F(1)
        tab[r][col_s0 + i] = F(1)
        tab[r][num_cols] = F(0)
        basis[r] = col_s0 + i

    # Optional cost row: sum cost_j x_j + s_c = max_cost
    if use_cost:
        r = 1 + m
        for j in range(k):
            tab[r][j] = F(cost_row[j])
        tab[r][col_sc] = F(1)
        tab[r][num_cols] = F(max_cost)
        basis[r] = col_sc

    def pivot(pr, pc):
        pv = tab[pr][pc]
        row_p = tab[pr]
        if pv != 1:
            inv = F(1) / pv
            for c in range(num_cols + 1):
                if row_p[c]:
                    row_p[c] *= inv
        for r in range(num_rows + 1):
            if r == pr:
                continue
            fac = tab[r][pc]
            if fac:
                row_r = tab[r]
                for c in range(num_cols + 1):
                    if row_p[c]:
                        row_r[c] -= fac * row_p[c]
        basis[pr] = pc

    def run_simplex(allowed_cols):
        # Maximize objective whose row is tab[num_rows]: we store reduced costs for MAXIMIZATION as (z - c) = 0,
        # i.e. objective row has -c_j, so negative entry means entering variable improves objective.
        # Bland's rule for guaranteed termination without cycling!
        while True:
            enter = -1
            for c in range(allowed_cols):
                if tab[num_rows][c] < 0:
                    enter = c
                    break
            if enter == -1:
                return True
            # Ratio test (Bland's tie-breaking by smallest basis var index)
            leave = -1
            best_ratio = None
            for r in range(num_rows):
                a = tab[r][enter]
                if a > 0:
                    ratio = tab[r][num_cols] / a
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                        best_ratio = ratio
                        leave = r
            if leave == -1:
                return False # unbounded
            pivot(leave, enter)

    # Phase I: maximize -a_0  (objective row starts with +1 at col_a0, then eliminate basic a_0 using row 0)
    tab[num_rows][col_a0] = F(1)
    for c in range(num_cols + 1):
        tab[num_rows][c] -= tab[0][c]
    run_simplex(num_cols)
    if tab[num_rows][num_cols] < 0:
        return None, None # infeasible
    # If a_0 still in basis at value 0, pivot it out
    for r in range(num_rows):
        if basis[r] == col_a0:
            for c in range(col_a0):
                if tab[r][c] != 0:
                    pivot(r, c)
                    break

    # Phase II: maximize t (so objective row has -1 at col_t, then eliminate basic vars)
    tab[num_rows] = [F(0)] * (num_cols + 1)
    tab[num_rows][col_t] = F(-1)
    for r in range(num_rows):
        bc = basis[r]
        if tab[num_rows][bc] != 0:
            fac = tab[num_rows][bc]
            for c in range(num_cols + 1):
                tab[num_rows][c] -= fac * tab[r][c]
    ok = run_simplex(col_a0)
    assert ok
    x_star = [F(0)] * k
    t_star = F(0)
    for r in range(num_rows):
        bc = basis[r]
        if bc < k:
            x_star[bc] = tab[r][num_cols]
        elif bc == col_t:
            t_star = tab[r][num_cols]
    return t_star, x_star

def all_indep_qks(n, adj):
    out_m = [0] * n
    in_m = [0] * n
    for u in range(n):
        for v in adj[u]:
            out_m[u] |= (1 << v)
            in_m[v] |= (1 << u)
    full = (1 << n) - 1
    qks = []
    def reaches2(mask):
        r1 = mask
        x = mask
        while x:
            b = x & -x
            r1 |= out_m[b.bit_length() - 1]
            x ^= b
        r2 = r1
        x = r1
        while x:
            b = x & -x
            r2 |= out_m[b.bit_length() - 1]
            x ^= b
        return r2 == full, r1
    def dfs(start, mask, forb):
        if mask:
            ok, r1 = reaches2(mask)
            if ok:
                qks.append((mask, r1))
        for u in range(start, n):
            if not ((forb >> u) & 1):
                dfs(u + 1, mask | (1 << u), forb | (1 << u) | out_m[u] | in_m[u])
    dfs(0, 0, 0)
    return qks

def check_fsp(n, adj, kings_only=False):
    qks = all_indep_qks(n, adj)
    if kings_only:
        qks = [(m, r1) for (m, r1) in qks if m.bit_count() == 1]
    if not qks:
        return None
    A_rows = [[1 if ((r1 >> v) & 1) else 0 for (_, r1) in qks] for v in range(n)]
    cost_row = [m.bit_count() for (m, _) in qks]
    t_star, x_star = exact_simplex_max_t(A_rows, cost_row, Fraction(n, 2))
    # Independently verify certificate!
    assert t_star is not None
    assert sum(x_star) == 1
    assert all(x >= 0 for x in x_star)
    assert sum(cost_row[j] * x_star[j] for j in range(len(qks))) <= Fraction(n, 2)
    for v in range(n):
        cov = sum(A_rows[v][j] * x_star[j] for j in range(len(qks)))
        assert cov >= t_star
    return t_star

def max_indep_size(n, adj):
    # exact alpha(D) for n <= 14
    und = [0] * n
    for u in range(n):
        for v in adj[u]:
            und[u] |= (1 << v)
            und[v] |= (1 << u)
    best = 0
    def dfs(start, sz, forb):
        nonlocal best
        if sz > best:
            best = sz
        for u in range(start, n):
            if not ((forb >> u) & 1):
                dfs(u + 1, sz + 1, forb | (1 << u) | und[u])
    dfs(0, 0, 0)
    return best

random.seed(250)

# 1. Semicomplete FSP (kings only, 120 graphs incl sinks, digons, n=2..10)
semi_min = Fraction(1)
semi_cnt = 0
for trial in range(120):
    n = random.randint(2, 10)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            r = random.random()
            if r < 0.35:
                adj[u].add(v)
            elif r < 0.70:
                adj[v].add(u)
            else:
                adj[u].add(v); adj[v].add(u)
    # Force a sink on 1/4 of trials
    if trial % 4 == 0 and n >= 3:
        z = n - 1
        adj[z].clear()
        for u in range(n - 1):
            adj[u].add(z)
    t = check_fsp(n, adj, kings_only=True)
    assert t >= Fraction(1, 2), f"Semicomplete fail: {t}"
    if t < semi_min:
        semi_min = t
    semi_cnt += 1
print(f"[1] Semicomplete (kings-only): {semi_cnt}/120 PASS, min t* = {semi_min}")

# 2. Alpha <= 2 SF digraphs (150 adversarial graphs: random, 2-source-comp, digons, sinks, n=4..11)
def gen_alpha2_sf(n, mode):
    # Start from a graph whose complement is triangle-free (e.g. bipartite complement = 2 cliques + arbitrary arcs, or C5 blowup)
    adj = [set() for _ in range(n)]
    if mode == 0:
        # 2-clique cover (complement is bipartite, so alpha <= 2 ALWAYS!)
        k = random.randint(1, n - 1)
        for grp in [range(0, k), range(k, n)]:
            for u in grp:
                for v in grp:
                    if u < v:
                        r = random.random()
                        if r < 0.4: adj[u].add(v)
                        elif r < 0.8: adj[v].add(u)
                        else: adj[u].add(v); adj[v].add(u)
        # Sparse arcs between groups
        p = random.uniform(0.0, 0.4)
        for u in range(k):
            for v in range(k, n):
                if random.random() < p: adj[u].add(v)
                if random.random() < p: adj[v].add(u)
    elif mode == 1:
        # Complement is a subgraph of C5 blowup (so alpha <= 2 ALWAYS!)
        parts = [i % 5 for i in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                diff = (parts[v] - parts[u]) % 5
                if diff in (0, 2, 3): # non-edge in C5 => MUST have arc in D
                    r = random.random()
                    if r < 0.45: adj[u].add(v)
                    elif r < 0.9: adj[v].add(u)
                    else: adj[u].add(v); adj[v].add(u)
                else:
                    if random.random() < 0.15: adj[u].add(v)
                    if random.random() < 0.15: adj[v].add(u)
    else:
        # Two-source-component non-SC: S1 (semicomplete), S2 (semicomplete), Rest (arcs from S1 U S2)
        # To ensure alpha <= 2, Rest must be semicomplete AND every r in Rest must be adjacent to ALL of S1 or ALL of S2,
        # or simply partition V into two semicomplete sets A, B where A = S1 U Rest1, B = S2 U Rest2 with no arcs from Rest to S1,S2!
        s1 = random.randint(2, max(2, n // 2 - 1))
        s2 = random.randint(2, max(2, n - s1))
        r_cnt = n - s1 - s2
        # Make S1 U Rest semicomplete (with arcs S1 -> Rest only), and S2 semicomplete, and S2 -> Rest
        for grp in [range(0, s1), range(s1, s1 + s2), range(s1 + s2, n)]:
            for u in grp:
                for v in grp:
                    if u < v:
                        r = random.random()
                        if r < 0.45: adj[u].add(v)
                        elif r < 0.9: adj[v].add(u)
                        else: adj[u].add(v); adj[v].add(u)
        for u in range(0, s1):
            for v in range(s1 + s2, n):
                adj[u].add(v)
        for u in range(s1, s1 + s2):
            for v in range(s1 + s2, n):
                if random.random() < 0.5: adj[u].add(v)
    # Ensure source-free
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    if any(len(radj[u]) == 0 for u in range(n)):
        return None
    if max_indep_size(n, adj) > 2:
        return None
    return adj

a2_cnt = 0
a2_min = Fraction(1)
tries = 0
while a2_cnt < 200 and tries < 5000:
    tries += 1
    n = random.randint(4, 11)
    adj = gen_alpha2_sf(n, a2_cnt % 3)
    if adj is None:
        continue
    t = check_fsp(n, adj)
    assert t >= Fraction(1, 2), f"ALPHA<=2 FSP COUNTEREXAMPLE FOUND! n={n}, t={t}, adj={adj}"
    if t < a2_min:
        a2_min = t
    a2_cnt += 1
print(f"[2] Alpha<=2 SF digraphs: {a2_cnt}/200 PASS, min t* = {a2_min}")

# 3. Alpha <= 3 SF digraphs probe (200 random + C3[C3,C3,C3])
# First C3[C3, C3, C3] (n=9, alpha=3)
adj_c3c3 = [set() for _ in range(9)]
for b in range(3):
    for i in range(3):
        adj_c3c3[3*b + i].add(3*b + (i + 1) % 3)
        for j in range(3):
            adj_c3c3[3*b + i].add(3*((b + 1) % 3) + j)
t_c3 = check_fsp(9, adj_c3c3)
print(f"[3a] C3[C3,C3,C3] (n=9, alpha=3): t* = {t_c3}")

a3_cnt = 0
a3_min = Fraction(1)
tries = 0
while a3_cnt < 200 and tries < 3000:
    tries += 1
    n = random.randint(5, 10)
    # 3-clique cover => alpha <= 3
    adj = [set() for _ in range(n)]
    parts = [i % 3 for i in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if parts[u] == parts[v]:
                r = random.random()
                if r < 0.45: adj[u].add(v)
                elif r < 0.9: adj[v].add(u)
                else: adj[u].add(v); adj[v].add(u)
            else:
                if random.random() < 0.15: adj[u].add(v)
                if random.random() < 0.15: adj[v].add(u)
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    if any(len(radj[u]) == 0 for u in range(n)):
        continue
    t = check_fsp(n, adj)
    assert t >= Fraction(1, 2), f"ALPHA<=3 FSP COUNTEREXAMPLE FOUND! n={n}, t={t}, adj={adj}"
    if t < a3_min:
        a3_min = t
    a3_cnt += 1
print(f"[3b] Alpha<=3 SF digraphs: {a3_cnt}/200 PASS, min t* = {a3_min}")
