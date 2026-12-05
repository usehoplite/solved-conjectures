import random
from fractions import Fraction

def solve_lp_exact(c, A_ub, b_ub):
    """
    Maximize c^T x subject to A_ub x <= b_ub, x >= 0.
    Uses exact Fraction two-phase simplex (Bland's rule).
    Returns (status, opt_val, x) where status in ('optimal', 'infeasible', 'unbounded').
    """
    m = len(A_ub)
    n = len(c)
    # Build Phase 1 / Phase 2 tableau
    # Standard form: A x + s = b, x >= 0, s >= 0.
    # For rows with b_i < 0, multiply by -1 and add artificial variable.
    rows = []
    art_cols = []
    basis = []
    col_count = n + m
    for i in range(m):
        if b_ub[i] >= 0:
            row = [Fraction(v) for v in A_ub[i]] + [Fraction(1 if j == i else 0) for j in range(m)]
            rhs = Fraction(b_ub[i])
            basis.append(n + i)
            rows.append((row, rhs, None))
        else:
            row = [Fraction(-v) for v in A_ub[i]] + [Fraction(-1 if j == i else 0) for j in range(m)]
            rhs = Fraction(-b_ub[i])
            art_idx = col_count
            col_count += 1
            art_cols.append(art_idx)
            basis.append(art_idx)
            rows.append((row, rhs, art_idx))

    # Build full matrix
    T = []
    for row, rhs, art_idx in rows:
        full_row = row + [Fraction(0)] * len(art_cols)
        if art_idx is not None:
            full_row[art_idx] = Fraction(1)
        full_row.append(rhs)
        T.append(full_row)

    def pivot(T, basis, p_row, p_col):
        piv = T[p_row][p_col]
        T[p_row] = [v / piv for v in T[p_row]]
        for r in range(len(T)):
            if r != p_row:
                factor = T[r][p_col]
                if factor != 0:
                    T[r] = [T[r][j] - factor * T[p_row][j] for j in range(len(T[0]))]
        basis[p_row] = p_col

    def run_simplex(T, basis, obj_row):
        num_vars = len(T[0]) - 1
        while True:
            # Bland's rule: smallest index with obj_row[j] > 0 (maximizing)
            enter = -1
            for j in range(num_vars):
                if obj_row[j] > 0:
                    enter = j
                    break
            if enter == -1:
                return 'optimal'
            leave = -1
            min_ratio = None
            for i in range(len(T)):
                a = T[i][enter]
                if a > 0:
                    ratio = T[i][-1] / a
                    if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[i] < basis[leave]):
                        min_ratio = ratio
                        leave = i
            if leave == -1:
                return 'unbounded'
            piv = T[leave][enter]
            T[leave] = [v / piv for v in T[leave]]
            for r in range(len(T)):
                if r != leave:
                    factor = T[r][enter]
                    if factor != 0:
                        T[r] = [T[r][j] - factor * T[leave][j] for j in range(len(T[0]))]
            factor = obj_row[enter]
            if factor != 0:
                obj_row[:] = [obj_row[j] - factor * T[leave][j] for j in range(len(T[0]))]
            basis[leave] = enter

    if art_cols:
        # Phase 1: maximize -sum(art)
        obj1 = [Fraction(0)] * (col_count + 1)
        for j in art_cols:
            obj1[j] = Fraction(-1)
        for i in range(m):
            if basis[i] in art_cols:
                obj1 = [obj1[j] + T[i][j] for j in range(col_count + 1)]
        status = run_simplex(T, basis, obj1)
        if obj1[-1] < 0: # wait: obj1[-1] is -val? Let's check sign:
            pass
        # Actually, obj1 is reduced costs; since we started with obj1[j] = c_j and subtracted c_B * T[i],
        # obj1[-1] = - (current objective value). So current obj = -obj1[-1].
        # Wait: if we maximize -sum(art), current obj <= 0, so -obj1[-1] <= 0 => obj1[-1] >= 0.
        # Feasible iff current obj == 0 iff obj1[-1] == 0.
        if obj1[-1] != 0:
            return ('infeasible', None, None)
        # Pivot out any artificial variables still in basis
        for i in range(m):
            if basis[i] >= n + m:
                # find non-art col with nonzero entry
                piv_col = -1
                for j in range(n + m):
                    if T[i][j] != 0:
                        piv_col = j
                        break
                if piv_col != -1:
                    pivot(T, basis, i, piv_col)
        # Drop artificial columns
        for i in range(m):
            T[i] = T[i][:n + m] + [T[i][-1]]

    # Phase 2
    num_vars = n + m
    obj2 = [Fraction(v) for v in c] + [Fraction(0)] * (m + 1)
    for i in range(m):
        b = basis[i]
        if b < n:
            cb = Fraction(c[b])
            if cb != 0:
                obj2 = [obj2[j] - cb * T[i][j] for j in range(num_vars + 1)]
    status = run_simplex(T, basis, obj2)
    if status != 'optimal':
        return (status, None, None)
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][-1]
    opt_val = -obj2[-1]
    return ('optimal', opt_val, x)

# Test 1: Can an abstract alpha<=2 digraph H with one forbidden non-adj pair {0,1}
# have a distribution over ISs (excluding {0,1}) failing to cover every vertex with prob >= 1/2?
# Dual: weights w >= 0 on V(H), sum w = 1, such that EVERY IS I != {0,1} has w(N^+[I]) < 1/2.
def test_forbidden_pair_is_dom(n=6, trials=2000):
    rng = random.Random(42)
    fails = 0
    for t in range(trials):
        # generate random alpha<=2 digraph on n vertices with (0,1) non-adj
        adj = [0] * n
        # first ensure alpha<=2: for every triple, at least one edge;
        # simplest: 0,1 non-adj; every v>=2 must be adj to 0 or 1;
        # wait: also {v1,v2,v3} can't be independent.
        # Build random graph with alpha<=2 and (0,1) non-edge
        und = [[False]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1, n):
                if (i, j) == (0, 1): continue
                if rng.random() < 0.75:
                    und[i][j] = und[j][i] = True
        # repair alpha<=2
        ok = True
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]: continue
                for k in range(j+1, n):
                    if not und[i][k] and not und[j][k]:
                        # add edge avoiding (0,1)
                        cands = [(i,j),(i,k),(j,k)]
                        cands = [e for e in cands if e != (0,1)]
                        a,b = rng.choice(cands)
                        und[a][b] = und[b][a] = True
        # orient edges randomly (with some digons)
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]:
                    r = rng.random()
                    if r < 0.45:
                        adj[i] |= (1 << j)
                    elif r < 0.90:
                        adj[j] |= (1 << i)
                    else:
                        adj[i] |= (1 << j)
                        adj[j] |= (1 << i)
        # enumerate all non-empty ISs != {0,1}
        iss = []
        for i in range(n):
            iss.append((i,))
            for j in range(i+1, n):
                if not und[i][j] and (i, j) != (0, 1):
                    iss.append((i, j))
        # Check if max t s.t. sum_I p_I * 1_{v in N^+[I]} >= t, sum p_I = 1 is < 1/2
        # LP variables: p_0..p_{k-1}, t. Maximize t s.t. sum p_I <= 1, t - sum p_I 1_{v in N^+[I]} <= 0
        k = len(iss)
        c = [0]*k + [1]
        A_ub = []
        b_ub = []
        A_ub.append([1]*k + [0])
        b_ub.append(1)
        for v in range(n):
            row = [0]*k + [1]
            for idx, I in enumerate(iss):
                cov = 0
                for u in I:
                    cov |= (1 << u) | adj[u]
                if (cov >> v) & 1:
                    row[idx] = -1
            A_ub.append(row)
            b_ub.append(0)
        st, val, _ = solve_lp_exact(c, A_ub, b_ub)
        if val < Fraction(1, 2):
            fails += 1
            if fails <= 3:
                print(f"FOUND FAIL n={n} t={val} adj={adj}")
    print(f"n={n}: {fails}/{trials} fails for alpha<=2 IS domination forbidding {{0,1}}")

for n in [4, 5, 6]:
    test_forbidden_pair_is_dom(n, 500)
