import random
from itertools import combinations
from fractions import Fraction

# Exact Fraction Simplex Solver for JSS:
# Maximize t s.t. sum_j mu_j = 1, mu_j >= 0,
# for all v: sum_{v in N+[Q_j]} mu_j >= t, and sum_{v not in Q_j} mu_j >= t.
def solve_jss_exact(n, qks):
    # Use two-phase simplex in exact Fraction arithmetic (small n <= 10, m <= 50)
    # Better: use scipy? Not installed. Write clean Bland's-rule simplex!
    # Standard form: minimize c^T x s.t. A x = b, x >= 0, b >= 0.
    # Variables: mu_0..mu_{m-1}, t, s_0..s_{2n-1} (surplus)
    # Constraints:
    #   sum mu_j = 1
    #   for v in 0..n-1: sum_{v in n1_j} mu_j - t - s_v = 0
    #   for v in 0..n-1: sum_{v not in Q_j} mu_j - t - s_{n+v} = 0
    # To avoid degenerate 0 RHS, maximize t directly via dual or Phase I/II.
    # Actually, dual LP is even smaller if 2n < m, or primal if m < 2n.
    # Here we just need to solve the LP with Phase I + Phase II!
    m = len(qks)
    # Let's solve primal: vars = [mu_0..mu_{m-1}, t, s_0..s_{2n-1}]
    num_vars = m + 1 + 2 * n
    rows = []
    # Row 0: sum mu_j = 1
    r0 = [Fraction(1)] * m + [Fraction(0)] * (1 + 2 * n) + [Fraction(1)]
    rows.append(r0)
    for v in range(n):
        row = [Fraction(1 if v in n1 else 0) for _, n1 in qks] + [Fraction(-1)] + [Fraction(0)] * (2 * n) + [Fraction(0)]
        row[m + 1 + v] = Fraction(-1)
        rows.append(row)
    for v in range(n):
        row = [Fraction(0 if v in Q else 1) for Q, _ in qks] + [Fraction(-1)] + [Fraction(0)] * (2 * n) + [Fraction(0)]
        row[m + 1 + n + v] = Fraction(-1)
        rows.append(row)

    num_rows = len(rows)
    # Phase I: add artificial variable for each row (since RHS >= 0)
    total_cols = num_vars + num_rows
    tab = []
    for i in range(num_rows):
        r = rows[i][:-1] + [Fraction(1 if j == i else 0) for j in range(num_rows)] + [rows[i][-1]]
        tab.append(r)
    # Objective for Phase I: minimize sum of artificial vars => c_art = 1, reduce by subtracting all rows
    obj = [Fraction(0)] * num_vars + [Fraction(1)] * num_rows + [Fraction(0)]
    for i in range(num_rows):
        for j in range(total_cols + 1):
            obj[j] -= tab[i][j]
    tab.append(obj)
    basis = [num_vars + i for i in range(num_rows)]

    def simplex(tab, basis, n_cols):
        R = len(tab) - 1
        while True:
            # Bland's rule: first column with obj[j] < 0
            piv_col = -1
            for j in range(n_cols):
                if tab[R][j] < 0:
                    piv_col = j
                    break
            if piv_col == -1:
                break
            piv_row = -1
            best_ratio = None
            for i in range(R):
                if tab[i][piv_col] > 0:
                    ratio = tab[i][n_cols] / tab[i][piv_col]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[piv_row]):
                        best_ratio = ratio
                        piv_row = i
            if piv_row == -1:
                return False # unbounded
            # Pivot
            pv = tab[piv_row][piv_col]
            tab[piv_row] = [x / pv for x in tab[piv_row]]
            for i in range(R + 1):
                if i != piv_row and tab[i][piv_col] != 0:
                    f = tab[i][piv_col]
                    tab[i] = [tab[i][j] - f * tab[piv_row][j] for j in range(n_cols + 1)]
            basis[piv_row] = piv_col
        return True

    simplex(tab, basis, total_cols)
    assert tab[num_rows][total_cols] == 0, f"Phase I infeasible: {tab[num_rows][total_cols]}"

    # Drive any artificial variables out of basis if possible, then drop artificial cols
    for i in range(num_rows):
        if basis[i] >= num_vars:
            for j in range(num_vars):
                if tab[i][j] != 0:
                    pv = tab[i][j]
                    tab[i] = [x / pv for x in tab[i]]
                    for r in range(num_rows):
                        if r != i and tab[r][j] != 0:
                            f = tab[r][j]
                            tab[r] = [tab[r][c] - f * tab[i][c] for c in range(total_cols + 1)]
                    basis[i] = j
                    break

    # Phase II: minimize -t (col m)
    tab2 = [tab[i][:num_vars] + [tab[i][total_cols]] for i in range(num_rows)]
    obj2 = [Fraction(0)] * (num_vars + 1)
    obj2[m] = Fraction(-1)
    for i in range(num_rows):
        bcol = basis[i]
        if bcol < num_vars and obj2[bcol] != 0:
            f = obj2[bcol]
            obj2 = [obj2[j] - f * tab2[i][j] for j in range(num_vars + 1)]
    tab2.append(obj2)
    simplex(tab2, basis, num_vars)
    # Extract solution
    sol = [Fraction(0)] * num_vars
    for i in range(num_rows):
        if basis[i] < num_vars:
            sol[basis[i]] = tab2[i][num_vars]
    return sol[m], sol[:m]

def reach2(n, out, S):
    n1 = set(S)
    for u in S: n1 |= out[u]
    n2 = set(n1)
    for u in n1: n2 |= out[u]
    return n2

def get_kings_and_U(n, out):
    allv = set(range(n))
    U = {u: allv - reach2(n, out, {u}) for u in range(n)}
    K = {u for u in range(n) if not U[u]}
    return K, allv - K, U

def is_alpha_le_2(n, out):
    adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
    return all(b in adj[a] or c in adj[a] or c in adj[b] for a, b, c in combinations(range(n), 3))

def is_source_free(n, out):
    return all(any(v in out[u] for u in range(n)) for v in range(n))

def all_qks(n, out):
    qks = []
    for r in range(1, 3):
        for S in combinations(range(n), r):
            if r == 2 and (S[1] in out[S[0]] or S[0] in out[S[1]]): continue
            if len(reach2(n, out, S)) == n:
                n1 = set(S)
                for u in S: n1 |= out[u]
                qks.append((frozenset(S), frozenset(n1)))
    return qks

# Generate real K2+K1 alpha<=2 digraphs in the ONLY remaining subcase:
# B = {0,1,2}, 1->2, 0 not~ 1, 0 not~ 2,
# U(0) cap U(1) != empty, U(0) cap U(2) != empty,
# AND every z2 in U(0) cap U(2) cap K has z2 -> 0 (no z2 non-adj 0)!
rng = random.Random(20261205)
rem_cnt = 0
min_t = Fraction(1)
for trial in range(40000):
    n = rng.randint(6, 8)
    out = {u: set() for u in range(n)}
    # Force 1->2, 0 not~ 1, 0 not~ 2
    out[1].add(2)
    if rng.random() < 0.2: out[2].add(1)
    # Force z1 = 3 in U(0) cap U(1): so 0,1,2 not-> 3
    # Force z2 = 4 (or 3) in U(0) cap U(2):
    # Random arcs among remaining pairs
    for u in range(n):
        for v in range(n):
            if u == v: continue
            if {u, v} in ({0, 1}, {0, 2}, {1, 2}): continue
            if rng.random() < 0.55:
                out[u].add(v)
    # Ensure 3 in U(0) cap U(1): remove 0->3, 1->3, 2->3 and for x->3 remove 0->x, 1->x
    out[0].discard(3); out[1].discard(3); out[2].discard(3)
    in3 = [x for x in range(n) if 3 in out[x]]
    for x in in3:
        out[0].discard(x); out[1].discard(x)
    if not is_source_free(n, out): continue
    if not is_alpha_le_2(n, out): continue
    K, B, U = get_kings_and_U(n, out)
    if B != {0, 1, 2}: continue
    u01 = U[0] & U[1]
    u02 = U[0] & U[2]
    if not u01 or not u02: continue
    # Check Subcase B absent: no z2 in u02 & K with z2 not~ 0
    subcase_b = any((0 not in out[z] and z not in out[0]) for z in (u02 & K))
    if subcase_b: continue
    rem_cnt += 1
    qks = all_qks(n, out)
    t_val, _ = solve_jss_exact(n, qks)
    if t_val < min_t: min_t = t_val
    if rem_cnt <= 5:
        # Check what z1, z2 look like!
        print(f"Remaining K2+K1 #{rem_cnt}: n={n}, 2->1={1 in out[2]}, U01={sorted(u01)}, U02={sorted(u02)}, t*={t_val}")
        for z in sorted(u01 | u02):
            print(f"   z={z} (in K={z in K}): z->0={0 in out[z]}, z->1={1 in out[z]}, z->2={2 in out[z]}, 2->z={z in out[2]}")
    if rem_cnt >= 30:
        break
print(f"Found {rem_cnt} remaining-subcase K2+K1 instances, min exact t* = {min_t}")
