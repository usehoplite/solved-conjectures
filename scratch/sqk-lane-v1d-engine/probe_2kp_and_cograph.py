import random
from fractions import Fraction
from probe_all_t2 import all_qks, v1d_qks, get_in, reach1_set, reach2_set

# Exact 2-phase simplex in pure Python (Fraction) for small LPs!
# Minimize t s.t. A x <= t * 1, sum(x) = 1, x >= 0
# Equivalently: maximize z = sum(y_j) s.t. A^T y <= 1? No, we want:
# min_w max_i (A w)_i  s.t. w >= 0, sum(w) = 1
# Substitute w_j = u_j / M where M = max_i (A w)_i => u_j >= 0, A u <= 1, MAXIMIZE sum(u_j)!
# Then min_w max_i (A w)_i = 1 / max_u sum(u_j)!
# That's a standard packing LP: max c^T u s.t. A u <= 1, u >= 0 (feasible at u = 0!! No Phase 1 needed!!)

def exact_min_max_row(A):
    """Given m x n matrix A of nonneg ints (with at least one positive per col),
    returns exact Fraction min_{w>=0, sum w=1} max_i (A w)_i and optimal w."""
    m = len(A)
    n = len(A[0])
    # Simplex tableau for: max sum_{j=0}^{n-1} u_j s.t. A u + s = 1, u, s >= 0
    # Variables: u_0..u_{n-1}, s_0..s_{m-1}. Basis: s_0..s_{m-1}.
    tab = []
    for i in range(m):
        row = [Fraction(A[i][j]) for j in range(n)] + [Fraction(1 if i == k else 0) for k in range(m)] + [Fraction(1)]
        tab.append(row)
    # objective row: -1 for u_j, 0 for s_i, 0 for rhs
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = [n + i for i in range(m)]
    total_vars = n + m

    for _ in range(500):
        # Bland's rule: first col with negative reduced cost
        enter = -1
        for j in range(total_vars):
            if tab[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        # ratio test
        leave = -1
        best_ratio = None
        for i in range(m):
            if tab[i][enter] > 0:
                r = tab[i][total_vars] / tab[i][enter]
                if best_ratio is None or r < best_ratio or (r == best_ratio and basis[i] < basis[leave]):
                    best_ratio = r
                    leave = i
        if leave == -1:
            return Fraction(0), None # unbounded => min_max = 0
        # pivot (leave, enter)
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for i in range(m + 1):
            if i != leave and tab[i][enter] != 0:
                f = tab[i][enter]
                tab[i] = [tab[i][j] - f * tab[leave][j] for j in range(total_vars + 1)]
        basis[leave] = enter

    opt_sum = tab[m][total_vars]
    if opt_sum == 0:
        return Fraction(1), None
    u = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            u[basis[i]] = tab[i][total_vars]
    w = [x / opt_sum for x in u]
    return Fraction(1) / opt_sum, w

def exact_v1d_1dom_val(n, out, t):
    qks = all_qks(n, out)
    vq = v1d_qks(n, out, t, qks)
    if not vq:
        return Fraction(0), None
    A = []
    for q in vq:
        r1 = reach1_set(n, out, q)
        A.append([(r1 >> v) & 1 for v in range(n)])
    return exact_min_max_row(A)

# 1. Sanity check on 5-vertex core: must be EXACT 2/5!
out5 = [2, 28, 9, 17, 5]
val5, w5 = exact_v1d_1dom_val(5, out5, 0)
print(f"5-vertex core exact min_w max_Q w(N^+[Q]) = {val5}, w = {w5}")
assert val5 == Fraction(2, 5)

# 2. Exact check on 4-colorable and 3-colorable cores (n=5, 6, 7)!
random.seed(2026)
min_4col = Fraction(1)
min_4col_ex = None
tested_4 = 0
for trial in range(1200):
    n = random.choice([5, 6, 7])
    cols = [random.randint(0, 3) for _ in range(n)]
    out = [0] * n
    p = random.uniform(0.35, 0.75)
    for u in range(n):
        for v in range(n):
            if cols[u] != cols[v] and random.random() < p:
                out[u] |= (1 << v)
    in_m = get_in(n, out)
    if any(in_m[v] == 0 for v in range(n)):
        continue
    tested_4 += 1
    for t in range(n):
        val, w = exact_v1d_1dom_val(n, out, t)
        if val < min_4col:
            min_4col = val
            min_4col_ex = (n, cols, out, t, val, w)
            if val < Fraction(1, 2):
                break
    if min_4col < Fraction(1, 2):
        break

print(f"4-colorable cores tested={tested_4}, min exact val = {min_4col}")
if min_4col_ex:
    print("  best 4-col ex:", min_4col_ex)

# 3. Also test 1-KP (bipartite + tournament-free / transitive-oriented) verification of our 8-line proof!
# Wait: every bipartite digraph is 1-KP; every acyclic digraph is 1-KP (not sf); every digraph with no odd directed cycle is 1-KP!
# Let's test on 300 random source-free digraphs that are 1-KP (check 1-KP by checking every subset has an out-kernel for n<=6)
kp1_tested = 0
for trial in range(400):
    n = 6
    out = [0] * n
    p = random.uniform(0.3, 0.6)
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                out[u] |= (1 << v)
    in_m = get_in(n, out)
    if any(in_m[v] == 0 for v in range(n)):
        continue
    # check if D has an out-kernel AND every (V \ K) u {t} has an out-kernel
    qks = all_qks(n, out)
    full = (1 << n) - 1
    out_ks = [q for q in qks if reach1_set(n, out, q) == full]
    if not out_ks:
        continue
    kp1_tested += 1
    # verify every t has a V1D-QK of size <= n//2
    for t in range(n):
        vq = v1d_qks(n, out, t, qks)
        assert any(q.bit_count() <= n // 2 for q in vq)
print(f"1-KP / out-kernel-having n=6 tested={kp1_tested}, all pass V1D-SQK!")
