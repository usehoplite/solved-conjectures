import random
from fractions import Fraction

def decode_adj(adj):
    n = len(adj)
    out = [set() for _ in range(n)]
    for u, mask in enumerate(adj):
        for v in range(n):
            if (mask >> v) & 1:
                out[u].add(v)
    return n, out

def closed_out(out, S):
    res = set(S)
    for u in S:
        res |= out[u]
    return res

def two_out(out, S):
    one = closed_out(out, S)
    res = set(one)
    for u in one:
        res |= out[u]
    return res

def all_qks(n, out):
    qks = []
    for u in range(n):
        if len(two_out(out, {u})) == n:
            qks.append((u,))
    for u in range(n):
        for v in range(u+1, n):
            if v not in out[u] and u not in out[v]:
                if len(two_out(out, {u, v})) == n:
                    qks.append((u, v))
    return qks

def exact_simplex_min_max_cov(n, out, qks, phi=False):
    m = len(qks)
    A = []
    for Q in qks:
        c1 = closed_out(out, Q)
        row = []
        for v in range(n):
            if phi:
                val = (2 if v in Q else (1 if v in c1 else 0))
            else:
                val = 1 if v in c1 else 0
            row.append(Fraction(val))
        A.append(row)
    cols = n + m
    tab = []
    for i in range(m):
        row = A[i][:] + [Fraction(1 if j == i else 0) for j in range(m)] + [Fraction(1)]
        tab.append(row)
    obj = [Fraction(-1) for _ in range(n)] + [Fraction(0) for _ in range(m)] + [Fraction(0)]
    tab.append(obj)
    basis = [n + i for i in range(m)]

    while True:
        pivot_col = -1
        for j in range(cols):
            if tab[m][j] < 0:
                pivot_col = j
                break
        if pivot_col == -1:
            break
        pivot_row = -1
        best_ratio = None
        for i in range(m):
            a = tab[i][pivot_col]
            if a > 0:
                ratio = tab[i][cols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pivot_row]):
                    best_ratio = ratio
                    pivot_row = i
        if pivot_row == -1:
            return None, None
        pv = tab[pivot_row][pivot_col]
        tab[pivot_row] = [x / pv for x in tab[pivot_row]]
        for i in range(m + 1):
            if i != pivot_row and tab[i][pivot_col] != 0:
                f = tab[i][pivot_col]
                tab[i] = [tab[i][j] - f * tab[pivot_row][j] for j in range(cols + 1)]
        basis[pivot_row] = pivot_col

    val = tab[m][cols]
    z = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            z[basis[i]] = tab[i][cols]
    t_star = Fraction(1) / val
    w = [zi / val for zi in z]
    return t_star, w

def inspect_alpha2(name, adj):
    n, out = decode_adj(adj)
    qks = all_qks(n, out)
    t_cov, w_cov = exact_simplex_min_max_cov(n, out, qks, phi=False)
    t_phi, w_phi = exact_simplex_min_max_cov(n, out, qks, phi=True)
    indep_sets = [(u,) for u in range(n)] + [
        (u, v) for u in range(n) for v in range(u+1, n)
        if v not in out[u] and u not in out[v]
    ]
    unif_max = max(len(closed_out(out, S)) for S in indep_sets)
    unif_max_sets = [S for S in indep_sets if len(closed_out(out, S)) == unif_max]
    unif_non_qk = [S for S in unif_max_sets if len(two_out(out, S)) < n]
    print(f"=== {name} (n={n}) ===")
    print(f"  #QKs={len(qks)}: {qks[:10]}{'...' if len(qks)>10 else ''}")
    print(f"  Exact QK half-cov LP t* = {t_cov} (target (n+1)/(2n)={Fraction(n+1, 2*n)})")
    print(f"  Worst-case w = {[str(x) for x in w_cov]}")
    print(f"  Exact QK Phi-cov LP  t* = {t_phi}")
    print(f"  Uniform max |N^+[S]| = {unif_max}/{n}, maximizers={unif_max_sets}, non-QK={unif_non_qk}")

inspect_alpha2("D6*", [14,20,8,2,45,1])
inspect_alpha2("D8", [60,52,8,2,108,78,143,49])

for name, adj in [("W_9^cyc", [6,300,80,288,3,12,182,32,2]), ("W_9^noOK", [16,384,16,320,296,15,273,16,33])]:
    n, out = decode_adj(adj)
    indeg = [sum(1 for u in range(n) if v in out[u]) for v in range(n)]
    outdeg = [len(out[u]) for u in range(n)]
    print(f"=== {name} (n={n}) === indeg={indeg}, outdeg={outdeg}")
    for u in range(n):
        print(f"  {u} -> {sorted(out[u])}")
