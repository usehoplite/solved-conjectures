from fractions import Fraction

n = 9
arcs = [(0,2),(0,3),(0,4),(0,6),(0,8),(1,0),(1,3),(1,4),(1,5),(1,6),(2,1),(2,3),(2,5),(2,8),(3,7),(4,2),(4,3),(4,5),(4,8),(5,0),(5,7),(5,8),(6,2),(6,4),(6,5),(6,7),(7,0),(7,1),(7,2),(7,4),(8,1),(8,6),(8,7)]

out = [set() for _ in range(n)]
inn = [set() for _ in range(n)]
for u, v in arcs:
    out[u].add(v)
    inn[v].add(u)

print("Degrees (in, out):", [(len(inn[i]), len(out[i])) for i in range(n)])
non_edges = [(u, v) for u in range(n) for v in range(u+1, n) if v not in out[u] and u not in out[v]]
print("Non-edges:", non_edges)

def closed_out(S):
    res = set(S)
    for u in S:
        res |= out[u]
    return res

def dom2(S):
    d1 = closed_out(S)
    d2 = set(d1)
    for u in d1:
        d2 |= out[u]
    return d2

qks = []
for v in range(n):
    if len(dom2({v})) == n:
        qks.append((v,))
for u, v in non_edges:
    if len(dom2({u, v})) == n:
        qks.append((u, v))

print(f"Total QKs ({len(qks)}):")
for i, q in enumerate(qks):
    cov = sorted(closed_out(q))
    miss = sorted(set(range(n)) - set(cov))
    print(f"  Q{i}: {q}  N+[Q]={cov}  l_miss={miss}")

# Exact rational simplex for val_FSQK(H+)
def exact_fsqk_lp(m, cols):
    k = len(cols)
    # max sum y_j s.t. A y <= 1, y >= 0
    # Tableau (m+1) x (k+m+1)
    cols_tot = k + m + 1
    T = [[Fraction(0) for _ in range(cols_tot)] for _ in range(m + 1)]
    for i in range(m):
        for j in range(k):
            if (cols[j] >> i) & 1:
                T[i][j] = Fraction(1)
        T[i][k + i] = Fraction(1)
        T[i][cols_tot - 1] = Fraction(1)
    for j in range(k):
        T[m][j] = Fraction(-1)
    basis = [k + i for i in range(m)]
    while True:
        piv_c = -1
        for c in range(k + m):
            if T[m][c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for r in range(m):
            if T[r][piv_c] > 0:
                ratio = T[r][cols_tot - 1] / T[r][piv_c]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    piv_r = r
        piv = T[piv_r][piv_c]
        T[piv_r] = [x / piv for x in T[piv_r]]
        for r in range(m + 1):
            if r == piv_r or T[r][piv_c] == 0:
                continue
            f = T[r][piv_c]
            T[r] = [T[r][c] - f * T[piv_r][c] for c in range(cols_tot)]
        basis[piv_r] = piv_c
    obj = T[m][cols_tot - 1]
    y = [Fraction(0)] * k
    for r in range(m):
        if basis[r] < k:
            y[basis[r]] = T[r][cols_tot - 1]
    mu = [yj / obj for yj in y]
    val = Fraction(1) / obj
    return val, mu

cols = []
for q in qks:
    mask = 0
    for v in q:
        mask |= (1 << v)
    cov = closed_out(q)
    for v in range(n):
        if v not in cov:
            mask |= (1 << (n + v))
    cols.append(mask)

val, mu = exact_fsqk_lp(2 * n, cols)
print(f"\nExact val_FSQK(H+) = {val}")
for i, p in enumerate(mu):
    if p > 0:
        print(f"  mu(Q{i}={qks[i]}) = {p}")
