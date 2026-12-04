from fractions import Fraction
import random

def closed_out(n, out, S):
    res = set(S)
    for u in S:
        res |= out[u]
    return res

def dom2(n, out, S):
    d1 = closed_out(n, out, S)
    d2 = set(d1)
    for u in d1:
        d2 |= out[u]
    return d2

def get_qks(n, out):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            inn[v].add(u)
    qks = []
    for v in range(n):
        if len(dom2(n, out, {v})) == n:
            qks.append((v,))
    for u in range(n):
        for v in range(u+1, n):
            if v not in out[u] and u not in out[v]:
                if len(dom2(n, out, {u, v})) == n:
                    qks.append((u, v))
    return qks

# Solve symmetric zero-sum game max_mu min_j (M mu)_j = 0 for skew-symmetric M (so M^T = -M).
# Shift M by +C so all entries > 0, then solve max sum y_j s.t. (M+C) y <= 1, y >= 0; mu = y / sum y.
def solve_skew_game(M):
    k = len(M)
    C = max(abs(M[i][j]) for i in range(k) for j in range(k)) + 1
    # Tableau (k+1) x (2k+1)
    cols_tot = 2 * k + 1
    T = [[Fraction(0) for _ in range(cols_tot)] for _ in range(k + 1)]
    for i in range(k):
        for j in range(k):
            T[i][j] = Fraction(M[i][j] + C)
        T[i][k + i] = Fraction(1)
        T[i][cols_tot - 1] = Fraction(1)
    for j in range(k):
        T[k][j] = Fraction(-1)
    basis = [k + i for i in range(k)]
    while True:
        piv_c = -1
        for c in range(2 * k):
            if T[k][c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for r in range(k):
            if T[r][piv_c] > 0:
                ratio = T[r][cols_tot - 1] / T[r][piv_c]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    piv_r = r
        piv = T[piv_r][piv_c]
        T[piv_r] = [x / piv for x in T[piv_r]]
        for r in range(k + 1):
            if r == piv_r or T[r][piv_c] == 0:
                continue
            f = T[r][piv_c]
            T[r] = [T[r][c] - f * T[piv_r][c] for c in range(cols_tot)]
        basis[piv_r] = piv_c
    obj = T[k][cols_tot - 1]
    y = [Fraction(0)] * k
    for r in range(k):
        if basis[r] < k:
            y[basis[r]] = T[r][cols_tot - 1]
    return [yj / obj for yj in y]

def check_mu_hplus(n, out, qks, mu):
    max_in = Fraction(0)
    min_cov = Fraction(1)
    covs = [closed_out(n, out, q) for q in qks]
    for v in range(n):
        pin = sum(mu[i] for i, q in enumerate(qks) if v in q)
        pcov = sum(mu[i] for i, c in enumerate(covs) if v in c)
        if pin > max_in: max_in = pin
        if pcov < min_cov: min_cov = pcov
    return max_in, min_cov

def test_digraph(name, n, arcs):
    out = [set() for _ in range(n)]
    for u, v in arcs: out[u].add(v)
    qks = get_qks(n, out)
    k = len(qks)
    covs = [closed_out(n, out, q) for q in qks]

    # Game 1: M[i][j] = |N+[Qi] cap Qj| - |N+[Qj] cap Qi|
    M1 = [[len(covs[i] & set(qks[j])) - len(covs[j] & set(qks[i])) for j in range(k)] for i in range(k)]
    mu1 = solve_skew_game(M1)
    in1, cov1 = check_mu_hplus(n, out, qks, mu1)

    # Game 2: M[i][j] = 1[Qj <= N+[Qi]] - 1[Qi <= N+[Qj]]
    M2 = [[(1 if set(qks[j]) <= covs[i] else 0) - (1 if set(qks[i]) <= covs[j] else 0) for j in range(k)] for i in range(k)]
    mu2 = solve_skew_game(M2)
    in2, cov2 = check_mu_hplus(n, out, qks, mu2)

    # Game 3: M[i][j] = |N+[Qi] \ N+[Qj]| - |N+[Qj] \ N+[Qi]|  (just |N+[Qi]| - |N+[Qj]|)
    # Game 4: M[i][j] = |Qi+ cap Qj+|? No, symmetric.
    # Game 3: M[i][j] = (|N+[Qi] cap Qj| / |Qj|) - (|N+[Qj] cap Qi| / |Qi|)
    M3 = [[Fraction(len(covs[i] & set(qks[j])), len(qks[j])) - Fraction(len(covs[j] & set(qks[i])), len(qks[i])) for j in range(k)] for i in range(k)]
    # Scale by 2 so integer
    M3i = [[int(2 * M3[i][j]) for j in range(k)] for i in range(k)]
    mu3 = solve_skew_game(M3i)
    in3, cov3 = check_mu_hplus(n, out, qks, mu3)

    print(f"{name}: |Q|={k}  G1:(in={in1}, cov={cov1})  G2:(in={in2}, cov={cov2})  G3:(in={in3}, cov={cov3})")

test_digraph("n9_0disj", 9, [(0,2),(0,3),(0,4),(0,6),(0,8),(1,0),(1,3),(1,4),(1,5),(1,6),(2,1),(2,3),(2,5),(2,8),(3,7),(4,2),(4,3),(4,5),(4,8),(5,0),(5,7),(5,8),(6,2),(6,4),(6,5),(6,7),(7,0),(7,1),(7,2),(7,4),(8,1),(8,6),(8,7)])
test_digraph("n10_0disj", 10, [(0,3),(0,5),(0,7),(1,0),(1,6),(2,0),(2,1),(2,3),(2,4),(2,6),(2,8),(3,1),(3,5),(3,6),(3,8),(3,9),(4,0),(4,1),(4,3),(4,5),(4,8),(5,1),(5,2),(5,6),(5,7),(5,8),(6,0),(6,4),(6,7),(6,8),(6,9),(7,1),(7,2),(7,3),(7,4),(7,8),(7,9),(8,0),(8,1),(9,0),(9,1),(9,2),(9,4),(9,5)])

# Also test 100 random kernel-less alpha=2 digraphs on n=5,6,7
rng = random.Random(12345)
for n in [5, 6, 7]:
    f1 = f2 = f3 = tot = 0
    for _ in range(1000):
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u+1, n):
                r = rng.randrange(5)
                if r < 2: out[u].add(v); inn[v].add(u)
                elif r < 4: out[v].add(u); inn[u].add(v)
        if any(len(inn[i]) == 0 for i in range(n)): continue
        # check alpha == 2
        has3 = False
        has2 = False
        for u in range(n):
            for v in range(u+1, n):
                if v not in out[u] and u not in out[v]:
                    has2 = True
                    for w in range(v+1, n):
                        if w not in out[u] and u not in out[w] and w not in out[v] and v not in out[w]:
                            has3 = True
        if not has2 or has3: continue
        # check kernel-less
        has_k = any(len(closed_out(n, out, {v})) == n for v in range(n))
        if not has_k:
            for u in range(n):
                for v in range(u+1, n):
                    if v not in out[u] and u not in out[v]:
                        if len(closed_out(n, out, {u, v})) == n:
                            has_k = True
        if has_k: continue
        tot += 1
        qks = get_qks(n, out)
        k = len(qks)
        covs = [closed_out(n, out, q) for q in qks]
        M1 = [[len(covs[i] & set(qks[j])) - len(covs[j] & set(qks[i])) for j in range(k)] for i in range(k)]
        in1, cov1 = check_mu_hplus(n, out, qks, solve_skew_game(M1))
        if in1 > Fraction(1, 2) or cov1 < Fraction(1, 2): f1 += 1
        M2 = [[(1 if set(qks[j]) <= covs[i] else 0) - (1 if set(qks[i]) <= covs[j] else 0) for j in range(k)] for i in range(k)]
        in2, cov2 = check_mu_hplus(n, out, qks, solve_skew_game(M2))
        if in2 > Fraction(1, 2) or cov2 < Fraction(1, 2): f2 += 1
        M3i = [[int(2 * (Fraction(len(covs[i] & set(qks[j])), len(qks[j])) - Fraction(len(covs[j] & set(qks[i])), len(qks[i])))) for j in range(k)] for i in range(k)]
        in3, cov3 = check_mu_hplus(n, out, qks, solve_skew_game(M3i))
        if in3 > Fraction(1, 2) or cov3 < Fraction(1, 2): f3 += 1
        if tot >= 40: break
    print(f"Random kl alpha=2 n={n} (tot={tot}): fail G1={f1}, G2={f2}, G3={f3}")
