from fractions import Fraction

def analyze_quad(name, n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v); inn[v].add(u)
    M = [set(range(n)) - out[u] - inn[u] - {u} for u in range(n)]
    B = []
    for u in range(n):
        n2 = {u} | out[u]
        for v in out[u]: n2 |= out[v]
        B.append(set(range(n)) - n2 - M[u])
    S_ok, T = [], []
    for u in range(n):
        n2 = {u} | out[u]
        for v in out[u]: n2 |= out[v]
        if not M[u]:
            ok = (len(B[u]) == 0)
        else:
            mq = set()
            for m in M[u]:
                r2 = n2 | {m} | out[m]
                for y in out[m]: r2 |= out[y]
                if len(r2) == n: mq.add(m)
            ok = any(M[u].issubset({m} | out[m]) for m in mq) or \
                 any(M[u].issubset({m1, m2} | out[m1] | out[m2]) for m1 in mq for m2 in mq if m1 < m2)
        if ok: S_ok.append(u)
        else: T.append(u)

    Sset = set(S_ok)
    # Build uniform beta_u on B(u) cap S_ok
    beta = {}
    for u in T:
        bs = sorted(B[u] & Sset)
        assert bs, f"No blocker in S_ok for u={u}"
        beta[u] = {b: Fraction(1, len(bs)) for b in bs}

    def F(v, x):
        if v == x or v in out[x]: return Fraction(1)
        if v in M[x]: return Fraction(1, 2)
        return Fraction(0)

    # Build Q_{vu} for v, u in V so that sum_{x in S} lambda_x Phi(x) = sum_{v, u} w_v w_u Q_{vu}
    Q = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for v in range(n):
        for u in range(n):
            if u in Sset:
                Q[v][u] = F(v, u) - Fraction(1, 2)
            else:
                Q[v][u] = sum(beta[u][b] * (F(v, b) - Fraction(1, 2)) for b in beta[u])
    # Symmetrized matrix H = Q + Q^T (so w^T Q w = 1/2 w^T H w)
    H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]

    # Check if H is PSD using Cholesky / Sylvester / LDL^T!
    # Also check diagonal entries and negative off-diagonal entries
    neg_entries = []
    for i in range(n):
        for j in range(i + 1, n):
            if H[i][j] < 0:
                neg_entries.append((i, j, H[i][j]))

    # Check exact LDL^T (with pivoting if needed, here diagonal is all 1 so no pivoting needed!)
    A = [[H[i][j] for j in range(n)] for i in range(n)]
    pivots = []
    psd = True
    for i in range(n):
        piv = A[i][i]
        pivots.append(piv)
        if piv < 0:
            psd = False
            break
        if piv == 0:
            continue
        for j in range(i + 1, n):
            f = A[j][i] / piv
            for k in range(i, n):
                A[j][k] -= f * A[i][k]

    print(f"=== {name} (n={n}, T={T}) ===")
    print(f"  diag(H) = {[str(H[i][i]) for i in range(n)]}")
    print(f"  negative off-diag entries ({len(neg_entries)}): {[(i, j, str(val)) for i, j, val in neg_entries]}")
    print(f"  H is PSD (all LDL^T pivots >= 0)? {psd} (min pivot = {min(pivots)} = {float(min(pivots)):.5f})")

arcs_nonedge_T = [(0,4),(0,6),(1,3),(1,6),(1,9),(2,1),(2,4),(2,6),(2,7),(2,8),(2,9),(3,2),(3,4),(3,6),(3,9),(3,11),(4,5),(4,6),(4,8),(4,9),(5,0),(5,3),(5,7),(5,11),(6,2),(6,4),(6,5),(6,10),(7,0),(7,1),(7,2),(7,3),(7,5),(7,6),(7,9),(8,0),(8,1),(8,3),(8,6),(8,7),(8,10),(9,0),(9,1),(9,3),(9,5),(10,0),(10,1),(10,2),(10,4),(10,5),(10,7),(10,8),(10,9),(11,0),(11,1),(11,2),(11,4),(11,6),(11,9),(11,10)]
arcs_Bu_T = [(0,5),(0,7),(1,2),(1,4),(1,6),(2,3),(2,4),(2,6),(2,7),(2,8),(3,1),(3,5),(3,10),(4,0),(4,1),(4,3),(5,3),(5,7),(6,0),(6,3),(6,5),(6,8),(7,1),(7,2),(7,3),(7,6),(7,9),(8,0),(8,1),(8,2),(8,4),(8,5),(8,6),(8,7),(8,10),(9,0),(9,1),(9,3),(9,4),(9,5),(9,6),(9,10),(10,0),(10,2),(10,4),(10,5),(10,7),(10,9)]
arcs_Mb_T = [(0,4),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(1,5),(1,7),(1,8),(1,9),(2,3),(3,6),(3,7),(3,8),(4,2),(4,3),(5,0),(5,1),(5,6),(6,0),(6,2),(6,3),(6,7),(6,9),(7,2),(7,5),(8,4),(8,5),(8,7),(9,2),(9,3),(9,4),(9,5),(9,8)]
arcs_mqk1 = [(1,0),(1,2),(1,4),(2,0),(2,4),(2,6),(2,7),(3,1),(3,2),(3,5),(3,6),(4,0),(4,2),(4,3),(4,7),(5,2),(5,4),(5,7),(6,0),(6,1),(6,4),(6,5),(6,7),(7,3)]

analyze_quad("Non-edge in T (n=12)", 12, arcs_nonedge_T)
analyze_quad("B(u) cap T (n=11)", 11, arcs_Bu_T)
analyze_quad("M(b) cap T (n=10)", 10, arcs_Mb_T)
analyze_quad("|M_QK(u)|=1 (n=8)", 8, arcs_mqk1)
