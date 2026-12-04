from fractions import Fraction

def solve_game_exact(A):
    """Exact rational maximin value of matrix A (rows x cols): max t s.t. A p >= t, sum p = 1, p >= 0.
    Uses exact Fraction simplex on shifted matrix A + 1 > 0: min sum y_j s.t. (A+1) y >= 1, y >= 0,
    then val = 1 / (sum y_j) - 1.
    """
    m = len(A)
    n = len(A[0])
    # Dual: max sum x_i s.t. (A+1)^T x <= 1, x >= 0.
    # Standard form for maximization: tableau of size (n+1) x (m + n + 1)
    # Rows 0..n-1: (A+1)^T x + s = 1
    # Row n: -sum x_i = 0 (maximize sum x_i => minimize -sum x_i; pivot on negative reduced costs)
    tab = []
    for j in range(n):
        row = [A[i][j] + Fraction(1) for i in range(m)] + [Fraction(1 if k == j else 0) for k in range(n)] + [Fraction(1)]
        tab.append(row)
    obj = [Fraction(-1)] * m + [Fraction(0)] * n + [Fraction(0)]
    tab.append(obj)
    cols = m + n
    while True:
        # Bland's rule: first column with negative cost in obj
        enter = -1
        for c in range(cols):
            if tab[n][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(n):
            if tab[r][enter] > 0:
                ratio = tab[r][cols] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(n + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
    opt = tab[n][cols] # max sum x_i = 1 / (val + 1)
    val = Fraction(1) / opt - Fraction(1)
    return val

# --- PART 1: Analyze Rule 8 counterexample ---
def analyze_tournament_ce(name, n, w, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v); inn[v].add(u)
    W = sum(w)
    S = [v for v in range(n) if (w[v] + sum(w[u] for u in out[v])) * 2 >= W]
    B = [v for v in range(n) if v not in S]
    print(f"=== {name} (n={n}, W={W}) ===")
    print(f"  S = {S}, B = {B}")
    good_pivots = []
    bad_pivots = []
    for v in range(n):
        H = [u for u in range(n) if u != v and u not in out[v]]
        if not H:
            good_pivots.append((v, "H=empty", Fraction(1)))
            continue
        WH = sum(w[u] for u in H)
        Hset = set(H)
        best_lift = Fraction(-1)
        best_q = None
        for q in H:
            oq = out[q] & Hset
            r2 = {q} | oq
            for y in oq: r2 |= (out[y] & Hset)
            if r2 == Hset:
                covH = w[q] + sum(w[u] for u in oq)
                if covH * 2 >= WH:
                    covD = Fraction(w[q] + sum(w[u] for u in out[q]), W)
                    if covD > best_lift:
                        best_lift = covD; best_q = q
        if best_lift >= Fraction(1, 2):
            good_pivots.append((v, best_q, best_lift))
        else:
            bad_pivots.append((v, best_q, best_lift))
    print(f"  Good pivots ({len(good_pivots)}): {[(v, q, str(val)) for v,q,val in good_pivots]}")
    print(f"  Bad pivots  ({len(bad_pivots)}): {[(v, q, str(val)) for v,q,val in bad_pivots]}")

arcs_r8_11 = [(0,4),(0,5),(0,6),(0,7),(0,8),(1,0),(1,3),(1,7),(1,9),(1,10),(2,0),(2,1),(2,4),(2,6),(2,8),(2,10),(3,0),(3,2),(3,6),(3,7),(3,8),(4,1),(4,3),(4,5),(4,6),(4,7),(4,8),(5,1),(5,2),(5,3),(5,8),(5,10),(6,1),(6,5),(6,8),(6,9),(7,2),(7,5),(7,6),(7,8),(8,1),(8,9),(9,0),(9,2),(9,3),(9,4),(9,5),(9,7),(9,10),(10,0),(10,3),(10,4),(10,6),(10,7),(10,8)]
w_r8_11 = [0,8,5,0,10,0,3,0,0,1,0]
analyze_tournament_ce("Rule 8 CE n=11", 11, w_r8_11, arcs_r8_11)

arcs_r8_8 = [(0,1),(0,3),(0,4),(0,6),(0,7),(1,2),(1,3),(1,5),(1,6),(2,0),(2,5),(2,7),(3,2),(3,4),(3,5),(4,1),(4,2),(4,7),(5,0),(5,4),(5,6),(5,7),(6,2),(6,3),(6,4),(7,1),(7,3),(7,6)]
w_r8_8 = [7,7,2,1,2,0,0,0]
analyze_tournament_ce("Rule 8 CE n=8 (worst-tie)", 8, w_r8_8, arcs_r8_8)

# --- PART 2: Analyze Target 2 witnesses ---
def check_digraph(name, n, arcs):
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
    bcov = [u for u in range(n) if any(len(M[u] & inn[b]) == 0 for b in B[u])]
    max_dbar = max(len(M[u]) for u in range(n))
    alpha2 = all(all(len(M[u] & M[x]) == 0 for x in M[u]) for u in range(n))
    S_ok, T = [], []
    mqk_map = {}
    for u in range(n):
        n2 = {u} | out[u]
        for v in out[u]: n2 |= out[v]
        if not M[u]:
            ok = (len(B[u]) == 0); mqk_map[u] = set()
        else:
            mq = set()
            for m in M[u]:
                r2 = n2 | {m} | out[m]
                for y in out[m]: r2 |= out[y]
                if len(r2) == n: mq.add(m)
            mqk_map[u] = mq
            ok = any(M[u].issubset({m} | out[m]) for m in mq) or \
                 any(M[u].issubset({m1, m2} | out[m1] | out[m2]) for m1 in mq for m2 in mq if m1 < m2)
        if ok: S_ok.append(u)
        else: T.append(u)
    A_mat = []
    for v in range(n):
        row = []
        for u in S_ok:
            if v == u or v in out[u]: row.append(Fraction(1))
            elif v in M[u]: row.append(Fraction(1, 2))
            else: row.append(Fraction(0))
        A_mat.append(row)
    val = solve_game_exact(A_mat)
    print(f"\n=== {name} (n={n}) ===")
    print(f"  alpha<=2: {alpha2}, max_dbar: {max_dbar}, bcov: {bcov}")
    print(f"  T = {T}, |S_ok| = {len(S_ok)}, exact V x S_ok LP = {val} ({float(val):.6f})")
    for u in T:
        print(f"  u={u}: M(u)={sorted(M[u])}, B(u)={sorted(B[u])}, M_QK(u)={sorted(mqk_map[u])}")
        for b in sorted(B[u]):
            mb_t = sorted(M[b] & set(T))
            if mb_t:
                print(f"    -> b={b} in B({u}) has M(b) cap T = {mb_t}!")

arcs_nonedge_T = [(0,4),(0,6),(1,3),(1,6),(1,9),(2,1),(2,4),(2,6),(2,7),(2,8),(2,9),(3,2),(3,4),(3,6),(3,9),(3,11),(4,5),(4,6),(4,8),(4,9),(5,0),(5,3),(5,7),(5,11),(6,2),(6,4),(6,5),(6,10),(7,0),(7,1),(7,2),(7,3),(7,5),(7,6),(7,9),(8,0),(8,1),(8,3),(8,6),(8,7),(8,10),(9,0),(9,1),(9,3),(9,5),(10,0),(10,1),(10,2),(10,4),(10,5),(10,7),(10,8),(10,9),(11,0),(11,1),(11,2),(11,4),(11,6),(11,9),(11,10)]
arcs_Bu_T = [(0,5),(0,7),(1,2),(1,4),(1,6),(2,3),(2,4),(2,6),(2,7),(2,8),(3,1),(3,5),(3,10),(4,0),(4,1),(4,3),(5,3),(5,7),(6,0),(6,3),(6,5),(6,8),(7,1),(7,2),(7,3),(7,6),(7,9),(8,0),(8,1),(8,2),(8,4),(8,5),(8,6),(8,7),(8,10),(9,0),(9,1),(9,3),(9,4),(9,5),(9,6),(9,10),(10,0),(10,2),(10,4),(10,5),(10,7),(10,9)]
arcs_mqk1 = [(1,0),(1,2),(1,4),(2,0),(2,4),(2,6),(2,7),(3,1),(3,2),(3,5),(3,6),(4,0),(4,2),(4,3),(4,7),(5,2),(5,4),(5,7),(6,0),(6,1),(6,4),(6,5),(6,7),(7,3)]

check_digraph("Non-edge in T (n=12)", 12, arcs_nonedge_T)
check_digraph("B(u) cap T (n=11)", 11, arcs_Bu_T)
check_digraph("|M_QK(u)|=1 (n=8)", 8, arcs_mqk1)
