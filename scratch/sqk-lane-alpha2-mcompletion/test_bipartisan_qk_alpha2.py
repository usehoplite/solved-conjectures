from fractions import Fraction
import random

def exact_lp_game(M):
    """Solve skew-symmetric game M (n x n): find p in Delta(n) s.t. (p^T M)_j >= 0 for all j."""
    n = len(M)
    # Shift M by +2 so all entries > 0: B[i][j] = M[i][j] + 2 >= 1
    # Solve max sum y_i s.t. sum_i y_i B[i][j] <= 1? Wait: we want sum_i p_i M[i][j] >= 0,
    # which is sum_i p_i (-M[i][j] + 2) <= 2, i.e. min_p max_j sum_i p_i (-M[i][j] + 2) = 2.
    # Primal: max sum x_i s.t. sum_i x_i (-M[i][j] + 2) <= 1 for all j, x_i >= 0.
    # Here row j corresponds to column j of M!
    m = n
    tab = []
    for j in range(n):
        row = [Fraction(2 - M[i][j]) for i in range(n)] + [Fraction(1 if k == j else 0) for k in range(n)] + [Fraction(1)]
        tab.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * n + [Fraction(0)]
    tab.append(obj)
    basis = list(range(n, 2 * n))
    cols = 2 * n
    while True:
        enter = -1
        for c in range(cols):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for r in range(m):
            if tab[r][enter] > 0:
                rat = tab[r][cols] / tab[r][enter]
                if best_r is None or rat < best_r or (rat == best_r and basis[r] < basis[leave]):
                    best_r = rat
                    leave = r
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(m + 1):
            if r == leave: continue
            f = tab[r][enter]
            if f != 0:
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    x = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            x[basis[r]] = tab[r][cols]
    sx = sum(x)
    p = [v / sx for v in x]
    # Verify (p^T M)_j >= 0
    for j in range(n):
        val = sum(p[i] * M[i][j] for i in range(n))
        assert val >= 0
    return p

def check_digraph(out, name=""):
    n = len(out)
    in_n = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            in_n[v].add(u)
    M_mat = [[(1 if v in out[u] else 0) - (1 if u in out[v] else 0) for v in range(n)] for u in range(n)]
    p = exact_lp_game(M_mat)
    npp = [{u} | out[u] | set().union(*(out[v] for v in out[u])) for u in range(n)]
    all_v = set(range(n))
    bad_pairs = []
    supp_p = [u for u in range(n) if p[u] > 0]
    for u in supp_p:
        mu = sorted(all_v - {u} - out[u] - in_n[u])
        if not mu:
            if npp[u] != all_v:
                bad_pairs.append((u, None))
        else:
            k = len(mu)
            M_sub = [[(1 if mu[b] in out[mu[a]] else 0) - (1 if mu[a] in out[mu[b]] else 0) for b in range(k)] for a in range(k)]
            q = exact_lp_game(M_sub)
            for a in range(k):
                if q[a] > 0:
                    x = mu[a]
                    if (npp[u] | npp[x]) != all_v:
                        bad_pairs.append((u, x))
    if name:
        print(f"{name}: supp(p*)={supp_p}, p*={[str(p[u]) for u in supp_p]}, bad_pairs={bad_pairs}")
    return len(bad_pairs) == 0, bad_pairs, supp_p

# Test G7_canon_phi_CE
out7 = [{3, 6}, {3, 5}, {0, 6}, {4}, {0, 1}, {2, 3}, {3, 4}]
check_digraph(out7, "G7_canon_phi_CE")

# Test 400 random alpha<=2 digraphs (n=5..10, oriented & digons)
rng = random.Random(42)
fails = 0
first_fail = None
for t in range(400):
    n = 5 + (t % 6)
    digons = (t % 2 == 1)
    out = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            r = rng.randrange(3 if digons else 2)
            if r == 0: out[i].add(j)
            elif r == 1: out[j].add(i)
            else: out[i].add(j); out[j].add(i)
    # Delete random edges while keeping alpha<=2
    def is_a2(o):
        adj = [o[i] | {j for j in range(n) if i in o[j]} for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if j in adj[i]: continue
                for k in range(j + 1, n):
                    if k not in adj[i] and k not in adj[j]:
                        return False
        return True
    for _ in range(n * 2):
        u, v = rng.randrange(n), rng.randrange(n)
        if u == v: continue
        old_uv, old_vu = (v in out[u]), (u in out[v])
        out[u].discard(v); out[v].discard(u)
        if not is_a2(out):
            if old_uv: out[u].add(v)
            if old_vu: out[v].add(u)
    ok, bp, sp = check_digraph(out)
    if not ok:
        fails += 1
        if first_fail is None:
            first_fail = (n, digons, out, bp, sp)

print(f"Random 400 alpha<=2 (n=5..10): bipartisan-pair bad_pairs count = {fails}/400")
if first_fail:
    n, digons, out, bp, sp = first_fail
    print(f"  First fail: n={n} digons={digons} supp(p*)={sp} bad_pairs={bp}")
    for i in range(n):
        print(f"    {i}: {sorted(out[i])}")
