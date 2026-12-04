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

def solve_skew_game(M):
    k = len(M)
    C = max(abs(M[i][j]) for i in range(k) for j in range(k)) + 1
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

# Test: On n9_0disj and random kl alpha=2, what is the Bipartisan Set p on V(H),
# and if we restrict to V_ext (vertices in at least one QK) or take a semicomplete completion T >= H,
# what happens?
def test_bipartisan_completion(n, out):
    # Check if EVERY non-edge can be oriented so that every king of T is in a QK of H, etc.
    qks = get_qks(n, out)
    v_ext = sorted({v for q in qks for v in q})
    # Vertex game M on V(H): M[u][v] = 1[u->v] - 1[v->u]
    M = [[(1 if v in out[u] else 0) - (1 if u in out[v] else 0) for v in range(n)] for u in range(n)]
    p = solve_skew_game(M)
    supp = [v for v in range(n) if p[v] > 0]
    all_in_vext = all(v in v_ext for v in supp)
    # Also check: for each v in supp, how many QKs contain v?
    return supp, p, all_in_vext, v_ext

n9_arcs = [(0,2),(0,3),(0,4),(0,6),(0,8),(1,0),(1,3),(1,4),(1,5),(1,6),(2,1),(2,3),(2,5),(2,8),(3,7),(4,2),(4,3),(4,5),(4,8),(5,0),(5,7),(5,8),(6,2),(6,4),(6,5),(6,7),(7,0),(7,1),(7,2),(7,4),(8,1),(8,6),(8,7)]
out9 = [set() for _ in range(9)]
for u, v in n9_arcs: out9[u].add(v)
supp, p, ok, v_ext = test_bipartisan_completion(9, out9)
print("n9_0disj Bipartisan p:", [(v, p[v]) for v in supp], "all_in_vext:", ok)

# Check: in ANY kernel-less alpha(H)=2 sf digraph, does EVERY vertex v in supp(p) have a QK?
# Wait: Lane 28 already checked general alpha<=2 (including kernel-bearing!). What about KERNEL-LESS alpha=2?
rng = random.Random(98765)
for n in [5, 6, 7, 8]:
    tot = 0
    fail_vext = 0
    has_nonedge_in_supp = 0
    for _ in range(2000):
        out = [set() for _ in range(n)]
        inn = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u+1, n):
                r = rng.randrange(5)
                if r < 2: out[u].add(v); inn[v].add(u)
                elif r < 4: out[v].add(u); inn[u].add(v)
        if any(len(inn[i]) == 0 for i in range(n)): continue
        # alpha == 2
        has2 = False; has3 = False
        for u in range(n):
            for v in range(u+1, n):
                if v not in out[u] and u not in out[v]:
                    has2 = True
                    for w in range(v+1, n):
                        if w not in out[u] and u not in out[w] and w not in out[v] and v not in out[w]:
                            has3 = True
        if not has2 or has3: continue
        # kernel-less
        has_k = any(len(closed_out(n, out, {v})) == n for v in range(n))
        if not has_k:
            for u in range(n):
                for v in range(u+1, n):
                    if v not in out[u] and u not in out[v] and len(closed_out(n, out, {u, v})) == n:
                        has_k = True
        if has_k: continue
        tot += 1
        supp, p, ok, v_ext = test_bipartisan_completion(n, out)
        if not ok: fail_vext += 1
        if any(v not in out[u] and u not in out[v] for u in supp for v in supp if u < v):
            has_nonedge_in_supp += 1
        if tot >= 80: break
    print(f"kl alpha=2 n={n} tot={tot}: fail_vext={fail_vext}, nonedge_in_supp={has_nonedge_in_supp}")
