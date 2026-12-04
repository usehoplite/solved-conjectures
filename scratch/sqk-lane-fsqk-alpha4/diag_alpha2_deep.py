from fractions import Fraction
import random

def closed_out(n, out, S):
    res = set(S)
    for u in S: res |= out[u]
    return res

def dom2(n, out, S):
    d1 = closed_out(n, out, S)
    d2 = set(d1)
    for u in d1: d2 |= out[u]
    return d2

def get_qks(n, out):
    qks = []
    for v in range(n):
        if len(dom2(n, out, {v})) == n: qks.append((v,))
    for u in range(n):
        for v in range(u+1, n):
            if v not in out[u] and u not in out[v]:
                if len(dom2(n, out, {u, v})) == n: qks.append((u, v))
    return qks

def solve_skew_game(M):
    k = len(M)
    C = max(abs(M[i][j]) for i in range(k) for j in range(k)) + 1
    cols_tot = 2 * k + 1
    T = [[Fraction(0) for _ in range(cols_tot)] for _ in range(k + 1)]
    for i in range(k):
        for j in range(k): T[i][j] = Fraction(M[i][j] + C)
        T[i][k + i] = Fraction(1)
        T[i][cols_tot - 1] = Fraction(1)
    for j in range(k): T[k][j] = Fraction(-1)
    basis = [k + i for i in range(k)]
    while True:
        piv_c = -1
        for c in range(2 * k):
            if T[k][c] < 0: piv_c = c; break
        if piv_c == -1: break
        piv_r = -1; best_ratio = None
        for r in range(k):
            if T[r][piv_c] > 0:
                ratio = T[r][cols_tot - 1] / T[r][piv_c]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio; piv_r = r
        piv = T[piv_r][piv_c]
        T[piv_r] = [x / piv for x in T[piv_r]]
        for r in range(k + 1):
            if r == piv_r or T[r][piv_c] == 0: continue
            f = T[r][piv_c]
            T[r] = [T[r][c] - f * T[piv_r][c] for c in range(cols_tot)]
        basis[piv_r] = piv_c
    obj = T[k][cols_tot - 1]
    y = [Fraction(0)] * k
    for r in range(k):
        if basis[r] < k: y[basis[r]] = T[r][cols_tot - 1]
    return [yj / obj for yj in y]

# Test: On kernel-less alpha(H)=2 sf digraphs, suppose we want to build a distribution mu in Delta(Q(H))
# from a Bipartisan-like object OR by checking:
# (1) Inspect the 2 failing n=5 instances where supp(p) has a vertex not in V_ext.
# (2) Test: if we restrict to V_ext (or if we check whether H has a vertex v with N^+[v] dominating...):
#     In fact, for ANY kernel-less alpha(H)=2 digraph H, check if H ALWAYS has a "good" vertex or
#     check what happens when we add arcs to turn H into a semicomplete digraph!

rng = random.Random(98765)
n = 5
printed = 0
for _ in range(5000):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u+1, n):
            r = rng.randrange(5)
            if r < 2: out[u].add(v); inn[v].add(u)
            elif r < 4: out[v].add(u); inn[u].add(v)
    if any(len(inn[i]) == 0 for i in range(n)): continue
    has2 = False; has3 = False
    for u in range(n):
        for v in range(u+1, n):
            if v not in out[u] and u not in out[v]:
                has2 = True
                for w in range(v+1, n):
                    if w not in out[u] and u not in out[w] and w not in out[v] and v not in out[w]:
                        has3 = True
    if not has2 or has3: continue
    has_k = any(len(closed_out(n, out, {v})) == n for v in range(n))
    if not has_k:
        for u in range(n):
            for v in range(u+1, n):
                if v not in out[u] and u not in out[v] and len(closed_out(n, out, {u, v})) == n:
                    has_k = True
    if has_k: continue
    qks = get_qks(n, out)
    v_ext = sorted({v for q in qks for v in q})
    M = [[(1 if v in out[u] else 0) - (1 if u in out[v] else 0) for v in range(n)] for u in range(n)]
    p = solve_skew_game(M)
    supp = [v for v in range(n) if p[v] > 0]
    if not all(v in v_ext for v in supp):
        printed += 1
        arcs = [(u, v) for u in range(n) for v in sorted(out[u])]
        non_edges = [(u, v) for u in range(n) for v in range(u+1, n) if v not in out[u] and u not in out[v]]
        print(f"Fail #{printed}: arcs={arcs}")
        print(f"  non_edges={non_edges}, qks={qks}, v_ext={v_ext}")
        print(f"  supp(p)={[(v, p[v]) for v in supp]}")
        if printed >= 3: break
