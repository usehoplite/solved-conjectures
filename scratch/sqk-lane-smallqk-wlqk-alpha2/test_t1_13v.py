from fractions import Fraction
import random

def solve_game_exact_approx(m, k, M):
    # Simple Simplex in float for speed
    if k == 0:
        return 0.0, None
    for i in range(m):
        if max(M[i]) <= 1e-12:
            return 0.0, None
    rows = k + 1
    cols = m + k + 1
    T = [[0.0]*cols for _ in range(rows)]
    basis = list(range(m, m + k))
    for j in range(k):
        for i in range(m):
            T[j][i] = M[i][j]
        T[j][m + j] = 1.0
        T[j][cols - 1] = 1.0
    for i in range(m):
        T[k][i] = -1.0
    for _ in range(500):
        enter = -1
        best = -1e-11
        for c in range(cols - 1):
            if T[k][c] < best:
                best = T[k][c]
                enter = c
        if enter == -1:
            break
        leave = -1
        min_r = 1e100
        for r in range(k):
            a = T[r][enter]
            if a > 1e-12:
                ratio = T[r][cols - 1] / a
                if ratio < min_r - 1e-12 or (abs(ratio - min_r) <= 1e-12 and basis[r] < basis[leave]):
                    min_r = ratio
                    leave = r
        if leave == -1:
            return 0.0, None
        inv = 1.0 / T[leave][enter]
        for c in range(cols):
            T[leave][c] *= inv
        for r in range(rows):
            if r == leave:
                continue
            f = T[r][enter]
            if abs(f) > 1e-15:
                for c in range(cols):
                    T[r][c] -= f * T[leave][c]
        basis[leave] = enter
    obj = T[k][cols - 1]
    dw = [0.0]*m
    for r in range(k):
        if basis[r] < m:
            dw[basis[r]] = T[r][cols - 1] / obj
    return 1.0 / obj, dw

def analyze_digraph(n, out):
    in_n = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            in_n[v].add(u)
    all_v = set(range(n))
    M = [all_v - out[u] - in_n[u] - {u} for u in range(n)]
    Npp = []
    for u in range(n):
        r = {u} | out[u]
        for x in out[u]:
            r |= out[x]
        Npp.append(r)
    B = [all_v - Npp[u] for u in range(n)]
    # check alpha <= 2
    alpha_ok = True
    for u in range(n):
        for v in M[u]:
            if v > u and (M[u] & M[v]):
                alpha_ok = False
    b_cov_pairs = []
    for u in range(n):
        for b in B[u]:
            if not ((in_n[b] | {b}) & M[u]):
                b_cov_pairs.append((u, b))
    sok = []
    not_sok = []
    for u in range(n):
        if not B[u]:
            sok.append(u); continue
        if not M[u]:
            not_sok.append(u); continue
        mv = sorted(M[u])
        qv = [x for x in mv if B[u].issubset(Npp[x])]
        if not qv:
            not_sok.append(u); continue
        if len(qv) == len(mv):
            sok.append(u); continue
        mat = [[1.0 if (x == v or v in out[x]) else 0.0 for x in qv] for v in mv]
        vcov, _ = solve_game_exact_approx(len(mv), len(qv), mat)
        if vcov >= 0.5 - 1e-9:
            sok.append(u)
        else:
            not_sok.append(u)
    mat = []
    for v in range(n):
        row = []
        for u in sok:
            if u == v or v in out[u]:
                row.append(1.0)
            elif u not in out[v]:
                row.append(0.5)
            else:
                row.append(0.0)
        mat.append(row)
    val, dw = solve_game_exact_approx(n, len(sok), mat)
    all_b_notsok = [u for u in not_sok if B[u] and B[u].issubset(set(not_sok))]
    return alpha_ok, b_cov_pairs, sok, not_sok, all_b_notsok, val, dw, B, M

# Build the 13-vertex co-bipartite 2-gadget graph!
# S1 = {0=u, 1=b', 2=x', 3=z', 4=y1', 5=y2', 6=y3'}
# S2 = {7=b, 8=x,  9=z,  10=y1, 11=y2, 12=y3}
n = 13
out = [set() for _ in range(n)]
def add(u, v): out[u].add(v)

# Gadget 1 in S2: {8=x, 9=z, 10=y1, 11=y2, 12=y3}
add(8, 9)
for y in [10, 11, 12]:
    add(9, y); add(y, 8)
add(10, 11); add(11, 12); add(12, 10)
# b=7 with S2: x->b, b->{z, y1, y2, y3}
add(8, 7)
for v in [9, 10, 11, 12]: add(7, v)

# Gadget 2 in S1: {2=x', 3=z', 4=y1', 5=y2', 6=y3'}
add(2, 3)
for y in [4, 5, 6]:
    add(3, y); add(y, 2)
add(4, 5); add(5, 6); add(6, 4)
# b'=1 with S1: x'->b', b'->{z', y1', y2', y3'}, b'->u
add(2, 1)
for v in [3, 4, 5, 6, 0]: add(1, v)
# u=0 with G2 in S1: u -> {2,3,4,5,6}
for v in [2, 3, 4, 5, 6]: add(0, v)

# Between S1 and S2:
# b=7 -> u=0; u non-adj to {8..12}; b=7 non-adj to {2..6}; b'=1 -> b=7; b'=1 -> {9,10,11,12}; b'=1 -> 8
add(7, 0)
add(1, 7)
for v in [8, 9, 10, 11, 12]: add(1, v)
# Between G2={2..6} and G1={8..12}: try random orientations to see if b_cov=0 & all_b_notsok>=1
rng = random.Random(42)
best = 1.0
for trial in range(200):
    out2 = [set(s) for s in out]
    for u in [2,3,4,5,6]:
        for v in [8,9,10,11,12]:
            st = rng.randrange(3)
            if st == 0: out2[u].add(v)
            elif st == 1: out2[v].add(u)
    alpha_ok, b_cov, sok, not_sok, abns, val, dw, B, M = analyze_digraph(n, out2)
    if trial == 0 or (len(b_cov) == 0 and len(abns) > 0 and val < best):
        if len(b_cov) == 0 and len(abns) > 0:
            best = val
        print(f"trial {trial}: alpha={alpha_ok}, b_cov={len(b_cov)}, not_sok={not_sok}, all_b_notsok={abns}, val={val:.6f}")
        if trial == 0:
            for u in not_sok:
                print(f"   u={u}: B={sorted(B[u])}, M={sorted(M[u])}")
