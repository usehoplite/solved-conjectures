#!/usr/bin/env python3
from fractions import Fraction

def solve_game_exact(A):
    m = len(A)
    k = len(A[0])
    cols = m + k
    tab = []
    for j in range(k):
        row = [A[i][j] + Fraction(1) for i in range(m)] + [Fraction(1 if c == j else 0) for c in range(k)] + [Fraction(1)]
        tab.append(row)
    tab.append([Fraction(-1)] * m + [Fraction(0)] * k + [Fraction(0)])
    while True:
        enter = -1
        for c in range(cols):
            if tab[k][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(k):
            if tab[r][enter] > 0:
                ratio = tab[r][cols] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(k + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
    return Fraction(1) / tab[k][cols] - Fraction(1)

# 1. Build AllBlockersInT (n=20) with {11, 17, 18} as C_3: 11->17->18->11
n2 = 20
out2 = [set() for _ in range(n2)]
non_edges = set()
for u0, ms in [(0,[1,2,3]), (18,[1,2,3]), (4,[6,7,8]), (11,[6,7,8]), (5,[12,13,14]), (17,[12,13,14])]:
    for m in ms:
        non_edges.add((min(u0,m), max(u0,m)))

def add_arc(u, v):
    assert (min(u,v), max(u,v)) not in non_edges
    out2[u].add(v)

for a,b,c in [(1,2,3), (6,7,8), (12,13,14)]:
    add_arc(a,b); add_arc(b,c); add_arc(c,a)

# 0's blockers: 4, 5
add_arc(4,0); add_arc(5,0)
add_arc(1,4); add_arc(4,2); add_arc(4,3)
add_arc(2,5); add_arc(5,3); add_arc(5,1)
for v in [6, 7, 12, 13, 19]: add_arc(0, v)
for v in [8, 9, 10, 11, 14, 15, 16, 17, 18]: add_arc(v, 0)

# 4's blockers: 9, 10
add_arc(9,4); add_arc(10,4)
add_arc(6,9); add_arc(9,7); add_arc(9,8)
add_arc(7,10); add_arc(10,8); add_arc(10,6)

# 5's blockers: 15, 16
add_arc(15,5); add_arc(16,5)
add_arc(12,15); add_arc(15,13); add_arc(15,14)
add_arc(13,16); add_arc(16,14); add_arc(16,12)

# 19 -> 11, 17, 18 and 4->19, 5->19
for v in [11, 17, 18]: add_arc(19, v)
add_arc(4, 19); add_arc(5, 19)

# C_3 on helpers {11, 17, 18}!
add_arc(11, 17); add_arc(17, 18); add_arc(18, 11)

for helper, excl in [(11, {6,7,8}), (17, {12,13,14}), (18, {1,2,3})]:
    for v in range(n2):
        if v != helper and v not in excl and helper not in out2[v] and v not in out2[helper]:
            add_arc(helper, v)

for b in [9, 10, 15, 16, 4, 5]:
    for v in range(n2):
        if v != b and (min(b,v), max(b,v)) not in non_edges and v not in out2[b] and b not in out2[v]:
            add_arc(b, v)

for u_i in range(n2):
    for v_i in range(u_i + 1, n2):
        if (u_i, v_i) not in non_edges and v_i not in out2[u_i] and u_i not in out2[v_i]:
            add_arc(u_i, v_i)

# Verify ALL properties!
inn = [set() for _ in range(n2)]
digons = 0
for u in range(n2):
    for v in out2[u]:
        inn[v].add(u)
        if u in out2[v]: digons += 1
M = [set(range(n2)) - out2[u] - inn[u] - {u} for u in range(n2)]
n2r = []
B = []
for u in range(n2):
    r = {u} | out2[u]
    for y in out2[u]: r |= out2[y]
    n2r.append(r)
    B.append(set(range(n2)) - r - M[u])

max_M = max(len(M[u]) for u in range(n2))
alpha_ok = all(len(M[u] & M[x]) == 0 for u in range(n2) for x in M[u])
bcov_viol = [(u, b) for u in range(n2) for b in B[u] if len(M[u] & inn[b]) == 0]
S_ok, T = [], []
for u in range(n2):
    if not M[u]: ok = (len(B[u]) == 0)
    else:
        mq = {m for m in M[u] if len(n2r[u] | n2r[m]) == n2}
        ok = any(M[u].issubset({m} | out2[m]) for m in mq) or \
             any(M[u].issubset({m1, m2} | out2[m1] | out2[m2]) for m1 in mq for m2 in mq if m1 < m2)
    if ok: S_ok.append(u)
    else: T.append(u)

Sset, Tset = set(S_ok), set(T)
print(f"=== W20_AllBlockersInT (n={n2}, digons={digons//2}) ===")
print(f"  max|M|={max_M}, alpha<=2: {alpha_ok}, bcov_viol={len(bcov_viol)} {bcov_viol}")
print(f"  T={T}, |S_ok|={len(S_ok)}")
for u in T:
    print(f"    u={u}: M={sorted(M[u])}, B(u)={sorted(B[u])}, B(u) cap S_ok={sorted(B[u] & Sset)}, B(u) cap T={sorted(B[u] & Tset)}")

if max_M <= 3 and alpha_ok and len(bcov_viol) == 0:
    A_mat = []
    for v in range(n2):
        row = []
        for y in S_ok:
            if v == y or v in out2[y]: row.append(Fraction(1))
            elif v in M[y]: row.append(Fraction(1, 2))
            else: row.append(Fraction(0))
        A_mat.append(row)
    lp = solve_game_exact(A_mat)
    print(f"  >>> EXACT V x S_ok LP = {lp} ({float(lp):.6f}) <<<")
