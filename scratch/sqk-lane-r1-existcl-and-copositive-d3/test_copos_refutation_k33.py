from fractions import Fraction

def solve_game_exact(A):
    m, k = len(A), len(A[0])
    cols = m + k
    tab = []
    for j in range(k):
        row = ([A[i][j] + Fraction(1) for i in range(m)]
               + [Fraction(1 if c == j else 0) for c in range(k)]
               + [Fraction(1)])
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
        leave, best_ratio = -1, None
        for r in range(k):
            if tab[r][enter] > 0:
                ratio = tab[r][cols] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    leave = r
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(k + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
    return Fraction(1) / tab[k][cols] - Fraction(1)

n = 30
out = [set() for _ in range(n)]
non_edges = set()

def add_ne(u, v):
    non_edges.add((min(u, v), max(u, v)))

for u, ms, h in [(0, [3, 4, 5], 24), (1, [6, 7, 8], 25), (2, [9, 10, 11], 26)]:
    for m in ms:
        add_ne(u, m)
        add_ne(h, m)
for x in [12, 13, 14]:
    for y in [18, 19, 20]: add_ne(x, y)
for x in [15, 16, 17]:
    for y in [21, 22, 23]: add_ne(x, y)

def add_arc(u, v):
    assert u != v
    assert (min(u, v), max(u, v)) not in non_edges, f"non-edge ({u},{v})"
    assert u not in out[v], f"conflict {v}->{u} vs {u}->{v}"
    out[u].add(v)

def try_add(u, v):
    if u == v or (min(u, v), max(u, v)) in non_edges or u in out[v] or v in out[u]:
        return
    out[u].add(v)

# 1. 3-cycles on M(0), M(1), M(2) AND on Y1={18,19,20}, Y2={21,22,23}
for a, b, c in [(3, 4, 5), (6, 7, 8), (9, 10, 11), (18, 19, 20), (21, 22, 23)]:
    add_arc(a, b); add_arc(b, c); add_arc(c, a)

# 2. Core blocker specs
for ut, (m0, m1, m2), x1, x2 in [
    (0, [3, 4, 5], 12, 13),
    (1, [6, 7, 8], 14, 15),
    (2, [9, 10, 11], 16, 17),
]:
    add_arc(x1, ut); add_arc(x2, ut)
    add_arc(m0, x1); add_arc(x1, m1); add_arc(x1, m2)
    add_arc(m1, x2); add_arc(x2, m2); add_arc(x2, m0)

# 3. Transitive on {0, 1, 2} + disjoint blocker orientations + Y arcs
add_arc(0, 1); add_arc(0, 2); add_arc(1, 2)
for x in [14, 15, 16, 17]: add_arc(0, x)
for x in [16, 17]: add_arc(1, x)
for x in [12, 13]: add_arc(x, 1); add_arc(x, 2)
for x in [14, 15]: add_arc(x, 2)
for u in [0, 1, 2]:
    for y in range(18, 24):
        add_arc(u, y)

# 4. Blockers beat all out-neighbors of their u
for x in [12, 13]:
    for v in [14, 15, 16, 17, 21, 22, 23]: add_arc(x, v)
for x in [14, 15]:
    for v in [16, 17]: add_arc(x, v)
for y in [21, 22, 23]: add_arc(14, y)
for y in [18, 19, 20]: add_arc(15, y)
for x in [16, 17]:
    for y in [18, 19, 20]: add_arc(x, y)

# 5. Routing helpers 28 (for 1) and 29 (for 2)
add_arc(1, 28)
for v in [0, 12, 13]: add_arc(28, v)
for v in [14, 15, 16, 17]: add_arc(v, 28)
for v in range(3, 12): try_add(28, v)

add_arc(2, 29)
for v in [0, 1, 12, 13, 14, 15]: add_arc(29, v)
for v in [16, 17]: add_arc(v, 29)
for v in range(3, 12): try_add(29, v)
add_arc(28, 29)
add_arc(28, 2)

# 6. Hub 27 + M-helpers {24, 25, 26}
for v in list(range(24)) + [28, 29]:
    try_add(v, 27)
for h in [24, 25, 26]:
    add_arc(27, h)
add_arc(24, 25); add_arc(25, 26); add_arc(26, 24)
for h in [24, 25, 26]:
    for v in list(range(24)) + [28, 29]:
        try_add(h, v)

# 7. Y = {18..23} beat all M-sets {3..11} and 28, 29
for y in range(18, 24):
    for v in list(range(3, 12)) + [28, 29]:
        try_add(y, v)

# 8. Blockers {12..17} beat all other M-sets {3..11}
for x in range(12, 18):
    for m in range(3, 12):
        try_add(x, m)

# 9. FIX: 0 -> {6..11}, 1 -> {9..11}, and {3,4,5} -> {1, 2}, {6,7,8} -> {2} (so M(1) can't reach 14,15 via 0, and M(2) can't reach 16,17 via 0,1!)
for m in range(6, 12): add_arc(0, m)
for m in range(9, 12): add_arc(1, m)
for m in [3, 4, 5]: add_arc(m, 1); add_arc(m, 2)
for m in [6, 7, 8]: add_arc(m, 2)

# 10. Remaining pairs
for i in range(n):
    for j in range(i + 1, n):
        try_add(i, j)

# Analyze!
inn = [set() for _ in range(n)]
for u in range(n):
    for v in out[u]:
        assert u not in out[v]
        inn[v].add(u)
M = [set(range(n)) - out[u] - inn[u] - {u} for u in range(n)]
n2, B = [], []
for u in range(n):
    r = {u} | out[u]
    for y in out[u]: r |= out[y]
    n2.append(r)
    B.append(set(range(n)) - r - M[u])

max_m = max(len(M[u]) for u in range(n))
tri_ne = any(len(M[u] & M[x]) > 0 for u in range(n) for x in M[u])
bcov_viols = [(u, b) for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0]
S_ok, T = [], []
for u in range(n):
    if not M[u]: ok = (len(B[u]) == 0)
    else:
        mq = {m for m in M[u] if len(n2[u] | n2[m]) == n}
        ok = (any(M[u].issubset({m} | out[m]) for m in mq) or
              any(M[u].issubset({m1, m2} | out[m1] | out[m2]) for m1 in mq for m2 in mq if m1 < m2))
    if ok: S_ok.append(u)
    else: T.append(u)

print(f"n={n}, digons=0, max|M|={max_m}, tri_ne={tri_ne}, bcov_viols={len(bcov_viols)}")
print(f"T = {T} (|S_ok| = {len(S_ok)})")
for u in T:
    print(f"  B({u}) = {sorted(B[u])} (all in S_ok: {B[u].issubset(set(S_ok))})")

assert not bcov_viols and T == [0, 1, 2]
Sset = set(S_ok)
def Fh(v, x):
    if v == x or v in out[x]: return Fraction(1, 2)
    if v in M[x]: return Fraction(0)
    return Fraction(-1, 2)
Q = [[Fh(v, u) if u in Sset else sum(Fh(v, b) for b in B[u]) / len(B[u])
      for u in range(n)] for v in range(n)]
H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]
w = [Fraction(0)] * n
for u in [0, 1, 2]: w[u] = Fraction(4)
for y in range(18, 24): w[y] = Fraction(3)
val = sum(w[i] * H[i][j] * w[j] for i in range(n) for j in range(n))
print(f"\n!!! EXACT w^T H w = {val} (at w_T=(4,4,4), w_Y=(3^6), w >= 0) !!!")
assert val == Fraction(-6)

# Also compute exact V x S_ok LP value!
A_mat = [[Fraction(1) if (v == y or v in out[y]) else (Fraction(1, 2) if v in M[y] else Fraction(0))
          for y in S_ok] for v in range(n)]
lp_val = solve_game_exact(A_mat)
print(f"Exact V x S_ok LP value = {lp_val} ({float(lp_val):.6f}) > 1/2 !")
assert lp_val > Fraction(1, 2)
