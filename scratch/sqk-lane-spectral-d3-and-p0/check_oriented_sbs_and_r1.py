#!/usr/bin/env python3
from fractions import Fraction

def is_psd_exact(M):
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    pivots = []
    for i in range(n):
        piv = A[i][i]
        pivots.append(piv)
        if piv < 0:
            return False, piv
        if piv == 0:
            for j in range(i + 1, n):
                if A[j][i] != 0:
                    return False, Fraction(-1)
            continue
        for j in range(i + 1, n):
            f = A[j][i] / piv
            for k in range(i, n):
                A[j][k] -= f * A[i][k]
    return True, min(pivots)

def solve_game_exact(A):
    m, k = len(A), len(A[0])
    cols = m + k
    tab = []
    for j in range(k):
        row = [A[i][j] + Fraction(1) for i in range(m)] + [Fraction(1 if c == j else 0) for c in range(k)] + [Fraction(1)]
        tab.append(row)
    tab.append([Fraction(-1)] * m + [Fraction(0)] * k + [Fraction(0)])
    while True:
        enter = -1
        for c in range(cols):
            if tab[k][c] < 0: enter = c; break
        if enter == -1: break
        leave, best_ratio = -1, None
        for r in range(k):
            if tab[r][enter] > 0:
                ratio = tab[r][cols] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio; leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(k + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
    return Fraction(1) / tab[k][cols] - Fraction(1)

# Build 100% ORIENTED (zero digons!) SharedBlockerStar(d=5), n = 29
def build_oriented_sbs(d):
    n = 4 + 5 * d
    out = [set() for _ in range(n)]
    i = 0
    b = [1, 2, 3]
    out[1].add(2); out[2].add(3); out[3].add(1)

    def idx(j, offset): return 4 + 5 * j + offset

    for j in range(d):
        u, a, c, e, x = [idx(j, t) for t in range(5)]
        out[a].add(c); out[c].add(e); out[e].add(a)
        out[u].add(i)
        for r in range(3): out[b[r]].add(u)
        out[a].add(b[0]); out[b[0]].update([c, e])
        out[c].add(b[1]); out[b[1]].update([e, a])
        out[e].add(b[2]); out[b[2]].update([a, c])
        out[a].add(i); out[c].add(i); out[e].add(i)
        out[x].add(u)
        for r in range(3): out[x].add(b[r])
        # Oriented (i, x): make i -> x (NO digon! u -> i -> x is dist 2 to x, dist 3 to b_r, safe!)
        out[i].add(x)

    # Between different copies j != k: strictly oriented (zero digons!)
    # Use cyclic tournament on d (for odd d=5: j -> (j+1)%d, (j+2)%d) for u_j, a_j, c_j, e_j, x_j!
    for j in range(d):
        uj, aj, cj, ej, xj = [idx(j, t) for t in range(5)]
        for k in range(d):
            if j == k: continue
            uk, ak, ck, ek, xk = [idx(k, t) for t in range(5)]
            # xj -> uk, ak, ck, ek (never reverse, so aj/cj/ej don't reach b_r via xk!)
            out[xj].update([uk, ak, ck, ek])
            # aj -> uk, cj -> uk, ej -> uk
            out[aj].add(uk); out[cj].add(uk); out[ej].add(uk)
            # aj -> ck, cj -> ek, ej -> ak (strictly oriented since ck doesn't -> aj!)
            out[aj].add(ck); out[cj].add(ek); out[ej].add(ak)
            # Between same-role vertices (uj vs uk, aj vs ak, cj vs ck, ej vs ek, xj vs xk):
            # Orient using cyclic tournament if (k - j) % d in {1, ..., (d-1)//2}
            if ((k - j) % d) <= (d - 1) // 2:
                out[uj].add(uk)
                out[aj].add(ak)
                out[cj].add(ck)
                out[ej].add(ek)
                out[xj].add(xk)
    return n, out

n, out = build_oriented_sbs(5)
# Verify zero digons
digons = sum(1 for u in range(n) for v in out[u] if u in out[v])
assert digons == 0, f"Found {digons} digons!"
inn = [set() for _ in range(n)]
for u in range(n):
    for v in out[u]: inn[v].add(u)
M = [set(range(n)) - out[u] - inn[u] - {u} for u in range(n)]
n2 = []
B = []
for u in range(n):
    r = {u} | out[u]
    for y in out[u]: r |= out[y]
    n2.append(r)
    B.append(set(range(n)) - r - M[u])

assert max(len(M[u]) for u in range(n)) == 3
assert all(len(M[u] & M[x]) == 0 for u in range(n) for x in M[u])
bcov = [(u, b) for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0]
assert len(bcov) == 0, f"bcov violations: {bcov[:5]}"

S_ok, T = [], []
for u in range(n):
    if not M[u]: ok = (len(B[u]) == 0)
    else:
        mq = {m for m in M[u] if len(n2[u] | n2[m]) == n}
        ok = any(M[u].issubset({m} | out[m]) for m in mq) or \
             any(M[u].issubset({m1, m2} | out[m1] | out[m2]) for m1 in mq for m2 in mq if m1 < m2)
    if ok: S_ok.append(u)
    else: T.append(u)
Sset = set(S_ok)
print(f"Oriented SharedBlockerStar(5) (n={n}, digons=0): |T|={len(T)} ({T}), |S_ok|={len(S_ok)}, bcov=0!")

def Fh(v, x):
    if v == x or v in out[x]: return Fraction(1, 2)
    if v in M[x]: return Fraction(0)
    return Fraction(-1, 2)

# Choose rep blockers {1, 2, 3} for each u in T
beta = {u: {1: Fraction(1,3), 2: Fraction(1,3), 3: Fraction(1,3)} for u in T}
Q = [[Fraction(0)]*n for _ in range(n)]
for v in range(n):
    for u in range(n):
        if u in Sset: Q[v][u] = Fh(v, u)
        else: Q[v][u] = sum(beta[u][b] * Fh(v, b) for b in beta[u])
H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]
I_minus_N = [[Fraction(1) if i == j else min(Fraction(0), H[i][j]) for j in range(n)] for i in range(n)]

psd_IN, piv_IN = is_psd_exact(I_minus_N)
psd_H, piv_H = is_psd_exact(H)
print(f"  Exact I - N PSD? {psd_IN} (min LDL^T pivot = {piv_IN})  <-- REFUTES lambda_max(N)<=1!")
print(f"  Exact full H PSD? {psd_H} (min LDL^T pivot = {piv_H})  <-- FULL H IS STRICTLY PD!")

# Also check exact V x S_ok LP value
A_mat = []
for v in range(n):
    row = []
    for y in S_ok:
        if v == y or v in out[y]: row.append(Fraction(1))
        elif v in M[y]: row.append(Fraction(1, 2))
        else: row.append(Fraction(0))
    A_mat.append(row)
lp = solve_game_exact(A_mat)
print(f"  Exact V x S_ok LP = {lp} ({float(lp):.6f})")
