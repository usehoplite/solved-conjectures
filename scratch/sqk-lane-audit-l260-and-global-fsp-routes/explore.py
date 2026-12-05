from collections import deque
from fractions import Fraction
from itertools import combinations
import random

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj

def is_sf(n, adj):
    radj = in_adj(n, adj)
    return all(len(radj[u]) > 0 for u in range(n))

def is_sink_free(n, adj):
    return all(len(adj[u]) > 0 for u in range(n))

def is_oriented(n, adj):
    for u in range(n):
        for v in adj[u]:
            if u in adj[v]:
                return False
    return True

def is_sc(n, adj):
    for s in range(n):
        vis = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True

def compute_ASU(n, adj, u, radj=None):
    if radj is None:
        radj = in_adj(n, adj)
    A = {u} | adj[u]
    S = {x for x in range(n) if x not in A and radj[x].issubset(A)}
    U = {x for x in range(n) if x not in (A | S) and radj[x].issubset(A | S)}
    return A, S, U, len(S) - len(U)

def closed_out(adj, Q):
    cov = set(Q)
    for u in Q:
        cov |= adj[u]
    return cov

def is_indep_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        if adj[u] & Q:
            return False
    cov1 = closed_out(adj, Q)
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= adj[u]
    return len(cov2) == n

def all_indep_qks(n, adj):
    undir = [set(adj[u]) for u in range(n)]
    for u in range(n):
        for v in adj[u]:
            undir[v].add(u)
    res = []
    def bt(idx, cur, forbid):
        if idx == n:
            if cur and is_indep_qk(n, adj, cur):
                res.append(tuple(sorted(cur)))
            return
        bt(idx + 1, cur, forbid)
        if idx not in forbid:
            cur.append(idx)
            bt(idx + 1, cur, forbid | undir[idx] | {idx})
            cur.pop()
    bt(0, [], set())
    return res

def solve_fsp_lp(n, adj, qks):
    m = len(qks)
    if m == 0:
        return Fraction(0), {}, None, None
    covs = [closed_out(adj, Q) for Q in qks]
    sizes = [len(Q) for Q in qks]

    num_rows = n + 2
    idx_t = m
    idx_s = m + 1
    idx_ssize = m + 1 + n
    idx_art = m + 2 + n
    num_vars = m + 3 + n

    tab = [[Fraction(0)] * (num_vars + 1) for _ in range(num_rows)]
    for v in range(n):
        for i in range(m):
            if v in covs[i]:
                tab[v][i] = Fraction(-1)
        tab[v][idx_t] = Fraction(1)
        tab[v][idx_s + v] = Fraction(1)
        tab[v][-1] = Fraction(0)

    for i in range(m):
        tab[n][i] = Fraction(sizes[i])
    tab[n][idx_ssize] = Fraction(1)
    tab[n][-1] = Fraction(n, 2)

    for i in range(m):
        tab[n + 1][i] = Fraction(1)
    tab[n + 1][idx_art] = Fraction(1)
    tab[n + 1][-1] = Fraction(1)

    basis = [idx_s + v for v in range(n)] + [idx_ssize, idx_art]

    def pivot(r, c):
        pv = tab[r][c]
        row_r = tab[r]
        if pv != 1:
            for j in range(len(row_r)):
                row_r[j] /= pv
        for i in range(len(tab)):
            if i == r:
                continue
            f = tab[i][c]
            if f != 0:
                row_i = tab[i]
                for j in range(len(row_r)):
                    row_i[j] -= f * row_r[j]
        basis[r] = c

    def run_simplex(obj_coeffs, allowed_cols):
        while True:
            enter = -1
            for j in allowed_cols:
                rc = obj_coeffs[j]
                for r in range(num_rows):
                    if obj_coeffs[basis[r]] != 0 and tab[r][j] != 0:
                        rc -= obj_coeffs[basis[r]] * tab[r][j]
                if rc > 0:
                    enter = j
                    break
            if enter == -1:
                break
            leave = -1
            best_ratio = None
            for r in range(num_rows):
                a = tab[r][enter]
                if a > 0:
                    ratio = tab[r][-1] / a
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                        best_ratio = ratio
                        leave = r
            if leave == -1:
                raise RuntimeError("Unbounded LP")
            pivot(leave, enter)

    obj1 = [Fraction(0)] * num_vars
    obj1[idx_art] = Fraction(-1)
    run_simplex(obj1, list(range(num_vars)))

    val1 = sum(obj1[basis[r]] * tab[r][-1] for r in range(num_rows))
    if val1 < 0:
        return None, {}, None, None

    if idx_art in basis:
        r = basis.index(idx_art)
        for j in range(num_vars - 1):
            if tab[r][j] != 0:
                pivot(r, j)
                break

    obj2 = [Fraction(0)] * num_vars
    obj2[idx_t] = Fraction(1)
    run_simplex(obj2, list(range(num_vars - 1)))

    sol = [Fraction(0)] * num_vars
    for r in range(num_rows):
        sol[basis[r]] = tab[r][-1]
    t_star = sol[idx_t]
    mu = {qks[i]: sol[i] for i in range(m) if sol[i] > 0}
    dual_w = [sum(obj2[basis[r]] * tab[r][idx_s + v] for r in range(num_rows)) for v in range(n)]
    dual_lam = sum(obj2[basis[r]] * tab[r][idx_ssize] for r in range(num_rows))
    return t_star, mu, dual_w, dual_lam

# 1. Test D15_SC
def make_D15_SC():
    n = 15
    adj = [set() for _ in range(n)]
    for i in range(7):
        for step in (1, 2, 4):
            adj[i].add((i + step) % 7)
    for i in range(7):
        adj[i].add(i + 7)
    for j in range(7):
        adj[j + 7].add(14)
    adj[14].add(0)
    for i in range(1, 7):
        adj[i].add(14)
    return n, adj

n15, adj15 = make_D15_SC()
qks15 = all_indep_qks(n15, adj15)
t15, mu15, w15, lam15 = solve_fsp_lp(n15, adj15, qks15)
print(f"D15_SC: n={n15}, SF={is_sf(n15, adj15)}, sink_free={is_sink_free(n15, adj15)}, ori={is_oriented(n15, adj15)}, SC={is_sc(n15, adj15)}")
print(f"  #QKs={len(qks15)}, t*={t15}, lam={lam15}, |support|={len(mu15)}")
for Q, p in sorted(mu15.items()):
    print(f"    p={p}  Q={Q}  N^+[Q]={sorted(closed_out(adj15, Q))}")

# Check smallest support size for FSP (t >= 1/2, E|Q| <= n/2) on D15_SC!
for k in range(2, 4):
    found = None
    for comb in combinations(qks15, k):
        u = set()
        for Q in comb:
            u |= closed_out(adj15, Q)
        if len(u) < n15:
            continue
        tk, muk, _, _ = solve_fsp_lp(n15, adj15, list(comb))
        if tk is not None and tk >= Fraction(1, 2):
            found = (tk, muk)
            break
    print(f"  D15_SC support size {k}: {'FOUND t=' + str(found[0]) + ' ' + str(found[1]) if found else 'NONE'}")

# 2. Test U_split(7)
def make_U_split(p):
    n = 3 * p + 8
    adj = [set() for _ in range(n)]
    v0, v1a, v1b, u3 = 0, 1, 2, 3
    R = [4, 5, 6, 7]
    S0 = list(range(8, 8 + p))
    X4 = list(range(8 + p, 8 + 2 * p))
    W = list(range(8 + 2 * p, 8 + 3 * p))
    adj[v0].update([v1a, v1b])
    for s in S0:
        adj[v1a].add(s)
        adj[v1b].add(s)
        adj[s].add(u3)
    for j in range(p):
        adj[u3].add(X4[j])
        adj[X4[j]].add(W[j])
        adj[v1b].add(W[j])
        adj[W[j]].add(v0)
    for i in range(4):
        adj[R[i]].add(R[(i + 1) % 4])
        adj[R[i]].add(v0)
        adj[R[i]].add(v1a)
        adj[R[i]].add(v1b)
    return n, adj, (v0, v1a, v1b, u3, R, S0, X4, W)

n_test, adj_test, parts = make_U_split(7)
radj_test = in_adj(n_test, adj_test)
print(f"\nTest U_split(7) n={n_test}: SF={is_sf(n_test, adj_test)}, sink_free={is_sink_free(n_test, adj_test)}")
f_vals = [compute_ASU(n_test, adj_test, u, radj_test) for u in range(n_test)]
print("  min f:", min(x[3] for x in f_vals), "f(0):", f_vals[0][3])
for u in [0, 1, 2, 3, 4, 8, 15, 22]:
    print(f"  u={u}: f={f_vals[u][3]} (|S|={len(f_vals[u][1])}, |U|={len(f_vals[u][2])})")
