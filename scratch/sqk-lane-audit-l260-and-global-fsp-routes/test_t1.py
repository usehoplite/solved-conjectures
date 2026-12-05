from collections import deque
from fractions import Fraction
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

# 1. Test U_p^split
def build_U_split(p):
    n = 10 + 3 * p
    adj = [set() for _ in range(n)]
    v0, v1a, v1b, u3, u0, vx = 0, 1, 2, 3, 4, 5
    R = [6, 7, 8, 9]
    S = [10 + j for j in range(p)]
    F = [10 + p + j for j in range(p)]
    W = [10 + 2 * p + j for j in range(p)]

    for i in range(4):
        adj[R[i]].add(R[(i + 1) % 4])
        adj[R[i]].add(v0)
        adj[R[i]].add(v1a)
    adj[v0].add(v1a)
    adj[v0].add(v1b)
    adj[v1a].add(u3)
    adj[v1b].add(u3)
    adj[v1b].add(S[0])
    for j in range(p):
        adj[v1a].add(S[j])
        adj[v1b].add(W[j])
        adj[S[j]].add(u3)
        adj[u3].add(F[j])
        adj[F[j]].add(W[j])
        adj[F[j]].add(v1a)
        adj[W[j]].add(v0)
        adj[W[j]].add(v1a)
    adj[u3].add(v1a)
    adj[R[0]].add(u0)
    for j in range(p):
        adj[S[j]].add(u0)
    adj[u0].add(vx)
    adj[u0].add(v1a)
    adj[u0].add(v1b)
    adj[vx].add(v0)
    adj[vx].add(v1a)
    return n, adj, (v0, v1a, v1b, u3, u0, vx, R, S, F, W)

print("=== Test U_p^split ===")
for p in (7, 8):
    n, adj, parts = build_U_split(p)
    v0, v1a, v1b, u3, u0, vx, R, S, F, W = parts
    radj = in_adj(n, adj)
    fs = [compute_ASU(n, adj, u, radj)[3] for u in range(n)]
    print(f"U_{p}^split: n={n}, SF={is_sf(n, adj)}, sink_free={is_sink_free(n, adj)}, ori={is_oriented(n, adj)}")
    print(f"  f(0)={fs[0]}, min_f={min(fs)}, is_global_min={fs[0]==min(fs)}")
    print(f"  f(1a)={fs[v1a]}, f(1b)={fs[v1b]}, f(u3)={fs[u3]}, f(u0)={fs[u0]}, f(vx)={fs[vx]}")
    print(f"  f(R)={[fs[r] for r in R]}, f(S[:2])={[fs[s] for s in S[:2]]}, f(F[:2])={[fs[x] for x in F[:2]]}, f(W[:2])={[fs[w] for w in W[:2]]}")
    A0, S0, U0, f0 = compute_ASU(n, adj, 0, radj)
    assert S0 == set(S), f"S0 mismatch"
    s_both_all_empty = all(len(S0 & compute_ASU(n, adj, s1, radj)[1]) == 0 for s1 in S)
    print(f"  |S0|={len(S0)}, |U0|={len(U0)}, S_both_all_empty={s_both_all_empty}")

# 2. Search C9_fd
print("\n=== Search C9_fd ===")
rng = random.Random(123)
found_c9 = None
for trial in range(50000):
    n = 9
    adj = [set() for _ in range(n)]
    for i in range(3):
        k = rng.choice([1, 1, 2])
        cands = [(ds, j) for ds in range(3) for j in range(3) if not (ds == 0 and j == i)]
        for ds, j in rng.sample(cands, k):
            for r in range(3):
                adj[3*r + i].add(3*((r + ds) % 3) + j)
    if not (is_sf(n, adj) and is_sink_free(n, adj) and is_sc(n, adj)):
        continue
    radj = in_adj(n, adj)
    if all(compute_ASU(n, adj, i, radj)[3] >= len(adj[i]) for i in range(3)):
        print("Found C9_fd! ori=", is_oriented(n, adj))
        for u in range(n):
            A, S, U, f = compute_ASU(n, adj, u, radj)
            print(f"  u={u}: N+={sorted(adj[u])}, d+={len(adj[u])}, |S|={len(S)}, |U|={len(U)}, f={f}, f-d+={f-len(adj[u])}")
        found_c9 = adj
        break
if not found_c9:
    print("Not found in 3-symmetric random; trying general 9v...")
    for trial in range(30000):
        n = 9
        adj = [set() for _ in range(n)]
        # Build a 9-cycle + a few chords, or 3 C3's + chords
        for u in range(n):
            adj[u].add((u + 1) % n)
        for _ in range(rng.randint(1, 9)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v:
                adj[u].add(v)
        if not (is_sf(n, adj) and is_sink_free(n, adj) and is_sc(n, adj)):
            continue
        radj = in_adj(n, adj)
        if all(compute_ASU(n, adj, u, radj)[3] >= len(adj[u]) for u in range(n)):
            print("Found general C9_fd! ori=", is_oriented(n, adj))
            for u in range(n):
                A, S, U, f = compute_ASU(n, adj, u, radj)
                print(f"  u={u}: N+={sorted(adj[u])}, d+={len(adj[u])}, |S|={len(S)}, |U|={len(U)}, f={f}")
            found_c9 = adj
            break

# 3. Implement L-Pure and L-Seed-S_v and find W7_Pure & W10_PureSeed
def nif_peel(n, adj, B):
    rem = set(range(n)) - set(B)
    I, J, W = set(), set(), set()
    while True:
        srcs = [x for x in rem if not any(y in rem and x in adj[y] for y in rem)]
        if not srcs:
            break
        iso = [x for x in srcs if not (adj[x] & rem)]
        if iso:
            for x in iso:
                W.add(x)
                rem.remove(x)
        else:
            s = min(srcs)
            I.add(s)
            ns = adj[s] & rem
            J |= ns
            rem -= ({s} | ns)
    return I, J, W, rem

def induced_qks(n, adj, R):
    if not R:
        return [()]
    R_list = sorted(R)
    idx_map = {v: i for i, v in enumerate(R_list)}
    m = len(R_list)
    sub_adj = [{idx_map[w] for w in adj[v] if w in R} for v in R_list]
    sub_qks = all_indep_qks(m, sub_adj)
    return [tuple(R_list[i] for i in Q) for Q in sub_qks]

def lift_from_B(n, adj, v, seed, B):
    radj = in_adj(n, adj)
    I, J, W, R = nif_peel(n, adj, B)
    qks_out = set()
    for QR in induced_qks(n, adj, R):
        Qpart = set(seed) | I | set(QR)
        if Qpart & radj[v]:
            Q = set(Qpart)
        else:
            if not (Qpart & (adj[v] | radj[v])):
                Q = Qpart | {v}
            else:
                Q = set(Qpart)
        cov1 = closed_out(adj, Q)
        cov2 = set(cov1)
        for u in cov1:
            cov2 |= adj[u]
        W_bad = W - cov2
        Q |= W_bad
        if is_indep_qk(n, adj, Q):
            qks_out.add(tuple(sorted(Q)))
    return qks_out

def get_L_pure_and_seed(n, adj):
    radj = in_adj(n, adj)
    pure = set()
    seed = set()
    for v in range(n):
        if not adj[v]:
            continue
        Av, Sv, Uv, fv = compute_ASU(n, adj, v, radj)
        pure |= lift_from_B(n, adj, v, set(), Av)
        B2 = Av | Sv | (set().union(*(adj[s] for s in Sv)) if Sv else set())
        seed |= lift_from_B(n, adj, v, Sv, B2)
    return sorted(pure), sorted(pure | seed)

print("\n=== Search W7_Pure (7v ori SC sink-free SF with L-Pure t* < 1/2) ===")
for trial in range(5000):
    n = 7
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            r = rng.random()
            if r < 0.35:
                adj[u].add(v)
            elif r < 0.70:
                adj[v].add(u)
    if not (is_sf(n, adj) and is_sink_free(n, adj) and is_sc(n, adj)):
        continue
    pure, both = get_L_pure_and_seed(n, adj)
    t_p, mu_p, w_p, lam_p = solve_fsp_lp(n, adj, pure)
    if t_p is not None and t_p < Fraction(1, 2):
        t_b, _, _, _ = solve_fsp_lp(n, adj, both)
        all_qks = all_indep_qks(n, adj)
        t_all, _, _, _ = solve_fsp_lp(n, adj, all_qks)
        print(f"Found W7_Pure! t_pure={t_p}, t_both={t_b}, t_all={t_all}, dual_w={w_p}, lam={lam_p}")
        print("  adj:", [(u, sorted(adj[u])) for u in range(n)])
        break
