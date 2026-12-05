import random
from fractions import Fraction

def make_digraph(n, arcs):
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out_adj[u].add(v)
            in_adj[v].add(u)
    return n, out_adj, in_adj

def is_sf(n, in_adj):
    return all(len(in_adj[v]) > 0 for v in range(n))

def is_sink_free(n, out_adj):
    return all(len(out_adj[v]) > 0 for v in range(n))

def is_sc(n, out_adj):
    for s in range(n):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in out_adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True

def closed_out(n, out_adj, S):
    res = set(S)
    for u in S:
        res |= out_adj[u]
    return res

def two_out(n, out_adj, S):
    c1 = closed_out(n, out_adj, S)
    return closed_out(n, out_adj, c1)

def is_indep(out_adj, S):
    S = set(S)
    for u in S:
        if out_adj[u] & S:
            return False
    return True

def is_qk(n, out_adj, S):
    return is_indep(out_adj, S) and len(two_out(n, out_adj, S)) == n

def is_out_kernel(n, out_adj, S):
    return is_indep(out_adj, S) and len(closed_out(n, out_adj, S)) == n

def all_qks(n, out_adj):
    out_m = [0] * n
    in_m = [0] * n
    for u in range(n):
        for v in out_adj[u]:
            out_m[u] |= (1 << v)
            in_m[v] |= (1 << u)
    adj_m = [out_m[u] | in_m[u] | (1 << u) for u in range(n)]
    full = (1 << n) - 1
    qks = []

    def dfs(idx, cur_mask, avail_mask):
        if idx == n:
            c1 = cur_mask
            m = cur_mask
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                c1 |= out_m[u]
                m ^= lb
            c2 = c1
            m = c1
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                c2 |= out_m[u]
                m ^= lb
            if c2 == full:
                qks.append(tuple(i for i in range(n) if (cur_mask >> i) & 1))
            return
        dfs(idx + 1, cur_mask, avail_mask)
        if (avail_mask >> idx) & 1:
            dfs(idx + 1, cur_mask | (1 << idx), avail_mask & ~adj_m[idx])

    dfs(0, 0, full)
    return qks

def exact_fsp_lp(n, out_adj, qks, fsp_star=False):
    m_q = len(qks)
    if m_q == 0:
        return None, None, None, None
    num_rows = n + 2
    col_t = m_q
    col_sv0 = m_q + 1
    col_ssz = m_q + n + 1
    num_vars = m_q + n + 2

    A = [[Fraction(0)] * num_vars for _ in range(num_rows)]
    b = [Fraction(0)] * num_rows
    for j, q in enumerate(qks):
        qset = set(q)
        c1 = closed_out(n, out_adj, qset)
        for v in range(n):
            if fsp_star:
                if v in qset:
                    A[v][j] = Fraction(-2)
                elif v in c1:
                    A[v][j] = Fraction(-1)
            else:
                if v in c1:
                    A[v][j] = Fraction(-1)
        A[n][j] = Fraction(len(q))
        A[n + 1][j] = Fraction(1)
    for v in range(n):
        A[v][col_t] = Fraction(1)
        A[v][col_sv0 + v] = Fraction(1)
        b[v] = Fraction(0)
    A[n][col_ssz] = Fraction(1)
    b[n] = Fraction(n, 2)
    b[n + 1] = Fraction(1)

    col_art = num_vars
    total_cols = num_vars + 1
    T = [row + [Fraction(0), b[i]] for i, row in enumerate(A)]
    T[n + 1][col_art] = Fraction(1)
    basis = [col_sv0 + v for v in range(n)] + [col_ssz, col_art]

    def pivot(tab, bas, r, c):
        piv = tab[r][c]
        row_r = [val / piv for val in tab[r]]
        tab[r] = row_r
        for i in range(len(tab)):
            if i != r and tab[i][c] != 0:
                fac = tab[i][c]
                tab[i] = [tab[i][j] - fac * row_r[j] for j in range(len(row_r))]
        bas[r] = c

    def simplex(tab, bas, obj_row_idx, max_cols):
        while True:
            enter = -1
            for j in range(max_cols):
                if tab[obj_row_idx][j] > 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(num_rows):
                aij = tab[i][enter]
                if aij > 0:
                    ratio = tab[i][-1] / aij
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and bas[i] < bas[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return False
            pivot(tab, bas, leave, enter)

    obj1 = [Fraction(0)] * (total_cols + 1)
    obj1[col_art] = Fraction(-1)
    for j in range(total_cols + 1):
        obj1[j] += T[n + 1][j]
    T.append(obj1)
    simplex(T, basis, num_rows, total_cols)
    if T[num_rows][-1] < 0:
        return None, None, None, None

    if col_art in basis:
        r = basis.index(col_art)
        for j in range(num_vars):
            if T[r][j] != 0:
                pivot(T, basis, r, j)
                break

    T2 = [row[:col_art] + [row[-1]] for row in T[:num_rows]]
    obj2 = [Fraction(0)] * (num_vars + 1)
    obj2[col_t] = Fraction(1)
    for i, bcol in enumerate(basis):
        if obj2[bcol] != 0:
            fac = obj2[bcol]
            for j in range(num_vars + 1):
                obj2[j] -= fac * T2[i][j]
    T2.append(obj2)
    simplex(T2, basis, num_rows, num_vars)

    sol = [Fraction(0)] * num_vars
    for i, bcol in enumerate(basis):
        sol[bcol] = T2[i][-1]
    t_opt = sol[col_t]
    weights = {qks[j]: sol[j] for j in range(m_q) if sol[j] > 0}
    dual_w = [-T2[num_rows][col_sv0 + v] for v in range(n)]
    dual_lam = -T2[num_rows][col_ssz]
    return t_opt, weights, dual_w, dual_lam

def build_P7():
    arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    return make_digraph(7, arcs)

def build_D15_SC():
    arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    for i in range(7):
        arcs.append((i, i + 7))
        arcs.append((i + 7, 14))
    arcs.append((14, 0))
    for i in range(1, 7):
        arcs.append((i, 14))
    return make_digraph(15, arcs)

if __name__ == "__main__":
    n15, out15, in15 = build_D15_SC()
    qks15 = all_qks(n15, out15)
    t15, w15, dw15, dl15 = exact_fsp_lp(n15, out15, qks15)
    print(f"D15_SC: SF={is_sf(n15,in15)}, sink_free={is_sink_free(n15,out15)}, SC={is_sc(n15,out15)}, #QKs={len(qks15)}, t*={t15}, E|Q|={sum(len(q)*p for q,p in w15.items())}")

    for j in range(7):
        cov_by = [i for i in [0, 1, 2, 5] if i == j or i in out15[j]]
        print(f"  sink {j+7}: min-covered by {cov_by} (count {len(cov_by)})")

    rng = random.Random(42)
    thmA_ok = 0
    thmA_fsp_star_ok = 0
    for trial in range(50):
        if trial < 25:
            nH, outH, inH = build_P7()
            k = rng.randint(1, 9)
        else:
            nH = rng.randint(3, 7)
            arcsH = [(u, v) for u in range(nH) for v in range(nH) if u != v and rng.random() < 0.4]
            nH, outH, inH = make_digraph(nH, arcsH)
            k = rng.randint(1, 8)
        n = k + nH
        arcs = [(u + k, v + k) for u in range(nH) for v in outH[u]]
        for h in range(k, n):
            kh = rng.randrange(k)
            arcs.append((kh, h))
            for x in range(k):
                if rng.random() < 0.25:
                    arcs.append((x, h))
        for x in range(k):
            hx = rng.randrange(k, n)
            arcs.append((hx, x))
            for h in range(k, n):
                if rng.random() < 0.25:
                    arcs.append((h, x))
        n, outD, inD = make_digraph(n, arcs)
        assert is_sf(n, inD)
        K = set(range(k))
        assert is_out_kernel(n, outD, K)
        Q2 = set()
        for h in range(k, n):
            kh = next(x for x in K if h in outD[x])
            Q2.add(kh)
        assert is_qk(n, outD, K) and is_qk(n, outD, Q2)
        assert len(K) + len(Q2) <= n
        assert len(closed_out(n, outD, K) | closed_out(n, outD, Q2)) == n
        thmA_ok += 1
        c1K = closed_out(n, outD, K)
        c1Q2 = closed_out(n, outD, Q2)
        fsp_star_ok = True
        for v in range(n):
            pv = Fraction((1 if v in K else 0) + (1 if v in Q2 else 0), 2)
            qv = Fraction((1 if (v in c1K and v not in K) else 0) + (1 if (v in c1Q2 and v not in Q2) else 0), 2)
            if 2 * pv + qv < 1:
                fsp_star_ok = False
        if fsp_star_ok:
            thmA_fsp_star_ok += 1
    print(f"Theorem A test: {thmA_ok}/50 Strong-P PASS, {thmA_fsp_star_ok}/50 FSP* PASS!")
