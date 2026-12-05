import random
from fractions import Fraction

def is_indep(adj, S):
    for u in S:
        for v in S:
            if u != v and (adj[u] >> v) & 1:
                return False
    return True

def n_plus_closed(adj, S):
    m = 0
    for u in S:
        m |= (1 << u) | adj[u]
    return m

def is_qk(adj, n, S):
    if not is_indep(adj, S):
        return False
    m1 = n_plus_closed(adj, S)
    m2 = m1
    for u in range(n):
        if (m1 >> u) & 1:
            m2 |= adj[u]
    return m2 == (1 << n) - 1

def all_qks(adj, n):
    res = []
    def bt(idx, cur):
        if idx == n:
            if cur and is_qk(adj, n, cur):
                res.append(tuple(cur))
            return
        bt(idx + 1, cur)
        for u in cur:
            if ((adj[u] >> idx) & 1) or ((adj[idx] >> u) & 1):
                return
        bt(idx + 1, cur + [idx])
    bt(0, [])
    return res

def find_out_kernel(adj, verts):
    k = len(verts)
    if k == 0:
        return []
    vset = 0
    for u in verts:
        vset |= (1 << u)
    for mask in range(1, 1 << k):
        S = [verts[i] for i in range(k) if (mask >> i) & 1]
        if not is_indep(adj, S):
            continue
        cov = 0
        for u in S:
            cov |= (1 << u) | adj[u]
        if (cov & vset) == vset:
            return S
    return None

def is_1okp(adj, n):
    for mask in range(1, 1 << n):
        sub = [i for i in range(n) if (mask >> i) & 1]
        if find_out_kernel(adj, sub) is None:
            return False
    return True

def exact_simplex_max(c, A, b):
    m = len(A)
    n = len(c)
    rows = []
    rhs = []
    basis = []
    art_cols = []
    num_vars = n + m
    for i in range(m):
        row = [Fraction(v) for v in A[i]] + [Fraction(0)] * m
        bi = Fraction(b[i])
        if bi >= 0:
            row[n + i] = Fraction(1)
            rows.append(row)
            rhs.append(bi)
            basis.append(n + i)
        else:
            row = [-v for v in row]
            row[n + i] = Fraction(-1)
            rows.append(row)
            rhs.append(-bi)
            art_cols.append(i)
            basis.append(-1)
    num_art = len(art_cols)
    total_vars = num_vars + num_art
    for r in rows:
        r.extend([Fraction(0)] * num_art)
    for idx, i in enumerate(art_cols):
        col = num_vars + idx
        rows[i][col] = Fraction(1)
        basis[i] = col

    def pivot(T, B, pr, pc):
        piv = T[pr][pc]
        T[pr] = [v / piv for v in T[pr]]
        for r in range(len(T)):
            if r != pr and T[r][pc] != 0:
                f = T[r][pc]
                T[r] = [T[r][j] - f * T[pr][j] for j in range(len(T[r]))]
        B[pr] = pc

    def solve_tableau(T, B):
        m_rows = len(T) - 1
        cols = len(T[0]) - 1
        while True:
            pc = -1
            for j in range(cols):
                if T[-1][j] > 0:
                    pc = j
                    break
            if pc == -1:
                return "optimal"
            pr = -1
            best_ratio = None
            for i in range(m_rows):
                if T[i][pc] > 0:
                    ratio = T[i][-1] / T[i][pc]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and B[i] < B[pr]):
                        best_ratio = ratio
                        pr = i
            if pr == -1:
                return "unbounded"
            pivot(T, B, pr, pc)

    if num_art > 0:
        T = [rows[i] + [rhs[i]] for i in range(m)]
        obj = [Fraction(0)] * (total_vars + 1)
        for idx in range(num_art):
            obj[num_vars + idx] = Fraction(-1)
        for i in range(m):
            if basis[i] >= num_vars:
                for j in range(total_vars + 1):
                    obj[j] += T[i][j]
        T.append(obj)
        solve_tableau(T, basis)
        if T[-1][-1] < 0:
            return "infeasible", None, None
        for i in range(m):
            if basis[i] >= num_vars:
                for j in range(num_vars):
                    if T[i][j] != 0:
                        pivot(T, basis, i, j)
                        break
        T2 = [T[i][:num_vars] + [T[i][-1]] for i in range(m)]
    else:
        T2 = [rows[i][:num_vars] + [rhs[i]] for i in range(m)]

    obj2 = [Fraction(v) for v in c] + [Fraction(0)] * (m + 1)
    for i in range(m):
        if basis[i] < n and obj2[basis[i]] != 0:
            f = obj2[basis[i]]
            for j in range(num_vars + 1):
                obj2[j] -= f * T2[i][j]
    T2.append(obj2)
    st = solve_tableau(T2, basis)
    if st != "optimal":
        return st, None, None
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T2[i][-1]
    val = sum(Fraction(c[j]) * x[j] for j in range(n))
    return "optimal", val, x

def check_hdlottery_minus_v(adj, n, v, cap_v_half=False):
    qks = all_qks(adj, n)
    m = len(qks)
    c = [Fraction(0)] * m + [Fraction(1)]
    A = []
    b = []
    A.append([Fraction(1)] * m + [Fraction(0)]); b.append(Fraction(1))
    A.append([Fraction(-1)] * m + [Fraction(0)]); b.append(Fraction(-1))
    for u in range(n):
        if u != v or cap_v_half:
            row = [Fraction(1 if u in q else 0) for q in qks] + [Fraction(0)]
            A.append(row); b.append(Fraction(1, 2))
        if u != v:
            row = [Fraction(-1 if ((n_plus_closed(adj, q) >> u) & 1) else 0) for q in qks] + [Fraction(1)]
            A.append(row); b.append(Fraction(0))
        else:
            row = []
            for q in qks:
                in_q = Fraction(1, 2) if v in q else Fraction(0)
                in_np = Fraction(1) if any((adj[x] >> v) & 1 for x in q) else Fraction(0)
                row.append(-(in_q + in_np))
            row.append(Fraction(1))
            A.append(row); b.append(Fraction(0))
    st, val, x = exact_simplex_max(c, A, b)
    return st, val, x[:m] if x else None, qks

d4 = [0]*4
for u, v in [(0,1), (1,2), (2,3), (3,0), (3,1)]:
    d4[u] |= (1 << v)
print("=== D4 (0->1->2->3->0, 3->1) ===")
for v in range(4):
    st1, val1, _, _ = check_hdlottery_minus_v(d4, 4, v, cap_v_half=False)
    st2, val2, _, _ = check_hdlottery_minus_v(d4, 4, v, cap_v_half=True)
    print(f"  v={v}: HDLottery_-v (no cap on v) = {val1} ({st1}), WITH Pr[v in Q]<=1/2 = {val2} ({st2})")

rng = random.Random(197)
tested_1okp = 0
fail_no_cap = 0
fail_with_cap = 0
for trial in range(500):
    n = rng.randint(3, 6)
    p = rng.choice([0.25, 0.4, 0.55, 0.7])
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p:
                adj[u] |= (1 << v)
    has_in = 0
    for u in range(n):
        has_in |= adj[u]
    if has_in != (1 << n) - 1:
        continue
    if not is_1okp(adj, n):
        continue
    tested_1okp += 1
    for v in range(n):
        st1, val1, _, _ = check_hdlottery_minus_v(adj, n, v, cap_v_half=False)
        st2, val2, _, _ = check_hdlottery_minus_v(adj, n, v, cap_v_half=True)
        if st1 != "optimal" or val1 < Fraction(1, 2):
            fail_no_cap += 1
            print("FAIL 1-OKP (no cap):", n, adj, "v=", v, st1, val1)
        if st2 != "optimal" or val2 < Fraction(1, 2):
            fail_with_cap += 1
print(f"=== 1-OKP source-free: tested={tested_1okp}, fail_no_cap={fail_no_cap}, fail_with_cap={fail_with_cap} ===")
