from fractions import Fraction
import random

def all_qks_alpha2(n, adj):
    full = (1 << n) - 1
    # precompute N^+[v] and reach2[v]
    np = [(1 << v) | adj[v] for v in range(n)]
    r2 = [0] * n
    for v in range(n):
        m = np[v]
        x = m
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            x |= adj[u]
            m ^= lsb
        r2[v] = x
    qks = []
    for v in range(n):
        if r2[v] == full:
            qks.append((1 << v, np[v]))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) == 0 and ((adj[v] >> u) & 1) == 0:
                if (r2[u] | r2[v]) == full:
                    qks.append(((1 << u) | (1 << v), np[u] | np[v]))
    return qks

def exact_wlqk(n, qks):
    # Maximize sum y_i s.t. A^T y <= 1, y >= 0
    m = len(qks)
    if m == 0:
        return Fraction(0), []
    cols = n + m
    T = []
    for j, (_, nplus) in enumerate(qks):
        row = [Fraction(1) if ((nplus >> i) & 1) else Fraction(0) for i in range(n)]
        row += [Fraction(1) if k == j else Fraction(0) for k in range(m)]
        row.append(Fraction(1))
        T.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    T.append(obj)
    basis = [n + j for j in range(m)]
    while True:
        enter = -1
        for c in range(cols):
            if T[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if T[r][enter] > 0:
                ratio = T[r][cols] / T[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(m + 1):
            if r != leave and T[r][enter] != 0:
                fac = T[r][enter]
                T[r] = [T[r][c] - fac * T[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    opt_sum_y = T[m][cols]
    t_opt = Fraction(1) / opt_sum_y
    y = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            y[basis[r]] = T[r][cols]
    w = [yi / opt_sum_y for yi in y]
    return t_opt, w

# Test: Is t_opt ALWAYS >= (n+1)/(2n) for S1 u S2?
# Wait: try hill-climbing on oriented S1 u S2 for n=6, 7, 8, 9!
rng = random.Random(12345)

def make_s1s2(n1, n2, p_miss=0.4):
    n = n1 + n2
    adj = [0] * n
    for u in range(n1):
        for v in range(u + 1, n1):
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    for u in range(n1, n):
        for v in range(u + 1, n):
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    for u in range(n1):
        for v in range(n1, n):
            r = rng.random()
            if r < p_miss: continue
            elif r < p_miss + (1 - p_miss)/2: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    return adj

for (n1, n2) in [(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)]:
    n = n1 + n2
    best_t = Fraction(2)
    best_adj = None
    best_w = None
    for restart in range(25):
        adj = make_s1s2(n1, n2, rng.choice([0.2, 0.35, 0.5, 0.7]))
        qks = all_qks_alpha2(n, adj)
        t, w = exact_wlqk(n, qks)
        for step in range(40):
            # mutate one arc or cross-pair
            cand = list(adj)
            if rng.random() < 0.4:
                # flip internal arc in S1 or S2
                if rng.random() < 0.5:
                    u, v = rng.sample(range(n1), 2)
                else:
                    u, v = rng.sample(range(n1, n), 2)
                if (cand[u] >> v) & 1:
                    cand[u] ^= (1 << v); cand[v] |= (1 << u)
                else:
                    cand[v] ^= (1 << u); cand[u] |= (1 << v)
            else:
                u = rng.randrange(n1)
                v = rng.randrange(n1, n)
                cand[u] &= ~(1 << v); cand[v] &= ~(1 << u)
                s = rng.randrange(3)
                if s == 1: cand[u] |= (1 << v)
                elif s == 2: cand[v] |= (1 << u)
            qks_c = all_qks_alpha2(n, cand)
            t_c, w_c = exact_wlqk(n, qks_c)
            if t_c <= t:
                adj, t, w = cand, t_c, w_c
        if t < best_t:
            best_t, best_adj, best_w = t, adj, w
    print(f"S1({n1}) u S2({n2}) [n={n}, (n+1)/(2n)={Fraction(n+1,2*n)} ({float(Fraction(n+1,2*n)):.4f})]: min t_opt = {best_t} ({float(best_t):.4f}), w={[str(x) for x in best_w]}")
    if best_t < Fraction(n + 1, 2 * n):
        print(f"  BELOW (n+1)/(2n)! adj={best_adj}")
