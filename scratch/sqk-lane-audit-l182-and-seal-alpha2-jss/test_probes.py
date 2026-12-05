import random
from fractions import Fraction

def exact_jss_lp(n, qks):
    m = len(qks)
    if m == 0:
        return False, None, None
    num_vars = m + 1 + 2*n
    num_rows = 1 + 2*n
    T = [[Fraction(0)]*(num_vars + 1) for _ in range(num_rows + 1)]
    for i in range(m):
        T[0][i] = Fraction(1)
    T[0][num_vars] = Fraction(1)
    basis = [0] + [m + 1 + v for v in range(n)] + [m + 1 + n + v for v in range(n)]
    for v in range(n):
        r = 1 + v
        for i, (Q, r1) in enumerate(qks):
            if (Q>>v)&1: T[r][i] = Fraction(1)
        T[r][m] = Fraction(1)
        T[r][m + 1 + v] = Fraction(1)
        T[r][num_vars] = Fraction(1)
        if (qks[0][0]>>v)&1:
            for c in range(num_vars + 1):
                T[r][c] -= T[0][c]
        r2 = 1 + n + v
        for i, (Q, r1) in enumerate(qks):
            if (r1>>v)&1: T[r2][i] = Fraction(-1)
        T[r2][m] = Fraction(1)
        T[r2][m + 1 + n + v] = Fraction(1)
        T[r2][num_vars] = Fraction(0)
        if (qks[0][1]>>v)&1:
            for c in range(num_vars + 1):
                T[r2][c] += T[0][c]
    T[num_rows][m] = Fraction(-1)
    for _ in range(5000):
        enter = -1
        for c in range(num_vars):
            if T[num_rows][c] < 0:
                enter = c; break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(num_rows):
            if T[r][enter] > 0:
                ratio = T[r][num_vars] / T[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return True, Fraction(1, 2), None
        piv = T[leave][enter]
        inv = Fraction(1) / piv
        row_l = T[leave]
        for c in range(num_vars + 1):
            row_l[c] *= inv
        for r in range(num_rows + 1):
            if r == leave: continue
            fac = T[r][enter]
            if fac != 0:
                row_r = T[r]
                for c in range(num_vars + 1):
                    row_r[c] -= fac * row_l[c]
        basis[leave] = enter
    sol = [Fraction(0)]*num_vars
    for r in range(num_rows):
        sol[basis[r]] = T[r][num_vars]
    y_val = sol[m]
    p_vals = sol[:m]
    return (y_val >= Fraction(1, 2)), y_val, p_vals

def get_qks(n, out, skip_reach=0):
    adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u]>>v)&1:
                adj[u] |= (1<<v)
                adj[v] |= (1<<u)
    need = ((1<<n) - 1) & ~skip_reach
    qks = []
    for S in range(1<<n):
        ok = True
        r1 = S
        for u in range(n):
            if (S>>u)&1:
                if adj[u] & S:
                    ok = False; break
                r1 |= out[u]
        if not ok: continue
        r2 = r1
        for u in range(n):
            if (r1>>u)&1: r2 |= out[u]
        if (r2 & need) == need:
            qks.append((S, r1))
    return qks

def check_jss_lp(n, out, skip_reach=0):
    qks = get_qks(n, out, skip_reach)
    ok, y_val, p_vals = exact_jss_lp(n, qks)
    return ok, y_val, p_vals, qks

# 1. Test SA candidate n=7
masks7 = [52, 41, 98, 69, 14, 88, 19]
ok, y_val, p_vals, qks = check_jss_lp(7, masks7)
print(f"SA n=7 candidate: #QKs={len(qks)}, JSS ok={ok}, max_y={y_val} (JSS iff >= 1/2)")
if p_vals:
    for i, pi in enumerate(p_vals):
        if pi > 0:
            Q, r1 = qks[i]
            print(f"  p={pi} Q={[v for v in range(7) if (Q>>v)&1]}")

# 2. Test S(H)-relaxed JSS on random digraphs WITH sources (n=2..7)
rng = random.Random(42)
fails = 0
tested = 0
for n in range(2, 8):
    for trial in range(200):
        out = [0]*n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.3:
                    out[u] |= (1<<v)
        indeg = [0]*n
        for u in range(n):
            for v in range(n):
                if (out[u]>>v)&1: indeg[v] += 1
        S = 0
        for v in range(n):
            if indeg[v] == 0: S |= (1<<v)
        if S == 0: continue
        tested += 1
        ok, y_val, p_vals, qks = check_jss_lp(n, out, skip_reach=S)
        if not ok:
            fails += 1
            if fails <= 5:
                print(f"FAIL S(H)-relaxed JSS! n={n}, S={bin(S)}, out={out}, max_y={y_val}")
print(f"S(H)-relaxed JSS random test: tested={tested}, fails={fails}")
