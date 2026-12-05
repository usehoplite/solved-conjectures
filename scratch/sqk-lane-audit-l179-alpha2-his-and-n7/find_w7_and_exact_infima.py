from fractions import Fraction
import random

def solve_exact_lp(nvars, A_le, b_le, A_eq, b_eq, c_obj):
    mle, meq = len(A_le), len(A_eq)
    m = mle + meq
    row_sign = [1]*m
    n_art = 0
    for i in range(mle):
        if b_le[i] < 0: row_sign[i] = -1; n_art += 1
    for i in range(meq):
        if b_eq[i] < 0: row_sign[mle+i] = -1
        n_art += 1
    ncols = nvars + mle + n_art
    T = [[Fraction(0)]*(ncols+1) for _ in range(m+1)]
    basis = [-1]*m
    cur_art = nvars + mle
    for i in range(mle):
        s = row_sign[i]
        for j in range(nvars): T[i][j] = Fraction(s) * A_le[i][j]
        T[i][nvars+i] = Fraction(s)
        T[i][ncols] = Fraction(s) * b_le[i]
        if s == 1: basis[i] = nvars+i
        else: T[i][cur_art] = Fraction(1); basis[i] = cur_art; cur_art += 1
    for i in range(meq):
        r = mle + i; s = row_sign[r]
        for j in range(nvars): T[r][j] = Fraction(s) * A_eq[i][j]
        T[r][ncols] = Fraction(s) * b_eq[i]
        T[r][cur_art] = Fraction(1); basis[r] = cur_art; cur_art += 1
    def pivot(pr, pc):
        inv = Fraction(1) / T[pr][pc]
        for j in range(ncols+1): T[pr][j] *= inv
        for i in range(m+1):
            if i == pr or T[i][pc] == 0: continue
            f = T[i][pc]
            for j in range(ncols+1): T[i][j] -= f * T[pr][j]
        basis[pr] = pc
    def run(active):
        while True:
            pc = -1
            for j in range(active):
                if T[m][j] < 0: pc = j; break
            if pc == -1: return True
            pr = -1; best_r = None
            for i in range(m):
                if T[i][pc] > 0:
                    r = T[i][ncols] / T[i][pc]
                    if best_r is None or r < best_r or (r == best_r and basis[i] < basis[pr]):
                        best_r = r; pr = i
            if pr == -1: return False
            pivot(pr, pc)
    if n_art > 0:
        for j in range(nvars+mle, ncols): T[m][j] = Fraction(1)
        for i in range(m):
            if basis[i] >= nvars+mle:
                for j in range(ncols+1): T[m][j] -= T[i][j]
        if not run(ncols) or -T[m][ncols] > 0: return None
        for i in range(m):
            if basis[i] >= nvars+mle:
                for j in range(nvars+mle):
                    if T[i][j] != 0: pivot(i, j); break
    T[m] = [Fraction(0)]*(ncols+1)
    for j in range(nvars): T[m][j] = Fraction(c_obj[j])
    for i in range(m):
        b = basis[i]
        if b < nvars and T[m][b] != 0:
            f = T[m][b]
            for j in range(ncols+1): T[m][j] -= f * T[i][j]
    if not run(nvars+mle): return None
    x = [Fraction(0)]*nvars
    for i in range(m):
        if basis[i] < nvars: x[basis[i]] = T[i][ncols]
    return (-T[m][ncols], x)

def lp_infimum(n, arcs, Istar, use_his, include_phi1):
    outm = [0]*n; inm = [0]*n
    for u, v in arcs: outm[u] |= (1<<v); inm[v] |= (1<<u)
    full = (1<<n)-1
    def cl(S):
        r = S
        for i in range(n):
            if (S>>i)&1: r |= outm[i]
        return r
    def r2(S): return cl(cl(S))
    adj = [outm[i] | inm[i] | (1<<i) for i in range(n)]
    iset = [1<<i for i in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if not ((adj[i]>>j)&1): iset.append((1<<i)|(1<<j))
    qks = [S for S in iset if r2(S) == full]
    qks1 = [Q for Q in qks if Q.bit_count() == 1]
    B = full & ~r2(Istar)
    A_le, b_le = [], []
    if use_his:
        for S in iset:
            op = cl(S) & ~S
            row = [Fraction(0)]*(n+1)
            for i in range(n):
                if (S>>i)&1: row[i] = Fraction(1)
                elif (op>>i)&1: row[i] = Fraction(-1)
            A_le.append(row); b_le.append(Fraction(0))
    cl_star = cl(Istar)
    for I in iset:
        if I == Istar: continue
        cl_I = cl(I)
        row = [Fraction(0)]*(n+1)
        for i in range(n):
            if (cl_I>>i)&1: row[i] += Fraction(1)
            if (cl_star>>i)&1: row[i] -= Fraction(1)
        A_le.append(row); b_le.append(Fraction(0))
    fam = [Q for Q in qks if Q & B]
    if include_phi1:
        for Q in qks1:
            if Q not in fam: fam.append(Q)
    for Q in fam:
        cQ = cl(Q)
        row = [Fraction(0)]*(n+1)
        for i in range(n):
            if (cQ>>i)&1: row[i] = Fraction(1)
        row[n] = Fraction(-1)
        A_le.append(row); b_le.append(Fraction(0))
    A_eq = [[Fraction(1)]*n + [Fraction(0)]]
    b_eq = [Fraction(1)]
    c_obj = [Fraction(0)]*n + [Fraction(1)]
    res = solve_exact_lp(n+1, A_le, b_le, A_eq, b_eq, c_obj)
    return res

arcs1 = [(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,9),(2,0),(2,6),(3,1),(3,2),(3,4),(3,5),(3,6),(3,8),(3,9),(4,1),(4,5),(4,6),(4,8),(4,9),(5,2),(5,4),(5,8),(5,9),(6,0),(6,5),(6,9),(7,3),(7,4),(7,5),(8,5),(8,6),(8,7),(9,6),(9,7),(9,8)]
r1 = lp_infimum(10, arcs1, (1<<0)|(1<<9), True, False)
print("W10_HIS_Bhit exact HIS LP infimum:", r1[0], "w=", r1[1][:10])

arcs2 = [(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,9),(2,0),(2,6),(3,1),(3,2),(3,4),(3,5),(3,6),(3,9),(4,1),(4,6),(4,8),(4,9),(5,2),(5,4),(5,8),(5,9),(6,0),(6,5),(6,9),(7,3),(7,4),(7,5),(8,5),(8,6),(8,7),(9,6),(9,7),(9,8)]
r2 = lp_infimum(10, arcs2, (1<<0)|(1<<9), True, True)
print("W10_HIS_PhiBhit exact HIS LP infimum:", r2[0], "w=", r2[1][:10])

# Also check the n=7 graph from analyze_tight_his.py!
arcs7 = [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,5),(3,6),(4,0),(5,0),(5,1),(5,2),(5,4),(5,6),(6,1),(6,2)]
r7_unc = lp_infimum(7, arcs7, 1<<0, False, False)
r7_his = lp_infimum(7, arcs7, 1<<0, True, False)
print("n=7 witness: unconstrained B(I*)_hit LP =", r7_unc[0], "HIS B(I*)_hit LP =", r7_his[0])
