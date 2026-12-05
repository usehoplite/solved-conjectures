from fractions import Fraction

n = 10
arcs = [(0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,7), (1,9), (2,1), (2,3), (2,5), (2,6), (3,0), (3,9), (4,6), (4,7), (5,1), (5,4), (6,4), (6,5), (6,7), (6,8), (7,3), (7,8), (8,0), (8,3), (8,4), (8,5), (8,9), (9,2), (9,4), (9,6), (9,7)]
outm = [0]*n
for u,v in arcs: outm[u] |= (1<<v)
full = (1<<n)-1
def cl(S):
    r = S
    for i in range(n):
        if (S>>i)&1: r |= outm[i]
    return r
def r2(S):
    return cl(cl(S))

iset = [1<<i for i in range(n)]
for i in range(n):
    for j in range(i+1, n):
        if not ((outm[i]>>j)&1) and not ((outm[j]>>i)&1):
            iset.append((1<<i)|(1<<j))
qks = [S for S in iset if r2(S) == full]
Istar = 1<<1
B = full & ~r2(Istar)
print("B(I*) =", [i for i in range(n) if (B>>i)&1])
bhit_qks = [Q for Q in qks if Q & B]
print("Total QKs:", len(qks), "QKs hitting B(I*):", [[i for i in range(n) if (Q>>i)&1] for Q in bhit_qks])

# Check if we can perturb w to be STRICTLY positive, STRICTLY HIS-free, and I* STRICTLY unique max!
# Wait: since bhit_qks is EMPTY (or not?), let's see!
w = [Fraction(0), Fraction(0), Fraction(1,9), Fraction(1,3), Fraction(1,9), Fraction(0), Fraction(0), Fraction(1,9), Fraction(0), Fraction(1,3)]
print("w(N+[I*]) =", sum(w[i] for i in range(n) if (cl(Istar)>>i)&1))
print("max w(N+[I]) =", max(sum(w[i] for i in range(n) if (cl(I)>>i)&1) for I in iset))
print("max w(N+[Q]) over all QKs =", max(sum(w[i] for i in range(n) if (cl(Q)>>i)&1) for Q in qks))
print("Phi_QK =", max(sum(w[i] for i in range(n) if (cl(Q)>>i)&1) for Q in qks if r2(Q)==full))
# Wait: what is Phi_QK? In L171/L174/L179, Phi_QK = max over Q in QK(D) of w(N+[Q])? NO!
# Phi_QK = max_{v in V_QK} w(N+[v]) (1-QK coverage)! Let's check!
qks1 = [Q for Q in qks if Q.bit_count() == 1]
print("1-QKs:", [[i for i in range(n) if (Q>>i)&1] for Q in qks1])
print("Phi_1QK =", max((sum(w[i] for i in range(n) if (cl(Q)>>i)&1) for Q in qks1), default=0))
print("B_hit_QKs covs:", [( [i for i in range(n) if (Q>>i)&1], sum(w[i] for i in range(n) if (cl(Q)>>i)&1) ) for Q in bhit_qks])

# Check strict HIS-free feasibility with I* = {1} unique max via exact simplex!
def solve_exact_lp(nvars, A_le, b_le, A_eq, b_eq, c_obj):
    # Exact Fraction 2-phase simplex
    mle, meq = len(A_le), len(A_eq)
    m = mle + meq
    row_sign = [1]*m
    art_rows = []
    for i in range(mle):
        if b_le[i] < 0:
            row_sign[i] = -1
            art_rows.append(i)
    for i in range(meq):
        if b_eq[i] < 0: row_sign[mle+i] = -1
        art_rows.append(mle+i)
    n_art = len(art_rows)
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
        else:
            T[i][cur_art] = Fraction(1)
            basis[i] = cur_art; cur_art += 1
    for i in range(meq):
        r = mle + i
        s = row_sign[r]
        for j in range(nvars): T[r][j] = Fraction(s) * A_eq[i][j]
        T[r][ncols] = Fraction(s) * b_eq[i]
        T[r][cur_art] = Fraction(1)
        basis[r] = cur_art; cur_art += 1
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
                if T[m][j] < 0:
                    pc = j; break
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
                    if T[i][j] != 0:
                        pivot(i, j); break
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

# Maximize eps subject to:
#   sum w_i = 1
#   w_i >= eps
#   w(N+(S)) - w(S) >= eps for all IS S
#   w(N+[I*]) - w(N+[I]) >= eps for all IS I != I*
#   (and check max over 1-QKs!)
A_le, b_le = [], []
for i in range(n):
    row = [Fraction(0)]*(n+1)
    row[i] = Fraction(-1); row[n] = Fraction(1)
    A_le.append(row); b_le.append(Fraction(0))
for S in iset:
    op = cl(S) & ~S
    row = [Fraction(0)]*(n+1)
    for i in range(n):
        if (S>>i)&1: row[i] = Fraction(1)
        elif (op>>i)&1: row[i] = Fraction(-1)
    row[n] = Fraction(1)
    A_le.append(row); b_le.append(Fraction(0))
cl_star = cl(Istar)
for I in iset:
    if I == Istar: continue
    cl_I = cl(I)
    row = [Fraction(0)]*(n+1)
    for i in range(n):
        if (cl_I>>i)&1: row[i] += Fraction(1)
        if (cl_star>>i)&1: row[i] -= Fraction(1)
    row[n] = Fraction(1)
    A_le.append(row); b_le.append(Fraction(0))
A_eq = [[Fraction(1)]*n + [Fraction(0)]]
b_eq = [Fraction(1)]
c_obj = [Fraction(0)]*n + [Fraction(-1)] # maximize eps
res = solve_exact_lp(n+1, A_le, b_le, A_eq, b_eq, c_obj)
if res:
    eps = -res[0]
    w_strict = res[1][:n]
    print("STRICT HIS + unique I* max eps =", eps)
    print("w_strict =", w_strict)
    print("Phi_1QK(w_strict) =", max((sum(w_strict[i] for i in range(n) if (cl(Q)>>i)&1) for Q in qks1), default=0))
    print("max_QK(w_strict) =", max(sum(w_strict[i] for i in range(n) if (cl(Q)>>i)&1) for Q in qks))
else:
    print("Strict LP infeasible")
