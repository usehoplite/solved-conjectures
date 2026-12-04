from fractions import Fraction

def n1(n, adj, S):
    r = S
    for i in range(n):
        if (S >> i) & 1:
            r |= adj[i]
    return r

def is_indep(n, adj, S):
    for i in range(n):
        if (S >> i) & 1:
            if adj[i] & S:
                return False
    return True

def is_qk_in(n, adj, mask, S):
    if S == 0 or (S & ~mask): return False
    if not is_indep(n, adj, S): return False
    r1 = S
    for i in range(n):
        if (S >> i) & 1: r1 |= (adj[i] & mask)
    r2 = r1
    for i in range(n):
        if (r1 >> i) & 1: r2 |= (adj[i] & mask)
    return r2 == mask

def in_mask(n, adj, u):
    return sum((1 << v) for v in range(n) if (adj[v] >> u) & 1)

def nonadj_mask(n, adj, u):
    return ((1 << n) - 1) & ~((1 << u) | adj[u] | in_mask(n, adj, u))

def all_qks_in(n, adj, mask):
    verts = [i for i in range(n) if (mask >> i) & 1]
    res = []
    def rec(idx, cur):
        if idx == len(verts):
            if cur and is_qk_in(n, adj, mask, cur): res.append(cur)
            return
        v = verts[idx]
        rec(idx + 1, cur)
        if (adj[v] & cur) == 0 and (in_mask(n, adj, v) & cur) == 0:
            rec(idx + 1, cur | (1 << v))
    rec(0, 0)
    return res

def mcomp_qks(n, adj):
    full = (1 << n) - 1
    res = set()
    for u in range(n):
        Mu = nonadj_mask(n, adj, u)
        if Mu == 0:
            if is_qk_in(n, adj, full, 1 << u): res.add(1 << u)
        else:
            for qm in all_qks_in(n, adj, Mu):
                q = qm | (1 << u)
                if is_qk_in(n, adj, full, q): res.add(q)
    return sorted(res)

def dpruned_mcomp(n, adj):
    full = (1 << n) - 1
    mc = mcomp_qks(n, adj)
    pruned = set()
    for q in mc:
        sub = q
        while sub > 0:
            if is_qk_in(n, adj, full, sub):
                pruned.add(sub)
            sub = (sub - 1) & q
    res = [q for q in pruned if not any((p != q and (p & q) == p) for p in pruned)]
    return sorted(res)

def exact_simplex_min_max(M):
    m = len(M)
    n = len(M[0])
    for j in range(n):
        if all(M[i][j] == 0 for i in range(m)):
            w = [Fraction(0)] * n
            w[j] = Fraction(1)
            return Fraction(0), w
    cols = n + m + 1
    tab = []
    for i in range(m):
        row = [Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if j == i else 0) for j in range(m)] + [Fraction(1)]
        tab.append(row)
    tab.append([Fraction(-1)] * n + [Fraction(0)] * (m + 1))
    basis = list(range(n, n + m))
    while True:
        enter = next((j for j in range(n + m) if tab[m][j] < 0), -1)
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            if tab[i][enter] > 0:
                ratio = tab[i][cols - 1] / tab[i][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return Fraction(0), None
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for i in range(m + 1):
            if i != leave and tab[i][enter] != 0:
                f = tab[i][enter]
                tab[i] = [tab[i][j] - f * tab[leave][j] for j in range(cols)]
        basis[leave] = enter
    y = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            y[basis[i]] = tab[i][cols - 1]
    sy = sum(y)
    return Fraction(1) / sy, [x / sy for x in y]

def analyze(name, n, adj):
    full = (1 << n) - 1
    allq = all_qks_in(n, adj, full)
    mc = mcomp_qks(n, adj)
    dp = dpruned_mcomp(n, adj)
    print(f"=== {name} (n={n}) ===")
    print(f"  |all QKs|={len(allq)}, |M-Comp|={len(mc)}, |D-pruned M-Comp|={len(dp)}")
    print(f"  all QKs: {[ [i for i in range(n) if (q>>i)&1] for q in allq ]}")
    print(f"  M-Comp:  {[ [i for i in range(n) if (q>>i)&1] for q in mc ]}")
    print(f"  D-pruned:{[ [i for i in range(n) if (q>>i)&1] for q in dp ]}")
    M = [[1 if (n1(n, adj, q) >> j) & 1 else 0 for j in range(n)] for q in mc]
    val_wlqk, w_wlqk = exact_simplex_min_max(M)
    print(f"  val_MComp_WLQK = {val_wlqk} ({float(val_wlqk):.6f}), w = {[str(x) for x in w_wlqk]}")
    best_fsqk = Fraction(0)
    best_q0 = None
    best_w_fsqk = None
    for q0 in range(1, 1 << n):
        if not is_indep(n, adj, q0): continue
        if any((q & q0) == 0 for q in dp):
            continue
        verts = [i for i in range(n) if (q0 >> i) & 1]
        M2 = [[1 if not ((q >> v) & 1) else 0 for v in verts] for q in dp]
        v_comp, wf = exact_simplex_min_max(M2)
        val_f = Fraction(1) - v_comp
        if val_f > best_fsqk:
            best_fsqk = val_f
            best_q0 = verts
            best_w_fsqk = wf
    print(f"  val_DPruned_MComp_FSQK = {best_fsqk} ({float(best_fsqk):.6f}), Q0 = {best_q0}, w = {[str(x) for x in best_w_fsqk] if best_w_fsqk else None}")

# H6_Invisible_QK
adjH6 = [0]*6
for u, v in [(0,2),(2,4),(4,1),(1,3),(3,5),(5,0),(3,0),(2,1)]:
    adjH6[u] |= (1<<v)
analyze("H6_Invisible_QK", 6, adjH6)

# G6_U_empty
adjG6 = [0]*6
for u, outs in [(0,[3,4]), (1,[4,5]), (2,[3,5]), (3,[1,5]), (4,[2,3]), (5,[0,4])]:
    for v in outs: adjG6[u] |= (1<<v)
analyze("G6_U_empty", 6, adjG6)
