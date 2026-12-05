from fractions import Fraction
from itertools import combinations, product, permutations

def is_oriented(adj):
    n = len(adj)
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                return False
    return True

def is_strongly_connected(adj):
    n = len(adj)
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                nxt ^= lb
        if vis != (1 << n) - 1:
            return False
    return True

def indep_sets(adj):
    n = len(adj)
    res = []
    for mask in range(1, 1 << n):
        ok = True
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if adj[u] & mask:
                ok = False
                break
            m ^= lb
        if ok:
            res.append(mask)
    return res

def nplus_closed(adj, mask):
    cov = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        cov |= adj[u]
        m ^= lb
    return cov

def npp_closed(adj, mask):
    c1 = nplus_closed(adj, mask)
    return nplus_closed(adj, c1)

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [m for m in indep_sets(adj) if npp_closed(adj, m) == full]

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    comp = [0] * n
    for u in range(n):
        comp[u] = (full ^ (1 << u)) & ~(adj[u] | in_adj[u])
    return comp

def king_pairs(adj):
    n = len(adj)
    comp = complement_adj(adj)
    qks = set(all_qks(adj))
    kd = set()
    for x in range(n):
        if (1 << x) in qks:
            kd.add(1 << x)
        nx = comp[x]
        m = nx
        while m:
            lb = m & -m
            k = lb.bit_length() - 1
            c1 = (1 << k) | (adj[k] & nx)
            c2 = c1
            t = c1
            while t:
                lb2 = t & -t
                u = lb2.bit_length() - 1
                c2 |= (adj[u] & nx)
                t ^= lb2
            if c2 == nx:
                pair = (1 << x) | (1 << k)
                if pair in qks:
                    kd.add(pair)
            m ^= lb
    return sorted(kd)

def exact_lp_minimax(n, cov_masks):
    m = len(cov_masks)
    tab = []
    for j, mask in enumerate(cov_masks):
        row = [Fraction(1 if (mask >> v) & 1 else 0) for v in range(n)]
        row += [Fraction(1 if i == j else 0) for i in range(m)]
        row.append(Fraction(1))
        tab.append(row)
    obj = [Fraction(-1) for _ in range(n)] + [Fraction(0) for _ in range(m)] + [Fraction(0)]
    tab.append(obj)
    basis = [n + j for j in range(m)]
    num_vars = n + m
    while True:
        enter = -1
        for c in range(num_vars):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][num_vars] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded"
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter
    val = tab[m][num_vars]
    w = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            w[basis[r]] = tab[r][num_vars] / val
    return Fraction(1) / val, w

def audit_g8_nokr():
    adj_g8 = [16, 68, 136, 34, 14, 87, 157, 59]
    n = 8
    print("=== 1. AUDIT G_8^{noKR} ===")
    print("oriented:", is_oriented(adj_g8), "SC:", is_strongly_connected(adj_g8))
    comp_g8 = complement_adj(adj_g8)
    print("complement adj:", [[v for v in range(n) if (comp_g8[u] >> v) & 1] for u in range(n)])
    iss = indep_sets(adj_g8)
    alpha = max(bin(m).count("1") for m in iss)
    print("alpha(D):", alpha, "Delta(D_bar):", max(bin(c).count("1") for c in comp_g8))

    qks = all_qks(adj_g8)
    kd = king_pairs(adj_g8)
    qk_covs = [nplus_closed(adj_g8, q) for q in qks]
    kd_covs = [nplus_closed(adj_g8, q) for q in kd]
    lp_qk, w_qk = exact_lp_minimax(n, qk_covs)
    lp_kd, w_kd = exact_lp_minimax(n, kd_covs)
    print("QK LP:", lp_qk, "w_qk:", [str(x) for x in w_qk])
    print("K(D) LP:", lp_kd, "w_kd:", [str(x) for x in w_kd])

    w_b = [Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    for name, w in [("w_qk", w_qk), ("w_B_unif", w_b)]:
        best = max(sum(w[v] for v in range(n) if (nplus_closed(adj_g8, s) >> v) & 1) for s in iss)
        maxs = [[v for v in range(n) if (s >> v) & 1] for s in iss
                if sum(w[v] for v in range(n) if (nplus_closed(adj_g8, s) >> v) & 1) == best]
        print(f"Under {name}: max IS cov = {best}, maximizers = {maxs}")
        for s_list in maxs:
            s_mask = sum(1 << v for v in s_list)
            u_mask = ((1 << n) - 1) ^ npp_closed(adj_g8, s_mask)
            print(f"  S={s_list}, U={[v for v in range(n) if (u_mask >> v) & 1]}")

    for b in [1, 2, 3]:
        pair = (1 << 0) | (1 << b)
        uncov = ((1 << n) - 1) ^ npp_closed(adj_g8, pair)
        print(f"Pair {{0,{b}}}: indep={pair in iss}, QK={pair in qks}, uncov={[v for v in range(n) if (uncov >> v) & 1]}")
    for v in [5, 6, 7]:
        m = 1 << v
        cov = sum(w_b[u] for u in range(n) if (nplus_closed(adj_g8, m) >> u) & 1)
        print(f"Singleton {{{v}}}: QK={m in qks}, in K(D)={m in kd}, cov(w_B)={cov}")

def lp_feasible_strict(n, ineqs):
    rows = []
    rows.append([Fraction(1)] * n + [Fraction(0)] + [Fraction(1)])
    for i in range(n):
        r = [Fraction(0)] * (n + 1)
        r[i] = Fraction(-1)
        r[n] = Fraction(1)
        rows.append(r + [Fraction(0)])
    for c in ineqs:
        r = [Fraction(-c[i]) for i in range(n)] + [Fraction(1)]
        rows.append(r + [Fraction(0)])
    m = len(rows)
    nv = n + 1
    tab = []
    for j, row in enumerate(rows):
        tab.append(row[:-1] + [Fraction(1 if i == j else 0) for i in range(m)] + [row[-1]])
    obj = [Fraction(0)] * n + [Fraction(-1)] + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = [nv + j for j in range(m)]
    tot = nv + m
    while True:
        enter = -1
        for c in range(tot):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][tot] / tab[r][enter]
                if best is None or ratio < best or (ratio == best and basis[r] < basis[leave]):
                    best = ratio
                    leave = r
        if leave == -1:
            return True, None
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(tot + 1)]
        basis[leave] = enter
    eps_val = tab[m][tot]
    if eps_val > 0:
        w = [Fraction(0)] * n
        for r in range(m):
            if basis[r] < n:
                w[basis[r]] = tab[r][tot]
        s = sum(w)
        w = [x / s for x in w]
        return True, w
    return False, None

def canonical_form(adj):
    n = len(adj)
    best = None
    for p in permutations(range(n)):
        inv = [0] * n
        for i, v in enumerate(p):
            inv[v] = i
        cadj = [0] * n
        for u in range(n):
            nu = inv[u]
            m = adj[u]
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                cadj[nu] |= (1 << inv[v])
                m ^= lb
        t = tuple(cadj)
        if best is None or t < best:
            best = t
    return best

def analyze_support_n4():
    print("\n=== 2. ALL 4-VERTEX ORIENTED DIGRAPHS: VERTEX-PEEL vs IS-PEEL IRREDUCIBLE ===")
    n = 4
    pairs = list(combinations(range(n), 2))
    seen_v = set()
    seen_is = set()
    for choices in product((0, 1, 2), repeat=len(pairs)):
        adj = [0] * n
        for (u, v), ch in zip(pairs, choices):
            if ch == 1:
                adj[u] |= (1 << v)
            elif ch == 2:
                adj[v] |= (1 << u)
        if any(adj[u] == 0 for u in range(n)):
            continue
        v_ineqs = []
        for u in range(n):
            c = [0] * n
            c[u] = -1
            for v in range(n):
                if (adj[u] >> v) & 1:
                    c[v] = 1
            v_ineqs.append(c)
        ok_v, w_v = lp_feasible_strict(n, v_ineqs)
        if not ok_v:
            continue
        cf = canonical_form(adj)
        if cf not in seen_v:
            seen_v.add(cf)
            edges = sum(bin(x).count("1") for x in cf)
            degs = sorted(bin(x).count("1") for x in cf)
            iss = indep_sets(list(cf))
            is_ineqs = []
            for s in iss:
                c = [0] * n
                np = nplus_closed(list(cf), s) ^ s
                for v in range(n):
                    if (s >> v) & 1:
                        c[v] = -1
                    elif (np >> v) & 1:
                        c[v] = 1
                is_ineqs.append(c)
            ok_is, w_is = lp_feasible_strict(n, is_ineqs)
            print(f"  v-peel-irred cf={cf}, edges={edges}, outdegs={degs}, IS-peel-irred={ok_is}, w_is={[str(x) for x in w_is] if w_is else None}")
            if ok_is:
                seen_is.add(cf)
    print(f"Total n=4 up to iso: v-peel-irred = {len(seen_v)}, IS-peel-irred = {len(seen_is)}")

audit_g8_nokr()
analyze_support_n4()
