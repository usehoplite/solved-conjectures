from fractions import Fraction
from itertools import combinations, product

def is_acyclic(adj, mask):
    rem = mask
    while rem:
        found = 0
        m = rem
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if (adj[u] & rem) == 0:
                found |= lb
            m ^= lb
        if found == 0:
            return False
        rem ^= found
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

def lp_feasible_strict(n, ineqs):
    rows = []
    rows.append([Fraction(1)] * n + [Fraction(0)] + [Fraction(1)])
    for i in range(n):
        r = [Fraction(0)] * (n + 1)
        r[i] = Fraction(-1)
        r[n] = Fraction(1)
        rows.append(r + [Fraction(0)])
    for c, rhs in ineqs:
        r = [Fraction(-(c[i] - rhs)) for i in range(n)] + [Fraction(1)]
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

def test_support_n5():
    print("=== TEST |supp(w)| = 5 (ALL 59,049 ORIENTED 5-VERTEX DIGRAPHS) ===")
    n = 5
    full = (1 << n) - 1
    pairs = list(combinations(range(n), 2))
    survivors_v = 0
    survivors_is = 0
    example_surv = []
    for choices in product((0, 1, 2), repeat=len(pairs)):
        adj = [0] * n
        for (u, v), ch in zip(pairs, choices):
            if ch == 1:
                adj[u] |= (1 << v)
            elif ch == 2:
                adj[v] |= (1 << u)
        if any(adj[u] == 0 for u in range(n)):
            continue
        hi = [u for u in range(n) if bin(adj[u]).count("1") >= 2]
        if not hi:
            continue
        bad = False
        for i in range(len(hi)):
            for j in range(i + 1, len(hi)):
                if (adj[hi[i]] & adj[hi[j]]) == 0:
                    bad = True
                    break
            if bad:
                break
        if bad:
            continue
        ineqs_v = []
        for u in range(n):
            c = [0] * n
            c[u] = -1
            for v in range(n):
                if (adj[u] >> v) & 1:
                    c[v] = 1
            ineqs_v.append((c, Fraction(0)))
            rem = full ^ ((1 << u) | adj[u])
            if is_acyclic(adj, rem):
                c2 = [1 if (adj[u] >> v) & 1 else 0 for v in range(n)]
                ineqs_v.append((c2, Fraction(1, 2)))
        ok_v, w_v = lp_feasible_strict(n, ineqs_v)
        if not ok_v:
            continue
        survivors_v += 1
        ineqs_is = list(ineqs_v)
        for s in indep_sets(adj):
            if bin(s).count("1") == 1:
                continue
            np = nplus_closed(adj, s) ^ s
            c = [0] * n
            for v in range(n):
                if (s >> v) & 1:
                    c[v] = -1
                elif (np >> v) & 1:
                    c[v] = 1
            ineqs_is.append((c, Fraction(0)))
            rem = full ^ (s | np)
            if is_acyclic(adj, rem):
                c2 = [1 if (np >> v) & 1 else 0 for v in range(n)]
                ineqs_is.append((c2, Fraction(1, 2)))
        ok_is, w_is = lp_feasible_strict(n, ineqs_is)
        if ok_is:
            survivors_is += 1
            if len(example_surv) < 5:
                example_surv.append((tuple(adj), [str(x) for x in w_is]))
    print(f"n=5 survivors (v-peel + v-acyc-rem): {survivors_v}")
    print(f"n=5 survivors (IS-peel + IS-acyc-rem): {survivors_is}")
    for adj, w in example_surv:
        print("  example:", adj, "outdegs:", [bin(x).count("1") for x in adj], "w:", w)

test_support_n5()
