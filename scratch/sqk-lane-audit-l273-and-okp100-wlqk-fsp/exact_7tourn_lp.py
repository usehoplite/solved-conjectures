from fractions import Fraction
import itertools
import random

def is_trans(adj, mask):
    k = mask.bit_count()
    if k <= 2: return True
    seen = 0
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        d = (adj[v] & mask).bit_count()
        if (seen >> d) & 1: return False
        seen |= 1 << d
        m ^= lsb
    return True

def minimal_bad_sets_tourn(adj, n=7):
    full = (1 << n) - 1
    bads = set()
    def dfs(rem, bad):
        if is_trans(adj, rem):
            bads.add(bad)
            return
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            out_v = adj[v] & rem
            dfs(rem & ~(out_v | (1 << v)), bad | out_v)
            m ^= lsb
    dfs(full, 0)
    bads = sorted(bads, key=lambda x: x.bit_count())
    minimal = []
    for b in bads:
        if not any((mb & b) == mb for mb in minimal):
            minimal.append(b)
    return minimal

def canonical_tourn(adj, n=7):
    degs = [adj[i].bit_count() for i in range(n)]
    groups = {}
    for i, d in enumerate(degs):
        groups.setdefault(d, []).append(i)
    ordered_keys = sorted(groups.keys())
    group_perms = [list(itertools.permutations(groups[k])) for k in ordered_keys]
    best = None
    for combo in itertools.product(*group_perms):
        perm = [v for g in combo for v in g]
        code = []
        for i in range(n):
            u = perm[i]
            m = 0
            for j in range(n):
                if (adj[u] >> perm[j]) & 1:
                    m |= 1 << j
            code.append(m)
        t = tuple(code)
        if best is None or t < best:
            best = t
    return best

# Exact rational simplex for: min t s.t. A p <= t * 1, sum p = 1, p >= 0
# Equivalently: max sum y_j s.t. A y <= 1, y >= 0; then t* = 1 / (sum y_j) and p = y / (sum y_j)!
def exact_minmax_bad(bads, n=7):
    m = len(bads)
    # Standard form: max c^T y s.t. A y + s = 1, y >= 0, s >= 0
    # A is n x m with entries 0 or 1.
    # Initial BFS: y = 0, s = 1.
    # Tableau: (n + 1) rows, (m + n + 1) cols. Last col is RHS.
    # Row n is objective: maximize sum y_j => reduced costs = -1 for y_j, 0 for s_i.
    tab = [[Fraction(0)] * (m + n + 1) for _ in range(n + 1)]
    for i in range(n):
        for j in range(m):
            if (bads[j] >> i) & 1:
                tab[i][j] = Fraction(1)
        tab[i][m + i] = Fraction(1)
        tab[i][m + n] = Fraction(1)
    for j in range(m):
        tab[n][j] = Fraction(-1)
    basis = [m + i for i in range(n)]
    while True:
        # Bland's rule: first col with negative reduced cost
        enter = -1
        for j in range(m + n):
            if tab[n][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        # Ratio test
        leave = -1
        best_ratio = None
        for i in range(n):
            if tab[i][enter] > 0:
                r = tab[i][m + n] / tab[i][enter]
                if best_ratio is None or r < best_ratio or (r == best_ratio and basis[i] < basis[leave]):
                    best_ratio = r
                    leave = i
        assert leave != -1
        # Pivot
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for i in range(n + 1):
            if i != leave and tab[i][enter] != 0:
                f = tab[i][enter]
                tab[i] = [tab[i][k] - f * tab[leave][k] for k in range(m + n + 1)]
        basis[leave] = enter
    val = tab[n][m + n]  # max sum y_j
    t_star = Fraction(1) / val
    y = [Fraction(0)] * m
    for i in range(n):
        if basis[i] < m:
            y[basis[i]] = tab[i][m + n]
    p = [x / val for x in y]
    # Dual weights w_i = tab[n][m + i] / val
    w = [tab[n][m + i] / val for i in range(n)]
    return t_star, p, w

classes = {}
with open("scratch/sqk-lane-audit-l273-and-okp100-wlqk-fsp/t7_survivors.txt") as f:
    for line in f:
        parts = list(map(int, line.split()))
        adj = parts[:7]
        can = canonical_tourn(adj, 7)
        if can not in classes:
            classes[can] = [0, adj]
        classes[can][0] += 1

print("EXACT RATIONAL LP ON THE 4 SURVIVING 7-TOURNAMENT CLASSES:")
for idx, (can, (cnt, adj)) in enumerate(sorted(classes.items(), key=lambda kv: -kv[1][0])):
    degs = sorted(x.bit_count() for x in adj)
    bads = minimal_bad_sets_tourn(adj, 7)
    t_star, p, w = exact_minmax_bad(bads, 7)
    # Verify primal & dual
    for v in range(7):
        freq = sum(p[j] for j in range(len(bads)) if (bads[j] >> v) & 1)
        assert freq <= t_star
    for b in bads:
        wb = sum(w[v] for v in range(7) if (b >> v) & 1)
        assert wb >= t_star
    assert sum(p) == 1 and sum(w) == 1
    nz = [(bin(bads[j]), str(p[j])) for j in range(len(bads)) if p[j] > 0]
    print(f"  Class {idx+1}: count={cnt}, scores={degs}, adj={adj}")
    print(f"    EXACT t* (min max-bad-prob) = {t_star} (=> guaranteed cov = {1 - t_star})")
    print(f"    Primal support ({len(nz)} bad sets): {nz}")
    print(f"    Dual worst-case w: {[str(x) for x in w]}")
