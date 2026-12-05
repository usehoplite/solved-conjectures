from fractions import Fraction
import itertools

def has_out_kernel(adj, mask, n):
    if mask == 0: return True
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    sym = [0]*n
    for u in verts:
        sym[u] = (1 << u) | (adj[u] & mask)
        for v in verts:
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    def bt(idx, forbid, cov):
        if cov == mask: return True
        if idx == k: return False
        v = verts[idx]
        if not ((forbid >> v) & 1):
            if bt(idx + 1, forbid | sym[v], cov | (1 << v) | (adj[v] & mask)):
                return True
        return bt(idx + 1, forbid, cov)
    return bt(0, 0, 0)

def is_okp(adj, mask, n):
    sub = mask
    while sub:
        if not has_out_kernel(adj, sub, n):
            return False
        sub = (sub - 1) & mask
    return True

def indep_sets(adj, mask, n):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    sym = [0]*n
    for u in verts:
        sym[u] = (1 << u) | (adj[u] & mask)
        for v in verts:
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    res = []
    def bt(idx, cur, forbid):
        if idx == k:
            if cur: res.append(cur)
            return
        v = verts[idx]
        if not ((forbid >> v) & 1):
            bt(idx + 1, cur | (1 << v), forbid | sym[v])
        bt(idx + 1, cur, forbid)
    bt(0, 0, 0)
    return res

def exact_minmax_bad(bads, n):
    m = len(bads)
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
        enter = -1
        for j in range(m + n):
            if tab[n][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(n):
            if tab[i][enter] > 0:
                r = tab[i][m + n] / tab[i][enter]
                if best_ratio is None or r < best_ratio or (r == best_ratio and basis[i] < basis[leave]):
                    best_ratio = r
                    leave = i
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for i in range(n + 1):
            if i != leave and tab[i][enter] != 0:
                f = tab[i][enter]
                tab[i] = [tab[i][k] - f * tab[leave][k] for k in range(m + n + 1)]
        basis[leave] = enter
    val = tab[n][m + n]
    return Fraction(1) / val

print("=== Full k-step OKP-remainder peeling on the 3 sample 7v non-tournaments ===")
three = [
    [32, 109, 1, 85, 70, 92, 5],
    [114, 4, 1, 6, 42, 78, 26],
    [6, 64, 2, 39, 77, 23, 45],
]
for adj in three:
    bads = set()
    memo = {}
    def okp_cached(mask):
        if mask not in memo:
            memo[mask] = is_okp(adj, mask, 7)
        return memo[mask]
    def dfs(rem, bad):
        if okp_cached(rem):
            bads.add(bad)
            return
        for S in indep_sets(adj, rem, 7):
            out_S = 0
            m = S
            while m:
                lsb = m & -m
                out_S |= (adj[lsb.bit_length() - 1] & rem)
                m ^= lsb
            dfs(rem & ~(S | out_S), bad | out_S)
    dfs(127, 0)
    bads = sorted(bads, key=lambda x: x.bit_count())
    minimal = []
    for b in bads:
        if not any((mb & b) == mb for mb in minimal):
            minimal.append(b)
    t_star = exact_minmax_bad(minimal, 7)
    has_disj = any((minimal[i] & minimal[j]) == 0 for i in range(len(minimal)) for j in range(i+1, len(minimal)))
    print(f"  adj={adj}: num_min_bads={len(minimal)}, 2-disj={has_disj}, exact t*={t_star}")

# Audit all 32,768 6-vertex tournaments for Theorem 2.21
def is_trans6(adj, mask):
    k = mask.bit_count()
    if k <= 2: return True
    seen = 0
    m = mask
    while m:
        lsb = m & -m
        d = (adj[lsb.bit_length() - 1] & mask).bit_count()
        if (seen >> d) & 1: return False
        seen |= 1 << d
        m ^= lsb
    return True

pairs6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
cnt_sink = 0
cnt_2disj = 0
surv6 = []
for bits in range(1 << 15):
    adj = [0]*6
    for e, (u, v) in enumerate(pairs6):
        if (bits >> e) & 1: adj[u] |= 1 << v
        else: adj[v] |= 1 << u
    if any(a == 0 for a in adj):
        cnt_sink += 1
        continue
    # <= 2-step acyclic bad sets
    bads = set()
    if is_trans6(adj, 63):
        bads.add(0)
    else:
        for v1 in range(6):
            o1 = adj[v1]
            r1 = 63 & ~(o1 | (1 << v1))
            if is_trans6(adj, r1):
                bads.add(o1)
            else:
                m = r1
                while m:
                    lsb = m & -m
                    v2 = lsb.bit_length() - 1
                    o2 = adj[v2] & r1
                    r2 = r1 & ~(o2 | (1 << v2))
                    if is_trans6(adj, r2):
                        bads.add(o1 | o2)
                    m ^= lsb
    bl = list(bads)
    if 0 in bl or any((bl[i] & bl[j]) == 0 for i in range(len(bl)) for j in range(i + 1, len(bl))):
        cnt_2disj += 1
    else:
        surv6.append(adj)

print(f"\n=== Audit of all 32,768 6-vertex tournaments (Thm 2.21) ===")
print(f"  has sink: {cnt_sink}, 2-disjoint <=2-step: {cnt_2disj}, survivors: {len(surv6)}")
# Group survivors by sorted score sequence
sc_counts = {}
for adj in surv6:
    sc = tuple(sorted(a.bit_count() for a in adj))
    sc_counts[sc] = sc_counts.get(sc, 0) + 1
print(f"  Survivor score sequences: {sc_counts}")
