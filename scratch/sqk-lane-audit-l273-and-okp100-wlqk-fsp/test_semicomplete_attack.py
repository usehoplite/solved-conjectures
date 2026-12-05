import random
from fractions import Fraction

# 1. Test whether ANY 7v non-tournament survivor from earlier closes by exact LP on 2-step (or 3-step) bad sets
def is_acyclic(adj, mask):
    rem = mask
    while rem:
        found = 0
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (adj[v] & rem) == 0:
                found |= lsb
            m ^= lsb
        if found == 0:
            return False
        rem &= ~found
    return True

def indep_sets(adj, mask, n=7):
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

def exact_minmax_bad(bads, n=7):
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

sample_surv = [
    [32, 109, 1, 85, 70, 92, 5],
    [114, 4, 1, 6, 42, 78, 26],
    [120, 33, 3, 54, 70, 4, 46],
    [2, 44, 49, 85, 3, 25, 23],
    [6, 64, 2, 39, 77, 23, 45],
]
print("Checking 5 sample 7v non-tournament survivors under exact LP on 2-step acyclic bad sets:")
for adj in sample_surv:
    bads = set()
    def dfs(rem, bad, d):
        if is_acyclic(adj, rem):
            bads.add(bad)
            return
        if d == 0: return
        for S in indep_sets(adj, rem, 7):
            out_S = 0
            m = S
            while m:
                lsb = m & -m
                out_S |= (adj[lsb.bit_length() - 1] & rem)
                m ^= lsb
            dfs(rem & ~(S | out_S), bad | out_S, d - 1)
    dfs(127, 0, 2)
    bads = sorted(bads, key=lambda x: x.bit_count())
    minimal = []
    for b in bads:
        if not any((mb & b) == mb for mb in minimal):
            minimal.append(b)
    t_star = exact_minmax_bad(minimal, 7)
    print(f"  adj={adj} -> exact t* = {t_star} (<= 1/2: {t_star <= Fraction(1,2)})")

# 2. Target 2A: Test if ANY digraph D with T = QR7 can have NO QK intersecting T AND max_cov <= 3!
# Idea: Suppose X = {7..13} (QR7) where x_i -> {i, i+1, i+2} (size 3 dominating set of QR7!).
# What arcs between T and X prevent {t, x_j} from being a QK?
# Notice: for a fixed t in T, x_i beats t iff i in {t, t-1, t-2}.
# For i in {t+1, t+2, t+3, t+4}, x_i does NOT beat t.
# To prevent {t, x_i} from being independent, we could put t -> x_i!
# Wait: if t -> x_i for ALL i in {t+1, t+2, t+3, t+4}, then D is a TOURNAMENT!
# Let's check what happens when D is that 14v tournament (t -> x_i for i in {t+1, t+2, t+3, t+4})!
qr7 = [0]*7
for i in range(7):
    for d in (1, 2, 4):
        qr7[i] |= 1 << ((i + d) % 7)

def all_qks(adj, n):
    sym = [0]*n
    for u in range(n):
        sym[u] |= (1 << u) | adj[u]
        for v in range(n):
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    full = (1 << n) - 1
    qks = []
    def bt(v, qmask, forbid, cov1):
        if v == n:
            if qmask == 0: return
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                cov2 |= adj[lsb.bit_length() - 1]
                m ^= lsb
            if cov2 == full:
                qks.append((qmask, cov1))
            return
        if not ((forbid >> v) & 1):
            bt(v+1, qmask | (1<<v), forbid | sym[v], cov1 | (1<<v) | adj[v])
        bt(v+1, qmask, forbid, cov1)
    bt(0, 0, 0, 0)
    return qks

# Test: What if D is NOT a tournament? Specifically, what if T = QR7, X = {7..13} (a tournament),
# and we ALSO allow a third set Y, or we test if ANY vertex t in T can be blocked by a non-arc!
# Wait: let's test the 14v tournament first to confirm our theoretical proof!
adj14 = list(qr7) + [0]*7
for i in range(7):
    for d in (1, 2, 4):
        adj14[7+i] |= 1 << (7 + (i+d)%7)
    for s in (0, 1, 2):
        adj14[7+i] |= 1 << ((i+s)%7)
    for s in (3, 4, 5, 6):
        adj14[(i+s)%7] |= 1 << (7+i)
qks14 = all_qks(adj14, 14)
print(f"\n14v tournament (x_i -> {{i,i+1,i+2}}): num_qks={len(qks14)}, hit_T={sum(1 for q,_ in qks14 if q&127)}, max_cov={max((c&127).bit_count() for _,c in qks14)}/7")

# Now test a NON-TOURNAMENT 14v variant: delete SOME arcs t -> x_i or add a 3rd layer!
# Wait: if we delete t -> x_i, {t, x_i} becomes independent and MIGHT be a QK (giving cov >= 4).
# What if we test 2000 random non-tournament perturbations of adj14 (deleting arcs between T and X, or adding arcs)?
rng = random.Random(276)
min_cov_14 = 7
for trial in range(500):
    a = list(adj14)
    for _ in range(rng.randint(1, 25)):
        u = rng.randrange(14)
        v = rng.randrange(14)
        if u == v or (u < 7 and v < 7): continue
        a[u] ^= (1 << v)
    # Quick check: is any single vertex t in T a king? If not, check all_qks (only if sparse enough)
    # Actually for n=14, all_qks is fast when dense!
    qks = all_qks(a, 14)
    mc = max((c & 127).bit_count() for _, c in qks)
    if mc < min_cov_14:
        min_cov_14 = mc
print(f"500 perturbations of 14v QR7-X graph: min max_cov = {min_cov_14}/7")

# 3. Target 3: Verify Theorem 3.1 (SF-OKP Sink-Part & Out-Module Strong-P / FSP Lift) on 200 random arbitrary-digon digraphs!
def has_out_kernel(adj, mask, n):
    if mask == 0: return True, 0
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    sym = [0]*n
    for u in verts:
        sym[u] = (1 << u) | (adj[u] & mask)
        for v in verts:
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    res = [None]
    def bt(idx, cur, forbid, cov):
        if cov == mask:
            res[0] = cur
            return True
        if idx == k:
            return False
        v = verts[idx]
        if not ((forbid >> v) & 1):
            if bt(idx + 1, cur | (1 << v), forbid | sym[v], cov | (1 << v) | (adj[v] & mask)):
                return True
        return bt(idx + 1, cur, forbid, cov)
    ok = bt(0, 0, 0, 0)
    return ok, res[0]

def is_qk(adj, n, qmask):
    # Check independence
    m = qmask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if adj[v] & qmask:
            return False
        m ^= lsb
    # Check 2-coverage
    cov1 = qmask
    m = qmask
    while m:
        lsb = m & -m
        cov1 |= adj[lsb.bit_length() - 1]
        m ^= lsb
    cov2 = cov1
    m = cov1
    while m:
        lsb = m & -m
        cov2 |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return cov2 == (1 << n) - 1, cov1

# Test Theorem 3.1 on 200 random graphs with SF-OKP T (e.g., bipartite digon-rich or even-cycle T)
# and arbitrary U (with W = N^+(T)\T having an arc inside N^-(w) cap T)
passed_t3 = 0
for trial in range(200):
    # Build SF-OKP T of size 4 (e.g. C4 with random extra bipartite arcs / digons, guaranteed bipartite => OKP!)
    t_sz = 4
    u_sz = 4
    w_sz = rng.choice([0, 1, 2])
    n = t_sz + u_sz + w_sz
    adj = [0]*n
    # T = 0..3: bipartition {0,2} vs {1,3}, start with C4: 0->1->2->3->0 (SF & bipartite => SF & OKP!)
    adj[0] |= 1<<1; adj[1] |= 1<<2; adj[2] |= 1<<3; adj[3] |= 1<<0
    # Add random bipartite arcs/digons inside T
    for a in (0, 2):
        for b in (1, 3):
            if rng.random() < 0.5: adj[a] |= 1<<b
            if rng.random() < 0.5: adj[b] |= 1<<a
    # U = 4..7: arbitrary digraph (with digons)
    for u in range(4, 8):
        for v in range(4, 8):
            if u != v and rng.random() < 0.4:
                adj[u] |= 1<<v
    # Random arcs U -> T (no arcs T -> U!)
    for u in range(4, 8):
        for t in range(4):
            if rng.random() < 0.4:
                adj[u] |= 1<<t
    # W = 8..8+w_sz-1: each w has an arc (u->v) inside N^-(w) cap T, plus arbitrary arcs to/from U and W and W->T!
    for w in range(8, n):
        # Pick an existing arc a -> b in T (e.g., 0 -> 1) and make both point to w
        a = rng.randrange(4)
        b = (a + 1) % 4
        adj[a] |= 1<<w
        adj[b] |= 1<<w
        for t in range(4):
            if rng.random() < 0.3: adj[t] |= 1<<w
            if rng.random() < 0.3: adj[w] |= 1<<t
        for u in range(4, 8):
            if rng.random() < 0.3: adj[u] |= 1<<w
            if rng.random() < 0.3: adj[w] |= 1<<u
        for w2 in range(8, n):
            if w2 != w and rng.random() < 0.3: adj[w] |= 1<<w2
    # Pick any QK Q_U of D[U]
    adj_U = [(adj[4+i] >> 4) & 15 for i in range(4)]
    qks_U = all_qks(adj_U, 4)
    q_u_local, _ = rng.choice(qks_U)
    q_u = q_u_local << 4
    # Compute T' = T \ N^+(Q_U)
    out_qu = 0
    m = q_u
    while m:
        lsb = m & -m
        out_qu |= adj[lsb.bit_length() - 1]
        m ^= lsb
    T_mask = 15
    Tp = T_mask & ~out_qu
    ok1, K1 = has_out_kernel(adj, Tp, n)
    assert ok1
    Tpp = Tp & ~K1
    ok2, K2 = has_out_kernel(adj, Tpp, n)
    assert ok2
    Q1 = q_u | K1
    Q2 = q_u | K2
    is1, cov1 = is_qk(adj, n, Q1)
    is2, cov2 = is_qk(adj, n, Q2)
    assert is1 and is2
    assert (K1 & K2) == 0
    assert (cov1 & T_mask) == T_mask
    assert Q1.bit_count() + Q2.bit_count() <= 2 * q_u.bit_count() + t_sz
    passed_t3 += 1
print(f"\nTheorem 3.1 (SF-OKP Sink-Part / Arc-Covered-W Lift): {passed_t3}/200 PASS!")
