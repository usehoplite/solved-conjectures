#!/usr/bin/env python3
import random
from fractions import Fraction

# Exact simplex for max c^T x s.t. A x <= b (b >= 0), x >= 0
def exact_wlqk_fraction(n, adj, qks):
    full = (1 << n) - 1
    cov = []
    union_cov = 0
    for Q in qks:
        npQ = Q
        t = Q
        while t:
            lb = t & -t
            u = lb.bit_length() - 1
            npQ |= adj[u]
            t ^= lb
        if npQ == full:
            return Fraction(1, 1)
        cov.append(npQ)
        union_cov |= npQ
    if union_cov != full:
        return Fraction(0, 1)
    cov = sorted(set(cov))
    max_cov = []
    for i, c in enumerate(cov):
        if not any(i != j and (c & cov[j]) == c for j in range(len(cov))):
            max_cov.append(c)
    m = len(max_cov)
    # Simplex with Fraction
    T = [[Fraction(0)] * (n + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            if (max_cov[i] >> j) & 1:
                T[i][j] = Fraction(1)
        T[i][n] = Fraction(1)
    for j in range(n):
        T[m][j] = Fraction(-1)
    while True:
        c = -1
        for j in range(n):
            if T[m][j] < 0:
                c = j; break
        if c == -1:
            break
        r = -1
        min_ratio = None
        for i in range(m):
            if T[i][c] > 0:
                ratio = T[i][n] / T[i][c]
                if min_ratio is None or ratio < min_ratio:
                    min_ratio = ratio; r = i
        if r == -1:
            return Fraction(0, 1)
        inv = Fraction(1) / T[r][c]
        for i in range(m + 1):
            if i == r: continue
            f = T[i][c]
            if f == 0: continue
            fi = f * inv
            for j in range(n + 1):
                if j != c:
                    T[i][j] -= fi * T[r][j]
            T[i][c] = -fi
        for j in range(n + 1):
            if j != c:
                T[r][j] *= inv
        T[r][c] = inv
    return Fraction(1) / T[m][n]

def get_qks(n, adj):
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1: in_adj[v] |= (1 << u)
    npp = [0] * n
    for u in range(n):
        m = (1 << u) | adj[u]
        a = adj[u]
        while a:
            lb = a & -a; v = lb.bit_length() - 1; m |= adj[v]; a ^= lb
        npp[u] = m
    both = [(1 << u) | adj[u] | in_adj[u] for u in range(n)]
    res = []
    def bt(idx, cur, blk, dom):
        if idx == n:
            if dom == full: res.append(cur)
            return
        if not ((blk >> idx) & 1):
            bt(idx + 1, cur | (1 << idx), blk | both[idx], dom | npp[idx])
        bt(idx + 1, cur, blk, dom)
    bt(0, 0, 0, 0)
    return res

def get_mcomp(n, adj):
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1: in_adj[v] |= (1 << u)
    npp = [0] * n
    for u in range(n):
        m = (1 << u) | adj[u]
        a = adj[u]
        while a:
            lb = a & -a; v = lb.bit_length() - 1; m |= adj[v]; a ^= lb
        npp[u] = m
    res = set()
    for u in range(n):
        M_mask = full ^ ((1 << u) | adj[u] | in_adj[u])
        verts = [v for v in range(n) if (M_mask >> v) & 1]
        k = len(verts)
        if k == 0:
            if npp[u] == full: res.add(1 << u)
            continue
        sub_adj = [0] * k
        for i, v in enumerate(verts):
            for j, w in enumerate(verts):
                if (adj[v] >> w) & 1: sub_adj[i] |= (1 << j)
        for sq in get_qks(k, sub_adj):
            Q = 1 << u; dom = npp[u]; t = sq
            while t:
                lb = t & -t; i = lb.bit_length() - 1; v = verts[i]
                Q |= (1 << v); dom |= npp[v]; t ^= lb
            if dom == full: res.add(Q)
    return sorted(res)

# 1. Test Delta^-(D) <= 2 (oriented and digon, n=5..9) for M-Completion Plain WLQK
random.seed(7)
min_val_d2 = Fraction(1, 1)
min_g_d2 = None
tested = 0
for allow_dig in [False, True]:
    for n in range(5, 10):
        for _ in range(40):
            adj = [0] * n
            # Each vertex chooses 1 or 2 in-neighbors
            for v in range(n):
                deg = random.choice([1, 2, 2])
                cands = [u for u in range(n) if u != v]
                random.shuffle(cands)
                cnt = 0
                for u in cands:
                    if not allow_dig and ((adj[v] >> u) & 1):
                        continue
                    adj[u] |= (1 << v)
                    cnt += 1
                    if cnt == deg: break
            if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
                continue
            mc = get_mcomp(n, adj)
            val = exact_wlqk_fraction(n, adj, mc)
            tested += 1
            if val < min_val_d2:
                min_val_d2 = val
                min_g_d2 = (allow_dig, n, adj)
print(f"Delta^-<=2 M-Comp WLQK: tested={tested}, min_val={min_val_d2} ({float(min_val_d2):.5f}), example={min_g_d2}")

# 2. Test alpha<=2: check if every u in bipartisan supp(p) has a valid mu_u (with cov >= 1/2 on M(u))!
# Wait: even simpler, test our B(u) vs M(u) structure on the hardest alpha<=2 digraphs from deep_sa_wlqk!
hard_alpha2 = [
    (10, [94,308,240,838,456,793,674,43,709,151]),
    (11, [1564,1449,1730,1140,454,1301,547,1385,589,186,848]),
    (12, [2268,945,1250,1638,2892,3217,2978,512,1709,5,723,1934]),
]
for n, adj in hard_alpha2:
    mc = get_mcomp(n, adj)
    val = exact_wlqk_fraction(n, adj, mc)
    # Check how many vertices are 2-kings, and how many have B(u)=empty
    in_adj = [0]*n; npp = [0]*n
    for u in range(n):
        for v in range(n):
            if (adj[u]>>v)&1: in_adj[v] |= (1<<u)
    for u in range(n):
        m = (1<<u) | adj[u]
        a = adj[u]
        while a: lb = a&-a; m |= adj[lb.bit_length()-1]; a ^= lb
        npp[u] = m
    kings = [u for u in range(n) if npp[u] == (1<<n)-1]
    unblk = [u for u in range(n) if (in_adj[u] & ~npp[u]) == 0]
    print(f"hard alpha<=2 n={n}: exact M-Comp WLQK = {val} ({float(val):.6f}), |MComp|={len(mc)}, kings={len(kings)}, unblk={len(unblk)}")
