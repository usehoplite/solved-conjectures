from fractions import Fraction

# 1. Exact check of G16^{4-cyc} and repair_qw
adj16 = [57576, 53457, 45234, 28788, 4448, 8896, 17536, 34832, 52460, 39385, 12979, 25718, 27104, 50128, 34480, 7280]
w16 = [Fraction(1, 80)]*4 + [Fraction(10, 80)]*4 + [Fraction(6, 80)]*4 + [Fraction(3, 80)]*4
assert sum(w16) == 1
n16 = 16

# Compute N_bar(x) for each x
nbar = []
for x in range(n16):
    nb = [y for y in range(n16) if y != x and not ((adj16[x] >> y) & 1) and not ((adj16[y] >> x) & 1)]
    nbar.append(nb)

def cov1_mask(adj, S):
    c = 0
    for u in S:
        c |= (1 << u) | adj[u]
    return c

def cov2_mask(adj, S):
    c1 = cov1_mask(adj, S)
    c2 = c1
    m = c1
    while m:
        lsb = m & -m
        c2 |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return c2

print("=== G16^{4-cyc} exact repair_qw audit ===")
full16 = (1 << 16) - 1
for x in range(4):
    # Check if {x} is a QK
    c2 = cov2_mask(adj16, [x])
    miss = [v for v in range(n16) if not ((c2 >> v) & 1)]
    # For each y in N_bar(x), compute w(N^+[x, y]) and whether {x, y} is a QK
    cand = []
    for y in nbar[x]:
        c1_xy = cov1_mask(adj16, [x, y])
        c2_xy = cov2_mask(adj16, [x, y])
        w_xy = sum(w16[v] for v in range(n16) if (c1_xy >> v) & 1)
        w_y = sum(w16[v] for v in range(n16) if (((1<<y)|adj16[y]) >> v) & 1)
        miss_xy = [v for v in range(n16) if not ((c2_xy >> v) & 1)]
        cand.append((y, w_y, w_xy, miss_xy))
    # In repair_qw (from Lane 268/273):
    # Start at x_t. Pick k_t in N_bar(x_t) maximizing w(N^+[k_t]) (or w(N^+[x_t, k_t])? Let's check both!)
    print(f"x={x}: w(N^+[x])={sum(w16[v] for v in range(16) if (cov1_mask(adj16,[x])>>v)&1)}, miss({x})={miss}")
    for y, wy, wxy, mxy in cand:
        print(f"  y={y:2d}: w(N^+[y])={wy}, w(N^+[x,y])={wxy}, miss(x,y)={mxy}")

# 2. Check the 3 sample 7v non-tournament survivors under Theorem 2.12 + 3-step OKP-remainder peeling!
def has_out_kernel(adj, mask, n=7):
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

def is_okp(adj, mask, n=7):
    sub = mask
    while sub:
        if not has_out_kernel(adj, sub, n):
            return False
        sub = (sub - 1) & mask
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

print("\n=== Checking the 3 sample 7v non-tournament survivors ===")
three = [
    [32, 109, 1, 85, 70, 92, 5],
    [114, 4, 1, 6, 42, 78, 26],
    [6, 64, 2, 39, 77, 23, 45],
]
for adj in three:
    # Check SCCs (does it have a sink C3 component, closed by Theorem 2.12?)
    # Find strongly connected components via reachability
    reach = [0]*7
    for u in range(7):
        r = 1 << u
        while True:
            nr = r
            m = r
            while m:
                lsb = m & -m
                nr |= adj[lsb.bit_length() - 1]
                m ^= lsb
            if nr == r: break
            r = nr
        reach[u] = r
    sccs = []
    seen = 0
    for u in range(7):
        if (seen >> u) & 1: continue
        comp = [v for v in range(7) if ((reach[u] >> v) & 1) and ((reach[v] >> u) & 1)]
        cm = sum(1 << v for v in comp)
        seen |= cm
        out_c = 0
        for v in comp: out_c |= adj[v]
        is_sink_scc = (out_c & ~cm) == 0
        sccs.append((comp, is_sink_scc))
    # Check if Theorem 2.12 applies to any sink SCC (if sink SCC is C3, any w has min_{v in C3} w(N^+(v)) <= w(v)!)
    print(f"  adj={adj}: SCCs={sccs}")

# 3. Sharpness witness for Theorem 3.1 (D is SF, T is OKP sink-part but NOT SF, Q2 = Q_U u K2 fails 2-coverage!)
# U = {0, 1, 2} (C3: 0->1->2->0), Q_U = {0} (2-covers U, 1-covers {0, 1}, misses 2 at dist 2)
# T = {3} (single vertex, OKP, NOT SF in D[T]!), arc 2 -> 3 (so D IS SF, no arcs T -> U!)
# Then T' = T \ N^+(Q_U) = {3}, K1 = {3}, T'' = empty, K2 = empty!
# Q1 = {0, 3} IS a QK, Q2 = {0} is NOT a QK because 3 is at distance 3 from 0 (0 -> 1 -> 2 -> 3)!
adj_sharp = [1<<1, 1<<2, (1<<0)|(1<<3), 0]
c2_q2 = cov2_mask(adj_sharp, [0])
print(f"\nTheorem 3.1 SF-sharpness 4v witness: cov2({{0}}) = {bin(c2_q2)} (misses vertex 3 at distance 3!)")
