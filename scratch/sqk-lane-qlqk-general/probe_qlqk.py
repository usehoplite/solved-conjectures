import random
from fractions import Fraction
from itertools import combinations

def make_circulant(n, steps):
    adj = [0] * n
    for i in range(n):
        for s in steps:
            adj[i] |= 1 << ((i + s) % n)
    return adj

def in_adj(adj):
    n = len(adj)
    radj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            radj[v] |= 1 << u
            m ^= lsb
    return radj

def out_closed(adj, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        res |= adj[v]
        m ^= lsb
    return res

def out2_closed(adj, mask):
    n1 = out_closed(adj, mask)
    return out_closed(adj, n1)

def is_indep(adj, mask):
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if adj[v] & mask:
            return False
        m ^= lsb
    return True

def all_qks(adj, subset_mask=None):
    n = len(adj)
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    radj = in_adj(adj)
    # Build induced adjacency on subset_mask
    sym = [((adj[v] | radj[v]) & subset_mask) for v in range(n)]
    out_s = [(adj[v] & subset_mask) for v in range(n)]
    qks = []
    def dfs(idx, chosen, avail):
        # Check if chosen is already a QK of subset_mask
        n1 = chosen
        m = chosen
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            n1 |= out_s[v]
            m ^= lsb
        n2 = n1
        m = n1
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            n2 |= out_s[v]
            m ^= lsb
        if n2 == subset_mask:
            qks.append(chosen)
        # Continue adding independent vertices (do NOT prune after finding a QK!)
        for i in range(idx, len(verts)):
            v = verts[i]
            if (avail >> v) & 1:
                dfs(i + 1, chosen | (1 << v), avail & ~(sym[v] | (1 << v)))
    dfs(0, 0, subset_mask)
    return qks

def all_indep_sets(adj):
    n = len(adj)
    radj = in_adj(adj)
    sym = [adj[v] | radj[v] for v in range(n)]
    res = []
    def dfs(v, chosen, avail):
        if chosen:
            res.append(chosen)
        for u in range(v, n):
            if (avail >> u) & 1:
                dfs(u + 1, chosen | (1 << u), avail & ~(sym[u] | (1 << u)))
    dfs(0, 0, (1 << n) - 1)
    return res

def weight_of_mask(f, mask):
    s = 0.0
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        s += f[v]
        m ^= lsb
    return s

def qlqk_rhs(f):
    return 0.5 + 0.5 * sum(x * x for x in f)

def f1_qks(adj):
    """1-step H_v lifting family F_1(D): for each v, for each Q_v in Q(D[H_v]),
    if Q_v hits N^-(v) take Q_v, else take {v} U Q_v."""
    n = len(adj)
    full = (1 << n) - 1
    radj = in_adj(adj)
    f1 = set()
    for v in range(n):
        hv = full & ~(adj[v] | (1 << v))
        if hv == 0:
            f1.add(1 << v)
            continue
        for qv in all_qks(adj, hv):
            if qv & radj[v]:
                f1.add(qv)
            else:
                f1.add(qv | (1 << v))
    return list(f1)

def greedy_hv_lift(adj, f, mode="max_out"):
    """Weight-guided H_v recursion: pick pivot v in U by heuristic, recurse on H_v."""
    n = len(adj)
    radj = in_adj(adj)
    def solve(U):
        if U == 0:
            return 0
        verts = [v for v in range(n) if (U >> v) & 1]
        best_v = None
        best_key = None
        for v in verts:
            n_out = (adj[v] | (1 << v)) & U
            n_in = radj[v] & U
            w_out = weight_of_mask(f, n_out)
            w_in = weight_of_mask(f, n_in)
            if mode == "max_out":
                key = (w_out, n_out.bit_count(), f[v])
            elif mode == "max_f":
                key = (f[v], w_out, n_out.bit_count())
            elif mode == "max_diff":
                key = (w_out - w_in, w_out, n_out.bit_count())
            if best_key is None or key > best_key:
                best_key = key
                best_v = v
        hv = U & ~(adj[best_v] | (1 << best_v))
        qv = solve(hv)
        if qv & radj[best_v]:
            return qv
        else:
            return qv | (1 << best_v)
    return solve((1 << n) - 1)

def random_simplex(n, rng, sparse=False):
    if sparse:
        k = rng.randint(2, n)
        idx = rng.sample(range(n), k)
        raw = [0.0] * n
        for i in idx:
            raw[i] = rng.expovariate(1.0)
    else:
        raw = [rng.expovariate(1.0) for _ in range(n)]
    s = sum(raw)
    return [x / s for x in raw]

# 1. Test F_1(D) and weight-guided H_v lift on C_9(1,4), C_11(1,3,4,5), and random digraphs
rng = random.Random(42)
named = [
    ("C9(1,4)", make_circulant(9, [1, 4])),
    ("C11(1,3,4,5)", make_circulant(11, [1, 3, 4, 5])),
]

print("=== Named digraphs: F_1(D) and weight-guided H_v lift ===")
for name, adj in named:
    n = len(adj)
    qks = all_qks(adj)
    f1 = f1_qks(adj)
    print(f"{name}: |Q(D)|={len(qks)}, |F_1(D)|={len(f1)}")
    min_all = 1e9
    min_f1 = 1e9
    min_modes = {m: 1e9 for m in ["max_out", "max_f", "max_diff"]}
    for trial in range(500):
        f = [1.0/n]*n if trial == 0 else random_simplex(n, rng, sparse=(trial % 2 == 1))
        rhs = qlqk_rhs(f)
        best_all = max(weight_of_mask(f, q) for q in qks)
        best_f1 = max(weight_of_mask(f, q) for q in f1)
        min_all = min(min_all, best_all - rhs)
        min_f1 = min(min_f1, best_f1 - rhs)
        for m in min_modes:
            q = greedy_hv_lift(adj, f, m)
            min_modes[m] = min(min_modes[m], weight_of_mask(f, q) - rhs)
    print(f"  min(Q - rhs)={min_all:.6f}, min(F1 - rhs)={min_f1:.6f}, modes={ {k: round(v,6) for k,v in min_modes.items()} }")

# 2. Test F_1(D) and lex-max I* on random digraphs n=6..9
print("\n=== Random digraphs n=6..9: F_1(D), lex-max I*, and weight-guided H_v ===")
f1_fails = 0
istar_not_qk = 0
istar_total = 0
mode_fails = {m: 0 for m in ["max_out", "max_f", "max_diff"]}
min_f1_margin = 1e9
for trial in range(400):
    n = rng.choice([6, 7, 8])
    p = rng.choice([0.3, 0.5, 0.7])
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            r = rng.random()
            if r < p / 2:
                adj[u] |= 1 << v
            elif r < p:
                adj[v] |= 1 << u
            elif r < p + 0.05:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    f1 = f1_qks(adj)
    indep = all_indep_sets(adj)
    for wtrial in range(10):
        f = random_simplex(n, rng, sparse=(wtrial % 2 == 1))
        rhs = qlqk_rhs(f)
        best_f1 = max(weight_of_mask(f, out_closed(adj, q)) for q in f1)
        if best_f1 - rhs < min_f1_margin:
            min_f1_margin = best_f1 - rhs
        if best_f1 < rhs - 1e-9:
            f1_fails += 1
        # lex-max I*
        istar = max(indep, key=lambda I: (round(weight_of_mask(f, out_closed(adj, I)), 12), out_closed(adj, I).bit_count(), out2_closed(adj, I).bit_count()))
        istar_total += 1
        if out2_closed(adj, istar) != (1 << n) - 1:
            istar_not_qk += 1
        for m in mode_fails:
            q = greedy_hv_lift(adj, f, m)
            if weight_of_mask(f, out_closed(adj, q)) < rhs - 1e-9:
                mode_fails[m] += 1

print(f"F_1(D) fails: {f1_fails}/4000, min margin={min_f1_margin:.6f}")
print(f"lex-max I* not QK: {istar_not_qk}/{istar_total}")
print(f"weight-guided H_v fails: {mode_fails}")
