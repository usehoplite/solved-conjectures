import random
from fractions import Fraction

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
    return out_closed(adj, out_closed(adj, mask))

def all_qks(adj, subset_mask=None):
    n = len(adj)
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    radj = in_adj(adj)
    sym = [((adj[v] | radj[v]) & subset_mask) for v in range(n)]
    out_s = [(adj[v] & subset_mask) for v in range(n)]
    qks = []
    def dfs(idx, chosen, avail):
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
        for i in range(idx, len(verts)):
            v = verts[i]
            if (avail >> v) & 1:
                dfs(i + 1, chosen | (1 << v), avail & ~(sym[v] | (1 << v)))
    dfs(0, 0, subset_mask)
    return qks

def all_kernels(adj, subset_mask):
    n = len(adj)
    if subset_mask == 0:
        return [0]
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    radj = in_adj(adj)
    sym = [((adj[v] | radj[v]) & subset_mask) for v in range(n)]
    out_s = [(adj[v] & subset_mask) for v in range(n)]
    kers = []
    def dfs(idx, chosen, avail):
        n1 = chosen
        m = chosen
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            n1 |= out_s[v]
            m ^= lsb
        if n1 == subset_mask:
            kers.append(chosen)
        for i in range(idx, len(verts)):
            v = verts[i]
            if (avail >> v) & 1:
                dfs(i + 1, chosen | (1 << v), avail & ~(sym[v] | (1 << v)))
    dfs(0, 0, subset_mask)
    return kers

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

rng = random.Random(123)

print("=== 1. Fixed check on C9(1,4) and C11(1,3,4,5) ===")
for name, adj in [("C9(1,4)", make_circulant(9, [1, 4])), ("C11(1,3,4,5)", make_circulant(11, [1, 3, 4, 5]))]:
    n = len(adj)
    qks = all_qks(adj)
    f1 = f1_qks(adj)
    min_all = 1e9
    min_f1 = 1e9
    min_modes = {m: 1e9 for m in ["max_out", "max_f", "max_diff"]}
    for trial in range(1000):
        f = [1.0/n]*n if trial == 0 else random_simplex(n, rng, sparse=(trial % 2 == 1))
        rhs = qlqk_rhs(f)
        best_all = max(weight_of_mask(f, out_closed(adj, q)) for q in qks)
        best_f1 = max(weight_of_mask(f, out_closed(adj, q)) for q in f1)
        min_all = min(min_all, best_all - rhs)
        min_f1 = min(min_f1, best_f1 - rhs)
        for m in min_modes:
            q = greedy_hv_lift(adj, f, m)
            min_modes[m] = min(min_modes[m], weight_of_mask(f, out_closed(adj, q)) - rhs)
    print(f"{name}: |Q|={len(qks)}, |F1|={len(f1)}, min(Q-rhs)={min_all:.6f}, min(F1-rhs)={min_f1:.6f}")
    print(f"  modes: { {k: round(v, 6) for k, v in min_modes.items()} }")

print("\n=== 2. Test Special QK family on KP-Break: D[S] = C4, D[T] = T3/T4/T5 ===")
# Special QK: Q <= S (and QK of D) OR Q = {v} U A with v in T, A a 1-kernel of D[M(v)] (and QK of D)
# Wait: also test AFTER in-domination reduction!
def has_indom(adj):
    n = len(adj)
    radj = in_adj(adj)
    for x in range(n):
        m = adj[x]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (radj[x] & ~radj[v]) == 0:
                return (x, v)
            m ^= lsb
    return None

spec_fails = 0
all_fails = 0
indom_free_tested = 0
for trial in range(1000):
    s_n = 4
    t_n = rng.choice([3, 4, 5])
    n = s_n + t_n
    adj = [0] * n
    # D[S] = C4: 0->1->2->3->0
    for i in range(4):
        adj[i] |= 1 << ((i + 1) % 4)
    # D[T] = random tournament on 4..n-1
    for u in range(4, n):
        for v in range(u + 1, n):
            if rng.random() < 0.5:
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
    # Random arcs between S and T
    p = rng.choice([0.3, 0.5, 0.7])
    for u in range(4):
        for v in range(4, n):
            r = rng.random()
            if r < p / 2:
                adj[u] |= 1 << v
            elif r < p:
                adj[v] |= 1 << u
    if has_indom(adj) is not None:
        continue
    indom_free_tested += 1
    radj = in_adj(adj)
    full = (1 << n) - 1
    s_mask = (1 << s_n) - 1
    qks = all_qks(adj)
    spec = set()
    # Q <= S
    for q in qks:
        if (q & ~s_mask) == 0:
            spec.add(q)
    # Q = {v} U A for v in T, A 1-kernel of D[M(v)]
    for v in range(s_n, n):
        mv = full & ~(adj[v] | radj[v] | (1 << v))
        for a in all_kernels(adj, mv):
            q = (1 << v) | a
            assert out2_closed(adj, q) == full, "Wait: in-dom-free should force Q_v to be QK!"
            spec.add(q)
    spec = list(spec)
    for wt in range(30):
        f = random_simplex(n, rng, sparse=(wt % 2 == 1))
        rhs = qlqk_rhs(f)
        best_spec = max(weight_of_mask(f, out_closed(adj, q)) for q in spec)
        best_all = max(weight_of_mask(f, out_closed(adj, q)) for q in qks)
        if best_spec < rhs - 1e-9:
            spec_fails += 1
            if spec_fails <= 3:
                print(f"  [SPEC FAIL] n={n}, best_spec={best_spec:.6f}, rhs={rhs:.6f}, best_all={best_all:.6f}, f={[round(x,3) for x in f]}")
        if best_all < rhs - 1e-9:
            all_fails += 1

print(f"In-dom-free KP-Break (D[S]=C4, D[T]=tour) tested: {indom_free_tested}, spec_fails={spec_fails}, all_fails={all_fails}")
