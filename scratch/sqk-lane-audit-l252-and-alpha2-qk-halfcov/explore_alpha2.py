import random
from fractions import Fraction

def is_alpha_le_2(n, adj):
    # adj[u] is bitmask of out-neighbors
    # non-edge between u,v iff v not in adj[u] and u not in adj[v]
    non = [0]*n
    for u in range(n):
        for v in range(u+1, n):
            if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                non[u] |= (1 << v)
                non[v] |= (1 << u)
    # triangle-free check
    for u in range(n):
        nu = non[u]
        for v in range(u+1, n):
            if (nu >> v) & 1:
                if nu & non[v]:
                    return False
    return True

def get_ind_sets_and_qks(n, adj):
    full = (1 << n) - 1
    out1 = [adj[u] | (1 << u) for u in range(n)]
    out2 = [0]*n
    for u in range(n):
        m = out1[u]
        x = adj[u]
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            m |= adj[v]
            x ^= lsb
        out2[u] = m
    ind_sets = []
    qks = []
    # size 1
    for u in range(n):
        ind_sets.append((u,))
        if out2[u] == full:
            qks.append((u,))
    # size 2
    for u in range(n):
        for v in range(u+1, n):
            if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                ind_sets.append((u, v))
                if (out2[u] | out2[v]) == full:
                    qks.append((u, v))
    return ind_sets, qks, out1, out2

def is_sc(n, adj):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                nxt ^= lsb
        if vis != (1 << n) - 1:
            return False
    return True

def has_kernel(n, adj, ind_sets, out1):
    full = (1 << n) - 1
    for S in ind_sets:
        cov = 0
        for u in S:
            cov |= out1[u]
        if cov == full:
            return True
    return False

# Exact Fraction Simplex for min-max game:
# max t s.t. sum_j M[i][j] p_j >= t, sum_j p_j = 1, p_j >= 0
# Equivalently, minimize sum_j x_j s.t. sum_j M[i][j] x_j >= 1, x_j >= 0; then t* = 1 / sum x_j.
# Using scipy.optimize.linprog if available for fast screening, then exact Fraction check!
try:
    import numpy as np
    from scipy.optimize import linprog
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False

print("HAS_SCIPY:", HAS_SCIPY)

def solve_game_fast(n, sets, out1, phi=False):
    # M[i][j] = coverage of vertex i by set j (1 if i in N^+[S_j], or for phi: 2 if i in N^+(S_j), 1 if i in S_j)
    m = len(sets)
    if m == 0:
        return 0.0, None
    M = np.zeros((n, m), dtype=float)
    for j, S in enumerate(sets):
        cov = 0
        smask = 0
        for u in S:
            cov |= out1[u]
            smask |= (1 << u)
        for i in range(n):
            if phi:
                if (smask >> i) & 1:
                    M[i, j] = 1.0
                elif (cov >> i) & 1:
                    M[i, j] = 2.0
            else:
                if (cov >> i) & 1:
                    M[i, j] = 1.0
    # Dual: min t s.t. sum_i w_i M[i,j] <= t for all j, sum w_i = 1, w_i >= 0
    # variables: w_0..w_{n-1}, t
    c = np.zeros(n + 1)
    c[n] = 1.0
    A_ub = np.zeros((m, n + 1))
    A_ub[:, :n] = M.T
    A_ub[:, n] = -1.0
    b_ub = np.zeros(m)
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    return res.fun, res.x[:n]

def grotzsch_nonedges():
    # 11 vertices: 0..4 (C5), 5..9 (shadow), 10 (apex)
    edges = []
    for i in range(5):
        edges.append((i, (i+1)%5))
        edges.append((i, 5 + (i+1)%5))
        edges.append((i, 5 + (i-1)%5))
        edges.append((5 + i, 10))
    return 11, edges

def petersen_nonedges():
    edges = []
    for i in range(5):
        edges.append((i, (i+1)%5))
        edges.append((i, 5+i))
        edges.append((5+i, 5+(i+2)%5))
    return 10, edges

def random_triangle_free(n, p=0.4, rng=None):
    edges = []
    adj_g = [0]*n
    pairs = [(u, v) for u in range(n) for v in range(u+1, n)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() < p and (adj_g[u] & adj_g[v]) == 0:
            adj_g[u] |= (1 << v)
            adj_g[v] |= (1 << u)
            edges.append((u, v))
    return n, edges

def orient_complement(n, nonedges, rng, digon_p=0.0):
    non = set()
    for u, v in nonedges:
        non.add((min(u,v), max(u,v)))
    adj = [0]*n
    for u in range(n):
        for v in range(u+1, n):
            if (u, v) in non:
                continue
            r = rng.random()
            if r < digon_p:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
            elif rng.random() < 0.5:
                adj[u] |= (1 << v)
            else:
                adj[v] |= (1 << u)
    return adj

rng = random.Random(42)
stats = {'tested': 0, 'sc_kf_nku': 0, 'min_cov': 1.0, 'min_phi': 2.0, 'cov_fail': 0, 'phi_fail': 0}
worst_cov_graph = None
worst_phi_graph = None

for trial in range(1500):
    kind = trial % 4
    if kind == 0:
        n, ne = grotzsch_nonedges()
    elif kind == 1:
        n, ne = petersen_nonedges()
    elif kind == 2:
        n = rng.choice([7, 8, 9, 10, 11, 12])
        n, ne = random_triangle_free(n, p=rng.uniform(0.3, 0.8), rng=rng)
    else:
        # C5 blowup or bipartite
        n = rng.choice([8, 9, 10, 11])
        n, ne = random_triangle_free(n, p=0.95, rng=rng)
    digon_p = 0.0 if trial % 3 != 0 else rng.uniform(0.05, 0.25)
    adj = orient_complement(n, ne, rng, digon_p)
    stats['tested'] += 1
    if not is_sc(n, adj):
        continue
    ind_sets, qks, out1, out2 = get_ind_sets_and_qks(n, adj)
    if has_kernel(n, adj, ind_sets, out1):
        continue
    full = (1 << n) - 1
    kings = [u for u in range(n) if out2[u] == full]
    if len(kings) == n:
        continue
    stats['sc_kf_nku'] += 1
    cov_val, cov_w = solve_game_fast(n, qks, out1, phi=False)
    phi_val, phi_w = solve_game_fast(n, qks, out1, phi=True)
    if cov_val < stats['min_cov']:
        stats['min_cov'] = cov_val
        worst_cov_graph = (n, adj, cov_val, cov_w, len(kings), len(qks), len(ind_sets))
    if phi_val < stats['min_phi']:
        stats['min_phi'] = phi_val
        worst_phi_graph = (n, adj, phi_val, phi_w, len(kings), len(qks), len(ind_sets))
    if cov_val < 0.5 - 1e-9:
        stats['cov_fail'] += 1
    if phi_val < 1.0 - 1e-9:
        stats['phi_fail'] += 1

print("Stats:", stats)
if worst_cov_graph:
    n, adj, val, w, nk, nqk, nis = worst_cov_graph
    print(f"Worst cov: val={val:.6f}, n={n}, kings={nk}, qks={nqk}/{nis}")
if worst_phi_graph:
    n, adj, val, w, nk, nqk, nis = worst_phi_graph
    print(f"Worst phi: val={val:.6f}, n={n}, kings={nk}, qks={nqk}/{nis}")
