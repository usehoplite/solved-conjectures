from fractions import Fraction

adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
n0 = 10

def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))

def two_kings(n, adj, subset_mask):
    kings = 0
    for x in range(n):
        if not ((subset_mask >> x) & 1): continue
        out1 = adj[x] & subset_mask
        out2 = out1 | (1 << x)
        tmp = out1
        while tmp:
            lsb = tmp & -tmp
            y = lsb.bit_length() - 1
            out2 |= (adj[y] & subset_mask)
            tmp ^= lsb
        if (out2 & subset_mask) == subset_mask:
            kings |= (1 << x)
    return kings

def compute_K_in(n, adj):
    K_in = 0
    for u in range(n):
        in_u = 0
        for v in range(n):
            if (adj[v] >> u) & 1: in_u |= (1 << v)
        if in_u: K_in |= two_kings(n, adj, in_u)
    return K_in

# Exact Fraction simplex for quotient LP with per-vertex blowup sizes sizes[0..n0-1]
def solve_qlp_exact(n0, adj0, K0, sizes):
    k = len(K0)
    ncols = n0 + k + 1
    tab = [[Fraction(0)] * ncols for _ in range(k + 1)]
    for j, v in enumerate(K0):
        for u in range(n0):
            if u == v:
                m = sizes[v]
                tab[j][u] = Fraction(m + 1, 2 * m) if m < 10**8 else Fraction(1, 2)
            elif (adj0[v] >> u) & 1:
                tab[j][u] = Fraction(1)
            else:
                tab[j][u] = Fraction(0)
        tab[j][n0 + j] = Fraction(1)
        tab[j][-1] = Fraction(1)
    for u in range(n0): tab[k][u] = Fraction(-1)
    basis = [n0 + j for j in range(k)]
    while True:
        ent = -1
        for c in range(n0 + k):
            if tab[k][c] < 0:
                ent = c; break
        if ent == -1: break
        lv = -1; best_ratio = None
        for r in range(k):
            if tab[r][ent] > 0:
                ratio = tab[r][-1] / tab[r][ent]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[lv]):
                    best_ratio = ratio; lv = r
        piv = tab[lv][ent]
        tab[lv] = [x / piv for x in tab[lv]]
        for r in range(k + 1):
            if r != lv and tab[r][ent] != 0:
                f = tab[r][ent]
                tab[r] = [tab[r][c] - f * tab[lv][c] for c in range(ncols)]
        basis[lv] = ent
    obj = tab[k][-1]
    val = Fraction(1) / obj
    W = [Fraction(0)] * n0
    for r in range(k):
        if basis[r] < n0: W[basis[r]] = tab[r][-1] / obj
    return val, W

K0_mask = compute_K_in(n0, adj0)
K0 = [v for v in range(n0) if (K0_mask >> v) & 1]
z_list = [v for v in range(n0) if not ((K0_mask >> v) & 1)]
print(f"T10: sf={is_source_free(n0, adj0)}, K0={K0}, outside K_in={z_list}")

val_inf, W_inf = solve_qlp_exact(n0, adj0, K0, [10**9]*n0)
print(f"Asymptotic exact: val(inf) = {val_inf} = {float(val_inf):.8f}, A5 = {1 - val_inf}")
print(f"  W_inf = {[str(x) for x in W_inf]}")
print(f"  supp(W_inf) = {[v for v in range(n0) if W_inf[v] > 0]}")

val_5, W_5 = solve_qlp_exact(n0, adj0, K0, [5]*n0)
print(f"Uniform m=5 exact: val(5) = {val_5} = {float(val_5):.8f}, A5 = {1 - val_5}")
print(f"  W_5 = {[str(x) for x in W_5]}")
supp5 = [v for v in K0 if W_5[v] > 0]
print(f"  supp(W_5) cap K0 = {supp5} (size {len(supp5)})")

# Try heterogeneous sizes in {1, 3, 5} on supp5 (and 1 outside supp5) to minimize sum(sizes)!
best_N = 10**9
best_sizes = None
best_res = None
from itertools import product
for comb in product([1, 3, 5], repeat=len(supp5)):
    sizes = [1] * n0
    for idx, v in enumerate(supp5):
        sizes[v] = comb[idx]
    N = sum(sizes)
    if N >= best_N: continue
    val, W = solve_qlp_exact(n0, adj0, K0, sizes)
    if val < Fraction(1, 2):
        best_N = N
        best_sizes = sizes
        best_res = (val, W)

print(f"\nSmallest heterogeneous blowup of T10:")
print(f"  sizes = {best_sizes}, total core N = {best_N}")
val_b, W_b = best_res
print(f"  exact val = {val_b} = {float(val_b):.8f} < 1/2")
print(f"  exact A5-pruned = {1 - val_b} = {float(1 - val_b):.8f} > 1/2")
print(f"  exact W = {[str(x) for x in W_b]}")

# NOW BUILD THE ACTUAL BLOWN-UP TOURNAMENT T' OF SIZE best_N AND VERIFY EVERYTHING FROM SCRATCH!
def make_reg_tourney(m):
    a = [0] * m
    half = (m - 1) // 2
    for i in range(m):
        for d in range(1, half + 1):
            a[i] |= (1 << ((i + d) % m))
    return a

offsets = []
cur = 0
for s in best_sizes:
    offsets.append(cur)
    cur += s
N = cur
adj = [0] * N
w_prime = [Fraction(0)] * N
for u in range(n0):
    ru = make_reg_tourney(best_sizes[u])
    for a in range(best_sizes[u]):
        w_prime[offsets[u] + a] = W_b[u] / best_sizes[u]
        for b in range(best_sizes[u]):
            if (ru[a] >> b) & 1:
                adj[offsets[u] + a] |= (1 << (offsets[u] + b))
    for v in range(n0):
        if u != v and ((adj0[u] >> v) & 1):
            for a in range(best_sizes[u]):
                for b in range(best_sizes[v]):
                    adj[offsets[u] + a] |= (1 << (offsets[v] + b))

# Verify tournament, loopless, oriented, source-free, sum(w') == 1
assert sum(w_prime) == Fraction(1)
assert all(x >= 0 for x in w_prime)
for i in range(N):
    assert ((adj[i] >> i) & 1) == 0
    for j in range(i + 1, N):
        assert (((adj[i] >> j) & 1) + ((adj[j] >> i) & 1)) == 1
assert is_source_free(N, adj)

# Compute K_in(T') DIRECTLY on T'!
K_in_full = compute_K_in(N, adj)
z_new = offsets[z_list[0]]
assert ((K_in_full >> z_new) & 1) == 0, "ERROR: z_new entered K_in(T')!"
print(f"\nDIRECT VERIFICATION ON T' (N={N}):")
print(f"  is_tournament=True, is_source_free=True, |K_in(T')|={K_in_full.bit_count()}/{N}")
print(f"  z_new={z_new} in K_in(T')? {bool((K_in_full >> z_new) & 1)}")

# Check EVERY x in K_in(T'): compute exact w'(N^+_{T'}[x])!
max_cov = Fraction(0)
for x in range(N):
    if (K_in_full >> x) & 1:
        cov = w_prime[x] + sum(w_prime[v] for v in range(N) if (adj[x] >> v) & 1)
        if cov > max_cov: max_cov = cov

# Check z_new's coverage (which gives a valid QK of (T')^+ with weight < 1/2!)
z_cov = w_prime[z_new] + sum(w_prime[v] for v in range(N) if (adj[z_new] >> v) & 1)
print(f"  max_{{x in K_in(T')}} w'(N^+[x]) = {max_cov} = {float(max_cov):.8f} < 1/2!")
print(f"  => EXACT A5-pruned(opt-IS) on (T')^+ = {1 - max_cov} = {float(1 - max_cov):.8f} > 1/2!!")
print(f"  Meanwhile QK F* = {{z_new}} U {{q_v : v -> z_new}} has exact weight {1 - z_cov} = {float(1 - z_cov):.8f} < 1/2!")
assert max_cov < Fraction(1, 2)
assert (1 - max_cov) > Fraction(1, 2)
assert (1 - z_cov) < Fraction(1, 2)

# Count |Q| if we only put sink copies for vertices with w'(v) > 0:
q_count = sum(1 for x in w_prime if x > 0)
print(f"  Compact sink-Q digraph D = (T')^+: |U|={N}, |Q|={q_count}, total |V(D)|={N + q_count}!")
