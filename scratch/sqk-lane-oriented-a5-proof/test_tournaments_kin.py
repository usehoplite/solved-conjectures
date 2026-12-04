import random
from fractions import Fraction

def is_source_free(n, adj):
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True

def two_kings(n, adj, subset_mask):
    kings = 0
    for x in range(n):
        if not ((subset_mask >> x) & 1):
            continue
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
            if (adj[v] >> u) & 1:
                in_u |= (1 << v)
        if in_u:
            K_in |= two_kings(n, adj, in_u)
    return K_in

def check_covered(n, adj, x, y):
    # y covers x iff y -> x and N+(x) subseteq N+(y)
    if not ((adj[y] >> x) & 1):
        return False
    return (adj[x] & ~adj[y]) == 0

def random_sf_tournament(n, rng):
    while True:
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        if is_source_free(n, adj):
            return adj

# Exact rational simplex / LP check: is there p in Delta(K_in) with p(N^-[v] cap K_in) >= 1/2 for all v?
# Equivalently, max_p min_v p(N^-[v] cap K_in).
# Use simple iterative/exact check or check if K_in contains all 2-kings first!

rng = random.Random(42)
king_not_in_Kin = 0
total = 0
example = None
for n in range(3, 16):
    trials = 500 if n <= 10 else 200
    for _ in range(trials):
        adj = random_sf_tournament(n, rng)
        total += 1
        all_mask = (1 << n) - 1
        kings = two_kings(n, adj, all_mask)
        K_in = compute_K_in(n, adj)
        if (kings & ~K_in) != 0:
            king_not_in_Kin += 1
            if example is None:
                example = (n, adj, kings, K_in)

print(f"Tested {total} random source-free tournaments (n=3..15)")
print(f"Instances where some 2-king of T is NOT in K_in(T): {king_not_in_Kin}")
if example:
    n, adj, kings, K_in = example
    diff = kings & ~K_in
    print(f"First example: n={n}, kings={bin(kings)}, K_in={bin(K_in)}, kings\\K_in={bin(diff)}")
    for v in range(n):
        outs = [u for u in range(n) if (adj[v] >> u) & 1]
        print(f"  {v} -> {outs}")
