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

# Let's test: take a core tournament C of size m (e.g. Paley_7, Paley_11, RegT_9, etc.)
# Add a vertex z with out-neighbors X subseteq C (|X| > m/2) and in-neighbors Y = C \ X.
# Wait: for z NOT to be in K_in(T), we need:
# For every u in X, there exists y in Y cap N^-(u) such that y -> (X cap N^-(u))!
# WAIT A SECOND!
# Let's check if THAT condition is POSSIBLE in a regular tournament C (or ANY tournament C)!
# If we pick a subset Y subseteq C of size < m/2, and X = C \ Y (size > m/2):
# We need: for every u in X, exists y in Y such that y -> u and y -> (X cap N^-(u)).
# Let's check on Paley_7, Paley_11, Paley_19, and random tournaments!

def make_paley(p):
    qr = set((x * x) % p for x in range(1, p))
    adj = [0] * p
    for i in range(p):
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                adj[i] |= (1 << j)
    return adj

def check_bad_z_exists(n, adj, name=""):
    # Check if there is a subset Y of size < n/2 such that for all u in X=V\Y,
    # exists y in Y with y->u and y -> (X cap N^-(u))
    # Even better: for a given X, we can check directly!
    # For small n <= 15, test all subsets Y of size < n/2? For n=11, sum C(11, k) for k<=5 is 1024.
    all_mask = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[v] >> u) & 1:
                in_adj[u] |= (1 << v)
    found = []
    if n <= 15:
        for Y in range(1, 1 << n):
            if Y.bit_count() * 2 >= n:
                continue
            X = all_mask ^ Y
            ok = True
            tmp = X
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                tmp ^= lsb
                req = (1 << u) | (X & in_adj[u])
                # need y in Y with req subseteq adj[y]
                y_ok = False
                ty = Y
                while ty:
                    ly = ty & -ty
                    y = ly.bit_length() - 1
                    ty ^= ly
                    if (adj[y] & req) == req:
                        y_ok = True
                        break
                if not y_ok:
                    ok = False
                    break
            if ok:
                found.append((Y.bit_count(), Y))
    print(f"{name} (n={n}): found {len(found)} subsets Y with |Y|<n/2 allowing z not in K_in(C+z)")
    if found:
        found.sort()
        print(f"  smallest |Y| = {found[0][0]}, Y = {[i for i in range(n) if (found[0][1]>>i)&1]}")
    return found

for p in [3, 5, 7, 11]:
    if p == 5:
        adj = [0]*5
        for i in range(5):
            adj[i] |= (1 << ((i+1)%5)) | (1 << ((i+2)%5))
        check_bad_z_exists(5, adj, "C5(1,2)")
    else:
        check_bad_z_exists(p, make_paley(p), f"Paley_{p}")

# Also test random regular / near-regular tournaments for n=9, 11, 13
rng = random.Random(42)
for n in [7, 9, 11, 13]:
    hits = 0
    for t in range(50):
        adj = [0]*n
        for i in range(n):
            for j in range(i+1, n):
                if rng.random() < 0.5: adj[i] |= (1<<j)
                else: adj[j] |= (1<<i)
        if not is_source_free(n, adj): continue
        # quick check
        all_mask = (1 << n) - 1
        in_adj = [0] * n
        for u in range(n):
            for v in range(n):
                if (adj[v] >> u) & 1: in_adj[u] |= (1 << v)
        f = False
        for Y in range(1, 1 << n):
            if Y.bit_count() * 2 >= n: continue
            X = all_mask ^ Y
            ok = True
            tmp = X
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                tmp ^= lsb
                req = (1 << u) | (X & in_adj[u])
                ty = Y
                y_ok = False
                while ty:
                    ly = ty & -ty
                    y = ly.bit_length() - 1
                    ty ^= ly
                    if (adj[y] & req) == req:
                        y_ok = True; break
                if not y_ok: ok = False; break
            if ok: f = True; break
        if f: hits += 1
    print(f"Random sf tournaments n={n}: {hits}/50 have a subset Y (|Y|<n/2) blocking z")
