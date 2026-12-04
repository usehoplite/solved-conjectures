from fractions import Fraction
import random
from test_bipartisan_alpha2 import np_set, npp_set

def canonical_su_check(n, adj, w):
    all_m = (1 << n) - 1
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_m[v] |= (1 << u)

    def w_mask(m):
        return sum(w[v] for v in range(n) if (m >> v) & 1)

    for u in range(n):
        M = all_m & ~((1 << u) | adj[u] | in_m[u])
        phi = w_mask((1 << u) | adj[u]) + Fraction(1, 2) * w_mask(M)
        if M == 0:
            S = 1 << u
            if npp_set(n, adj, S) == all_m and w_mask(np_set(n, adj, S)) >= Fraction(1, 2):
                return True, (u, None, phi)
        else:
            # Find lexicographic maximizer x in M of (w(N^+[x] cap M), |N^+[x] cap M|)
            best_x = None
            best_key = (Fraction(-1), -1)
            tmp = M
            while tmp:
                lsb = tmp & -tmp
                x = lsb.bit_length() - 1
                cov_m = ((1 << x) | adj[x]) & M
                key = (w_mask(cov_m), cov_m.bit_count())
                if key > best_key:
                    best_key = key
                    best_x = x
                tmp ^= lsb
            S = (1 << u) | (1 << best_x)
            if npp_set(n, adj, S) == all_m and w_mask(np_set(n, adj, S)) >= Fraction(1, 2):
                return True, (u, best_x, phi)
    return False, None

random.seed(42)
fails = 0
total = 0
for n in [4, 5, 6, 7, 8, 9]:
    for trial in range(600):
        adj = [0] * n
        non = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        p_non = random.uniform(0.05, 0.5)
        for i, j in pairs:
            if random.random() < p_non and (non[i] & non[j]) == 0:
                non[i] |= (1 << j); non[j] |= (1 << i)
        p_digon = random.choice([0.0, 0.0, 0.25])
        for i in range(n):
            for j in range(i+1, n):
                if (non[i] >> j) & 1:
                    continue
                r = random.random()
                if r < p_digon:
                    adj[i] |= (1 << j); adj[j] |= (1 << i)
                elif r < p_digon + (1 - p_digon) / 2:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        raw = [random.randint(0, 5) for _ in range(n)]
        if sum(raw) == 0: raw[0] = 1
        s = sum(raw)
        w = [Fraction(x, s) for x in raw]
        ok, info = canonical_su_check(n, adj, w)
        total += 1
        if not ok:
            fails += 1
            if fails <= 3:
                print(f"FAIL #{fails}: n={n}, adj={adj}, w={[str(x) for x in w]}")

print(f"Canonical S_u = {{u, king(M(u))}} check: {fails}/{total} failures across n=4..9!")
