import random
from fractions import Fraction

def get_B(n, adj):
    reach2 = [0] * n
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            r |= adj[w]
            m ^= lsb
        reach2[u] = r
    full = (1 << n) - 1
    return [full ^ reach2[u] for u in range(n)]

def get_non_adj(n, adj):
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            in_adj[w] |= (1 << u)
            m ^= lsb
    M = [0] * n
    for u in range(n):
        M[u] = full & ~((1 << u) | adj[u] | in_adj[u])
    return M, in_adj

def all_qks_alpha2(n, adj, B, M):
    qks = []
    for u in range(n):
        if B[u] == 0:
            qks.append((u,))
    for u in range(n):
        m = M[u] & ~((1 << (u + 1)) - 1)
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (B[u] & B[v]) == 0:
                qks.append((u, v))
            m ^= lsb
    return qks

def gen_alpha2(n, p_ne, p_dig):
    M = [0] * n
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    random.shuffle(pairs)
    for i, j in pairs:
        if random.random() < p_ne and (M[i] & M[j]) == 0:
            M[i] |= (1 << j)
            M[j] |= (1 << i)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if (M[i] >> j) & 1:
                continue
            r = random.random()
            if r < p_dig:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
            elif r < p_dig + (1 - p_dig) / 2:
                adj[i] |= (1 << j)
            else:
                adj[j] |= (1 << i)
    return adj

def test_a2_strict_bound():
    random.seed(123)
    tested = 0
    strict_fails = 0
    half_fails = 0
    # Also test adversarial weights using MWU to find minimum of max_Q w(N^+[Q]) / W
    worst_ratio = 1.0
    worst_strict_gap = 1.0
    for n in [5, 6, 7, 8, 9, 10]:
        for _ in range(150):
            adj = gen_alpha2(n, random.uniform(0.05, 0.45), random.uniform(0.0, 0.15))
            B = get_B(n, adj)
            M, _ = get_non_adj(n, adj)
            qks = all_qks_alpha2(n, adj, B, M)
            cov = []
            for q in qks:
                cm = 0
                for u in q:
                    cm |= (1 << u) | adj[u]
                cov.append(cm)
            # Run MWU for 200 steps to find hard weight vector w
            w = [1.0 / n] * n
            for t in range(200):
                best_val = -1.0
                best_i = 0
                for i, cm in enumerate(cov):
                    s = 0.0
                    for v in range(n):
                        if (cm >> v) & 1:
                            s += w[v]
                    if s > best_val:
                        best_val = s
                        best_i = i
                lb = 0.5 + 0.5 * sum(x * x for x in w)
                if best_val < lb - 1e-9:
                    strict_fails += 1
                    if best_val - lb < worst_strict_gap:
                        worst_strict_gap = best_val - lb
                if best_val < 0.5 - 1e-9:
                    half_fails += 1
                if best_val < worst_ratio:
                    worst_ratio = best_val
                cm = cov[best_i]
                for v in range(n):
                    if (cm >> v) & 1:
                        w[v] *= 0.85
                sw = sum(w)
                w = [x / sw for x in w]
            tested += 1
    print(f"alpha<=2 MWU test: graphs={tested}, strict_fails={strict_fails} (worst_gap={worst_strict_gap:.6f}), half_fails={half_fails}, worst_ratio={worst_ratio:.6f}")

# Part 2: Test Normalized Conditional Sampling on alpha<=3 digraphs!
def has_indep_4(n, M):
    for a in range(n):
        ma = M[a] & ~((1 << (a + 1)) - 1)
        while ma:
            la = ma & -ma
            b = la.bit_length() - 1
            mab = (M[a] & M[b]) & ~((1 << (b + 1)) - 1)
            while mab:
                lb = mab & -mab
                c = lb.bit_length() - 1
                if (M[a] & M[b] & M[c]) & ~((1 << (c + 1)) - 1):
                    return True
                mab ^= lb
            ma ^= la
    return False

def norm_sampling_alpha3_exp(n, adj, M, w):
    # Sample v1 ~ w/W
    # Then v2 ~ w/w(M(v1)) on M(v1) (if w(M(v1)) > 0)
    # Then v3 ~ w/w(M(v1) & M(v2)) on M(v1) & M(v2) (if > 0)
    # Compute E[w(N^+[Q])] where Q = {v1, (v2), (v3)} (maximal independent set!)
    W = sum(w)
    if W == 0:
        return 0.0
    exp_cov = 0.0
    for v1 in range(n):
        if w[v1] == 0: continue
        p1 = w[v1] / W
        c1 = (1 << v1) | adj[v1]
        m1 = M[v1]
        W1 = sum(w[u] for u in range(n) if (m1 >> u) & 1)
        if W1 == 0:
            cov_val = sum(w[x] for x in range(n) if (c1 >> x) & 1)
            exp_cov += p1 * cov_val
            continue
        for v2 in range(n):
            if not ((m1 >> v2) & 1) or w[v2] == 0: continue
            p2 = p1 * (w[v2] / W1)
            c2 = c1 | (1 << v2) | adj[v2]
            m2 = m1 & M[v2]
            W2 = sum(w[u] for u in range(n) if (m2 >> u) & 1)
            if W2 == 0:
                cov_val = sum(w[x] for x in range(n) if (c2 >> x) & 1)
                exp_cov += p2 * cov_val
                continue
            for v3 in range(n):
                if not ((m2 >> v3) & 1) or w[v3] == 0: continue
                p3 = p2 * (w[v3] / W2)
                c3 = c2 | (1 << v3) | adj[v3]
                cov_val = sum(w[x] for x in range(n) if (c3 >> x) & 1)
                exp_cov += p3 * cov_val
    return exp_cov / W

def test_a3_norm_sampling():
    random.seed(456)
    worst = 1.0
    fails = 0
    worst_info = None
    for n in [5, 6, 7, 8, 9, 10]:
        for _ in range(300):
            # Generate K4-free complement graph
            M = [0] * n
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            random.shuffle(pairs)
            p_ne = random.uniform(0.15, 0.7)
            for i, j in pairs:
                if random.random() < p_ne:
                    # check if adding (i,j) creates a K4 in M
                    common = M[i] & M[j]
                    creates_k4 = False
                    c = common
                    while c:
                        lc = c & -c
                        u = lc.bit_length() - 1
                        if common & M[u]:
                            creates_k4 = True
                            break
                        c ^= lc
                    if not creates_k4:
                        M[i] |= (1 << j)
                        M[j] |= (1 << i)
            adj = [0] * n
            for i in range(n):
                for j in range(i + 1, n):
                    if (M[i] >> j) & 1: continue
                    if random.random() < 0.5:
                        adj[i] |= (1 << j)
                    else:
                        adj[j] |= (1 << i)
            # Test uniform weight and random weights
            for w_type in range(5):
                if w_type == 0:
                    w = [1] * n
                else:
                    w = [random.randint(0, 5) for _ in range(n)]
                    if sum(w) == 0: w[0] = 1
                val = norm_sampling_alpha3_exp(n, adj, M, w)
                if val < worst:
                    worst = val
                    worst_info = (n, val, w, adj)
                if val < 0.5 - 1e-12:
                    fails += 1
    print(f"alpha<=3 norm sampling: fails={fails}, worst={worst:.6f}")
    if worst_info:
        print(f"  worst at n={worst_info[0]}, val={worst_info[1]:.6f}, w={worst_info[2]}")

test_a2_strict_bound()
test_a3_norm_sampling()
