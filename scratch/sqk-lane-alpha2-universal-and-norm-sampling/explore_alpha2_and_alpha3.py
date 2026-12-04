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
        M[u] = full ^ (1 << u) ^ adj[u] ^ in_adj[u]
    return M, in_adj

def has_indep_3(n, M):
    for u in range(n):
        mu = M[u]
        m = mu & ~((1 << (u + 1)) - 1)
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (mu & M[v]) & ~((1 << (v + 1)) - 1):
                return True
            m ^= lsb
    return False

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

def check_max_f_and_greedy(n, adj, trials=20):
    B = get_B(n, adj)
    M, in_adj = get_non_adj(n, adj)
    if has_indep_3(n, M):
        return None
    qks = all_qks_alpha2(n, adj, B, M)
    h1_fail = 0
    for u in range(n):
        m = M[u] & ~((1 << (u + 1)) - 1)
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (B[u] & B[v]) != 0:
                h1_fail += 1
            m ^= lsb
    h2_fail = 0
    for u in range(n):
        if B[u] != 0:
            ok = False
            m = M[u]
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                if (B[u] & B[v]) == 0:
                    ok = True
                    break
                m ^= lsb
            if not ok:
                h2_fail += 1
    if h1_fail == 0 and h2_fail == 0:
        return ("H1H2_OK", h1_fail, h2_fail, len(qks), 1.0)
    min_best = 1.0
    for _ in range(trials):
        w = [random.randint(0, 5) for _ in range(n)]
        if sum(w) == 0:
            w[0] = 1
        W = sum(w)
        best = 0
        for q in qks:
            cov = 0
            for u in q:
                cov |= (1 << u) | adj[u]
            s = 0
            m = cov
            while m:
                lsb = m & -m
                s += w[lsb.bit_length() - 1]
                m ^= lsb
            if s > best:
                best = s
        if best / W < min_best:
            min_best = best / W
    return ("FAIL_H1H2", h1_fail, h2_fail, len(qks), min_best)

def gen_alpha2_digraph(n, p_nonedge=0.2, p_digon=0.1, source_free=True):
    M = [0] * n
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    random.shuffle(pairs)
    for i, j in pairs:
        if random.random() < p_nonedge:
            if (M[i] & M[j]) == 0:
                M[i] |= (1 << j)
                M[j] |= (1 << i)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if (M[i] >> j) & 1:
                continue
            r = random.random()
            if r < p_digon:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
            elif r < p_digon + (1 - p_digon) / 2:
                adj[i] |= (1 << j)
            else:
                adj[j] |= (1 << i)
    if source_free:
        _, in_adj = get_non_adj(n, adj)
        for u in range(n):
            if in_adj[u] == 0:
                return None
    return adj

random.seed(42)
counts = {"H1H2_OK": 0, "FAIL_H1H2": 0}
global_min = 1.0
h1_fail_examples = []
for n in [6, 8, 10, 12]:
    for _ in range(300):
        adj = gen_alpha2_digraph(n, p_nonedge=random.uniform(0.05, 0.45), p_digon=random.uniform(0.0, 0.2))
        if adj is None:
            continue
        res = check_max_f_and_greedy(n, adj, trials=10)
        if res is None:
            continue
        tag, h1f, h2f, nqk, mb = res
        counts[tag] += 1
        if mb < global_min:
            global_min = mb
        if h1f > 0 and len(h1_fail_examples) < 5:
            h1_fail_examples.append((n, h1f, h2f, adj))

print("Random alpha<=2 stats:", counts, "min_best_cov:", global_min)
print("Sample H1-fail examples:", [(x[0], x[1], x[2]) for x in h1_fail_examples])

def test_strong_sim_mw(n, adj, iters=600):
    B = get_B(n, adj)
    M, _ = get_non_adj(n, adj)
    qks = all_qks_alpha2(n, adj, B, M)
    a = [1.0 / (2 * n)] * n
    b = [1.0 / (2 * n)] * n
    cov_masks = []
    q_masks = []
    for q in qks:
        cm = 0
        qm = 0
        for u in q:
            cm |= (1 << u) | adj[u]
            qm |= (1 << u)
        cov_masks.append(cm)
        q_masks.append(qm)
    p = [0.0] * len(qks)
    eta = 0.2
    for t in range(1, iters + 1):
        best_val = -1.0
        best_i = 0
        sum_b = sum(b)
        for i in range(len(qks)):
            cm = cov_masks[i]
            qm = q_masks[i]
            val = sum_b
            for v in range(n):
                if (cm >> v) & 1:
                    val += a[v]
                if (qm >> v) & 1:
                    val -= b[v]
            if val > best_val:
                best_val = val
                best_i = i
        p[best_i] += 1.0
        cm = cov_masks[best_i]
        qm = q_masks[best_i]
        for v in range(n):
            if (cm >> v) & 1:
                a[v] *= (1.0 - eta)
            if not ((qm >> v) & 1):
                b[v] *= (1.0 - eta)
        s = sum(a) + sum(b)
        a = [x / s for x in a]
        b = [x / s for x in b]
        if t % 200 == 0:
            eta *= 0.5
    p = [x / iters for x in p]
    min_cov = min(sum(p[i] for i in range(len(qks)) if (cov_masks[i] >> v) & 1) for v in range(n))
    max_inQ = max(sum(p[i] for i in range(len(qks)) if (q_masks[i] >> v) & 1) for v in range(n))
    return min_cov, max_inQ

worst_strongsim = (1.0, 0.0)
suspects = []
for n in [4, 5, 6, 8]:
    for _ in range(80):
        adj = gen_alpha2_digraph(n, p_nonedge=random.uniform(0.0, 0.4), p_digon=random.uniform(0.0, 0.2))
        if adj is None: continue
        mc, mq = test_strong_sim_mw(n, adj, iters=600)
        if mc < 0.49 or mq > 0.51:
            suspects.append((n, mc, mq, adj))
        if min(mc, 1 - mq) < min(worst_strongsim[0], 1 - worst_strongsim[1]):
            worst_strongsim = (mc, mq)
print("Worst StrongSim on random alpha<=2 (n=4..8):", worst_strongsim, "suspects:", len(suspects))
for s in suspects[:5]:
    print("  Suspect:", s[0], f"mc={s[1]:.4f} mq={s[2]:.4f}")
