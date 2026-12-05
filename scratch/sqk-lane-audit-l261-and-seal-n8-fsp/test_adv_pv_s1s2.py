from fractions import Fraction
import random

def precompute(n, adj):
    np = [(1 << v) | adj[v] for v in range(n)]
    r2 = [0] * n
    for v in range(n):
        m = np[v]
        x = m
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            x |= adj[u]
            m ^= lsb
        r2[v] = x
    G = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                G[u] |= (1 << v)
    return np, r2, G

def w_mask(w, mask):
    s = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        s += w[u]
        m ^= lsb
    return s

def eval_pv_int(n, adj, w):
    full = (1 << n) - 1
    np, r2, G = precompute(n, adj)
    W = sum(w)
    best_loc = 0
    best_ful = 0
    for v in range(n):
        ng = G[v]
        if ng == 0:
            if r2[v] == full:
                val = w_mask(w, np[v])
                if val > best_loc: best_loc = val
                if val > best_ful: best_ful = val
        else:
            best_y = -1; best_k = (-1, -1)
            best_yf = -1; best_kf = (-1, -1)
            m = ng
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                cov_ng = np[y] & ng
                k = (w_mask(w, cov_ng), bin(cov_ng).count('1'))
                if k > best_k: best_k, best_y = k, y
                cov_all = np[v] | np[y]
                kf = (w_mask(w, cov_all), bin(cov_all).count('1'))
                if kf > best_kf: best_kf, best_yf = kf, y
                m ^= lsb
            if (r2[v] | r2[best_y]) == full:
                val = w_mask(w, np[v] | np[best_y])
                if val > best_loc: best_loc = val
            if (r2[v] | r2[best_yf]) == full:
                val = w_mask(w, np[v] | np[best_yf])
                if val > best_ful: best_ful = val
    return best_loc / W, best_ful / W

rng = random.Random(2026)
for mode in ['local', 'full']:
    best_ratio = 2.0
    best_case = None
    for trial in range(100):
        n1 = rng.randint(3, 5)
        n2 = rng.randint(3, 5)
        n = n1 + n2
        adj = [0] * n
        for u in range(n1):
            for v in range(u + 1, n1):
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        for u in range(n1, n):
            for v in range(u + 1, n):
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        for u in range(n1):
            for v in range(n1, n):
                s = rng.randrange(3)
                if s == 1: adj[u] |= (1 << v)
                elif s == 2: adj[v] |= (1 << u)
        w = [rng.randint(0, 10) for _ in range(n)]
        if sum(w) == 0: w[0] = 1
        val = eval_pv_int(n, adj, w)[0 if mode == 'local' else 1]
        for step in range(250):
            cand_adj = list(adj)
            cand_w = list(w)
            if rng.random() < 0.5:
                # mutate graph
                if rng.random() < 0.4:
                    u, v = rng.sample(range(n1), 2) if rng.random() < 0.5 else rng.sample(range(n1, n), 2)
                    if (cand_adj[u] >> v) & 1:
                        cand_adj[u] ^= (1 << v); cand_adj[v] |= (1 << u)
                    else:
                        cand_adj[v] ^= (1 << u); cand_adj[u] |= (1 << v)
                else:
                    u = rng.randrange(n1); v = rng.randrange(n1, n)
                    cand_adj[u] &= ~(1 << v); cand_adj[v] &= ~(1 << u)
                    s = rng.randrange(3)
                    if s == 1: cand_adj[u] |= (1 << v)
                    elif s == 2: cand_adj[v] |= (1 << u)
            else:
                idx = rng.randrange(n)
                cand_w[idx] = max(0, cand_w[idx] + rng.choice([-3, -1, 1, 3]))
                if sum(cand_w) == 0: cand_w[idx] = 1
            v_c = eval_pv_int(n, cand_adj, cand_w)[0 if mode == 'local' else 1]
            if v_c <= val:
                adj, w, val = cand_adj, cand_w, v_c
        if val < best_ratio:
            best_ratio = val
            best_case = (n1, n2, adj, w)
    print(f"Adversarial hill-climb P_v({mode}): min ratio = {best_ratio:.4f}, n1={best_case[0]}, n2={best_case[1]}, w={best_case[3]}")
    if best_ratio < 0.5:
        print(f"  COUNTEREXAMPLE TO P_v({mode}): adj={best_case[2]}")
