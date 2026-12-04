import random

def min_qk_size(n, adj):
    full = (1 << n) - 1
    out2 = [0] * n
    in_adj = [0] * n
    for u in range(n):
        m = (1 << u) | adj[u]
        a = adj[u]
        while a:
            lb = a & -a
            v = lb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m |= adj[v]
            a ^= lb
        out2[u] = m
    best = n + 1
    def bt(idx, cur_mask, cov_mask, sz):
        nonlocal best
        if sz >= best:
            return
        if cov_mask == full:
            best = sz
            return
        if idx == n:
            return
        if ((adj[idx] | in_adj[idx]) & cur_mask) == 0:
            bt(idx + 1, cur_mask | (1 << idx), cov_mask | out2[idx], sz + 1)
        bt(idx + 1, cur_mask, cov_mask, sz)
    bt(0, 0, 0, 0)
    return best

random.seed(42)
fails = 0
for trial in range(3000):
    n = random.randint(4, 12)
    p = random.uniform(0.08, 0.55)
    adj = [0] * n
    indeg = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                adj[u] |= (1 << v)
                indeg[v] += 1
    s = sum(1 for v in range(n) if indeg[v] == 0)
    q = min_qk_size(n, adj)
    if q > (n + s) // 2:
        fails += 1
        print(f"FAIL: n={n}, s={s}, min_qk={q} > {(n+s)//2}, adj={adj}")
        break
print(f"Tested 3000 random digraphs: fails={fails}")
