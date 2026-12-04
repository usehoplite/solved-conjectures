import random

def check_graph(n, adj):
    out_m = [0] * n
    in_m = [0] * n
    for u in range(n):
        for v in adj[u]:
            if u != v:
                out_m[u] |= (1 << v)
                in_m[v] |= (1 << u)
    for u in range(n):
        if out_m[u] == 0 or in_m[u] == 0:
            return None
    d_in = [in_m[u].bit_count() for u in range(n)]
    d_out = [out_m[u].bit_count() for u in range(n)]
    S = [0] * n
    T = [0] * n
    A_sz = [0] * n
    for v in range(n):
        np = (1 << v) | out_m[v]
        s = 0
        for u in range(n):
            if (np >> u) & 1: continue
            if (in_m[u] & ~np) == 0:
                s |= (1 << u)
                A_sz[u] += 1
        S[v] = s
        t = 0
        tmp = s
        while tmp:
            b = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            t |= out_m[b]
        T[v] = t & ~(np | s)
    for x in range(n):
        min_du = min(d_in[u] for u in range(n) if (in_m[x] >> u) & 1)
        assert A_sz[x] <= min_du, f"A(x)={A_sz[x]} > min_du={min_du}"
    min_delta = min(S[v].bit_count() - d_out[v] for v in range(n))
    min_uplus_gap = min(S[v].bit_count() - d_out[v] - T[v].bit_count() for v in range(n))
    return min_delta, min_uplus_gap

random.seed(42)
max_min_delta_d4 = -100
for trial in range(5000):
    n = random.randint(4, 24)
    adj = [set([(i + 1) % n]) for i in range(n)]
    din = [1] * n
    for _ in range(random.randint(0, 3 * n)):
        u = random.randrange(n)
        v = random.randrange(n)
        if u != v and v not in adj[u] and din[v] < 4:
            adj[u].add(v)
            din[v] += 1
    res = check_graph(n, adj)
    assert res is not None
    md, mg = res
    max_min_delta_d4 = max(max_min_delta_d4, md)
    assert md <= 1, f"Delta^-<=4 digons violated! md={md}"
print(f"PASS 5000 random sink-free Delta^-(D) <= 4 (WITH DIGONS): max(min_v Delta(v)) = {max_min_delta_d4} <= +1")

max_min_gap_d5 = -100
for trial in range(5000):
    n = random.randint(5, 24)
    adj = [set([(i + 1) % n]) for i in range(n)]
    din = [1] * n
    for _ in range(random.randint(0, 4 * n)):
        u = random.randrange(n)
        v = random.randrange(n)
        if u != v and v not in adj[u] and u not in adj[v] and din[v] < 5:
            adj[u].add(v)
            din[v] += 1
    res = check_graph(n, adj)
    assert res is not None
    md, mg = res
    max_min_gap_d5 = max(max_min_gap_d5, mg)
    assert mg <= 1, f"Oriented Delta^-<=5 violated! mg={mg}"
print(f"PASS 5000 random ORIENTED sink-free Delta^-(D) <= 5: max(min_v (Delta(v)-|T(v)|)) = {max_min_gap_d5} <= +1")
