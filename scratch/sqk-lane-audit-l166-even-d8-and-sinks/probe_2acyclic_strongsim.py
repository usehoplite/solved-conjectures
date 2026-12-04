import random
from probe_strongsim_d2_d3 import is_qk, reach1_set

def all_qks_small(adj):
    """Enumerate all QKs of small digraph (n <= 12) by backtracking on independent sets."""
    n = len(adj)
    # undirected conflict mask
    conf = [0] * n
    for u in range(n):
        conf[u] |= (1 << u)
        for v in adj[u]:
            conf[u] |= (1 << v)
            conf[v] |= (1 << u)
    out_mask = [0] * n
    for u in range(n):
        m = 1 << u
        for v in adj[u]: m |= (1 << v)
        out_mask[u] = m
    out2_mask = [0] * n
    for u in range(n):
        m = out_mask[u]
        for v in adj[u]: m |= out_mask[v]
        out2_mask[u] = m
    full = (1 << n) - 1
    qks = []
    def bt(idx, cur_mask, cur_r2, avail):
        if cur_r2 == full:
            qks.append(cur_mask)
            return
        if idx == n:
            return
        # branch on remaining vertices in avail
        m = avail >> idx
        if not m:
            return
        # pick next available
        for v in range(idx, n):
            if (avail >> v) & 1:
                bt(v + 1, cur_mask | (1 << v), cur_r2 | out2_mask[v], avail & ~conf[v])
    bt(0, 0, 0, full)
    return qks, out_mask

def has_2_cover(n, qks, out_mask):
    full = (1 << n) - 1
    r1s = []
    for q in qks:
        r = 0
        tmp = q
        while tmp:
            b = tmp & -tmp
            v = b.bit_length() - 1
            r |= out_mask[v]
            tmp ^= b
        r1s.append(r)
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (r1s[i] | r1s[j]) == full:
                return True
    return False

rng = random.Random(77)
fails_2acyc = 0
for t in range(300):
    n = rng.randint(5, 10)
    k = rng.randint(2, n - 2)
    A = list(range(k))
    B = list(range(k, n))
    adj = [set() for _ in range(n)]
    for i in range(k):
        for j in range(i + 1, k):
            if rng.random() < 0.45: adj[i].add(j)
    for i in range(k, n):
        for j in range(i + 1, n):
            if rng.random() < 0.45: adj[i].add(j)
    for a in A:
        for b in B:
            r = rng.random()
            if r < 0.30: adj[a].add(b)
            elif r < 0.60: adj[b].add(a)
    in_deg = [0] * n
    for u in range(n):
        for v in adj[u]: in_deg[v] += 1
    for v in range(n):
        if in_deg[v] == 0:
            u = rng.choice(B if v in A else A)
            adj[v].discard(u); adj[u].add(v)
    qks, out_mask = all_qks_small(adj)
    if not has_2_cover(n, qks, out_mask):
        fails_2acyc += 1
        print(f"  FAIL 2-acyclic 2-Cover on trial {t}, n={n}, #QKs={len(qks)}")
print(f"2-acyclic SF digraphs failing 2-Disjoint-QK N^+-Cover: {fails_2acyc}/300")
