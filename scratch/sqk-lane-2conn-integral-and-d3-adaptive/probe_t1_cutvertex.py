#!/usr/bin/env python3
"""
Probe Target 1:
1) Find minimal strictly oriented source-free digraphs D1 where EVERY QK of size <= n1//2 has c in Q1 (all_dist0).
2) Find minimal strictly oriented source-free digraphs D2 where EVERY QK of size <= n2//2 has dist(Q2, c) == 2 (all_dist2),
   and check whether every such Q2 also intersects N^+(c)!
3) Also check Case A2 (d^-_{D2}(c) == 0): can D1 (even n1) have every QK of size <= n1//2 have size == n1//2 AND dist == 2?
"""
import random

def all_small_qks(n, adj, max_sz=None):
    """Return list of QK bitmasks of size <= max_sz (default n//2)."""
    if max_sz is None:
        max_sz = n // 2
    all_mask = (1 << n) - 1
    undir = [0] * n
    reach2 = [0] * n
    for u in range(n):
        r = (1 << u) | adj[u]
        o = adj[u]
        while o:
            lb = o & -o
            v = lb.bit_length() - 1
            r |= adj[v]
            undir[u] |= (1 << v)
            undir[v] |= (1 << u)
            o ^= lb
        reach2[u] = r
    qks = []
    def dfs(idx, cur_mask, cur_sz, forb, cov):
        if cov == all_mask:
            qks.append(cur_mask)
            return
        if cur_sz == max_sz:
            return
        # Find first uncovered vertex? No, need all QKs (not just greedy)
        # Pruning: remaining vertices must be able to cover uncovered
        rem_cov = cov
        for v in range(idx, n):
            if not ((forb >> v) & 1):
                rem_cov |= reach2[v]
        if rem_cov != all_mask:
            return
        for v in range(idx, n):
            if (forb >> v) & 1:
                continue
            dfs(v + 1, cur_mask | (1 << v), cur_sz + 1,
                forb | (1 << v) | undir[v], cov | reach2[v])
    dfs(0, 0, 0, 0, 0)
    return qks

def dist_to_c(adj, qmask, c):
    if (qmask >> c) & 1:
        return 0
    m = qmask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if (adj[u] >> c) & 1:
            return 1
        m ^= lb
    return 2

def is_sf_oriented(n, adj):
    inn = [0] * n
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        o = adj[u]
        while o:
            lb = o & -o
            v = lb.bit_length() - 1
            if (adj[v] >> u) & 1:
                return False
            inn[v] += 1
            o ^= lb
    return all(x >= 1 for x in inn)

def random_sf_oriented(n, p=0.35, rng=None):
    if rng is None:
        rng = random
    adj = [0] * n
    # First give each vertex a random in-neighbor (avoiding digons)
    # Use a Hamiltonian cycle or random cycle cover to guarantee sf + oriented
    perm = list(range(n))
    rng.shuffle(perm)
    for i in range(n):
        u, v = perm[i], perm[(i + 1) % n]
        adj[u] |= (1 << v)
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if rng.random() < p:
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
    return adj

def random_sf_oriented_general(n, p=0.3, rng=None):
    # Can have sinks! Start with a cycle on a subset, then attach sinks/trees
    adj = [0] * n
    k = rng.randint(3, n)
    for i in range(k):
        adj[i] |= (1 << ((i + 1) % k))
    for v in range(k, n):
        u = rng.randrange(0, v)
        adj[u] |= (1 << v)
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if rng.random() < p:
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
    return adj

rng = random.Random(42)
for n in range(4, 10):
    cnt_all0 = 0
    cnt_all2 = 0
    cnt_all2_hit_out = 0
    cnt_all2_tight_even = 0
    ex_all0 = None
    ex_all2 = None
    ex_all2_hit = None
    trials = 4000 if n <= 7 else 2000
    for t in range(trials):
        p = rng.uniform(0.05, 0.5)
        adj = random_sf_oriented_general(n, p, rng) if t % 2 == 0 else random_sf_oriented(n, p, rng)
        qks = all_small_qks(n, adj)
        if not qks:
            print(f"SQK COUNTEREXAMPLE at n={n}!")
            break
        for c in range(n):
            dists = {dist_to_c(adj, q, c) for q in qks}
            if dists == {0}:
                cnt_all0 += 1
                if ex_all0 is None:
                    ex_all0 = (adj[:], c, qks[:])
            if dists == {2}:
                cnt_all2 += 1
                if ex_all2 is None:
                    ex_all2 = (adj[:], c, qks[:])
                if all((q & adj[c]) != 0 for q in qks):
                    cnt_all2_hit_out += 1
                    if ex_all2_hit is None:
                        ex_all2_hit = (adj[:], c, qks[:])
                if n % 2 == 0 and all(bin(q).count('1') == n // 2 for q in qks):
                    cnt_all2_tight_even += 1
    print(f"n={n}: all_dist0={cnt_all0}, all_dist2={cnt_all2}, all_dist2_hit_N+={cnt_all2_hit_out}, all_dist2_tight_even={cnt_all2_tight_even}")
    if ex_all0:
        adj, c, qks = ex_all0
        print(f"  ex_all0 (c={c}, #qks={len(qks)}): {[bin(x) for x in adj]}")
    if ex_all2_hit:
        adj, c, qks = ex_all2_hit
        print(f"  ex_all2_hit_N+ (c={c}, #qks={len(qks)}): {[bin(x) for x in adj]}")
