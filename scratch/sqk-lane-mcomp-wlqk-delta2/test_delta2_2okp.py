#!/usr/bin/env python3
import random

def has_directed_cycle(n, adj, mask):
    in_deg = [0] * n
    verts = [v for v in range(n) if (mask >> v) & 1]
    for u in verts:
        a = adj[u] & mask
        while a:
            lb = a & -a
            v = lb.bit_length() - 1
            in_deg[v] += 1
            a ^= lb
    q = [v for v in verts if in_deg[v] == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        a = adj[u] & mask
        while a:
            lb = a & -a
            v = lb.bit_length() - 1
            in_deg[v] -= 1
            if in_deg[v] == 0:
                q.append(v)
            a ^= lb
    return cnt < len(verts)

def is_2_acyclic(n, adj):
    full = (1 << n) - 1
    for mask in range(1 << (n - 1)):
        if not has_directed_cycle(n, adj, mask) and not has_directed_cycle(n, adj, full ^ mask):
            return True
    return False

def is_okp(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    if k == 0: return True
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if (adj[u] >> v) & 1:
                sub_adj[i] |= (1 << j)
    for S in range(1, 1 << k):
        ok = False
        K = S
        while K:
            dom = K
            indep = True
            tmp = K
            while tmp:
                lb = tmp & -tmp
                u = lb.bit_length() - 1
                if sub_adj[u] & K:
                    indep = False
                    break
                dom |= sub_adj[u]
                tmp ^= lb
            if indep and (dom & S) == S:
                ok = True
                break
            K = (K - 1) & S
        if not ok:
            return False
    return True

def is_2_okp(n, adj):
    full = (1 << n) - 1
    for mask in range(1 << (n - 1)):
        if is_okp(n, adj, mask) and is_okp(n, adj, full ^ mask):
            return True
    return False

def gen_2reg(n, allow_digons):
    for _ in range(200):
        p1 = list(range(n))
        p2 = list(range(n))
        random.shuffle(p1)
        random.shuffle(p2)
        ok = True
        adj = [0] * n
        for i in range(n):
            if p1[i] == i or p2[i] == i or p1[i] == p2[i]:
                ok = False; break
            adj[i] |= (1 << p1[i]) | (1 << p2[i])
        if not ok: continue
        if not allow_digons:
            for i in range(n):
                for j in range(i + 1, n):
                    if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                        ok = False; break
                if not ok: break
        if ok:
            return adj
    return None

random.seed(123)
for allow_digons in [False, True]:
    non_2acyc = 0
    non_2okp = 0
    tested = 0
    for n in range(3 if allow_digons else 5, 11):
        for _ in range(40):
            adj = gen_2reg(n, allow_digons)
            if adj is None: continue
            tested += 1
            if not is_2_acyclic(n, adj):
                non_2acyc += 1
                if not is_2_okp(n, adj):
                    non_2okp += 1
                    print("NON-2-OKP FOUND!", allow_digons, n, adj)
    print(f"allow_digons={allow_digons}: tested={tested}, non_2acyclic={non_2acyc}, non_2okp={non_2okp}")
