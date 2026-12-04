#!/usr/bin/env python3
from fractions import Fraction

def get_qks(n, adj):
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    npp = [0] * n
    for u in range(n):
        m = (1 << u) | adj[u]
        a = adj[u]
        while a:
            lb = a & -a
            v = lb.bit_length() - 1
            m |= adj[v]
            a ^= lb
        npp[u] = m

    qks = []
    def bt_is(idx, cur, blocked, dom):
        if idx == n:
            if dom == full:
                qks.append(cur)
            return
        bt_is(idx + 1, cur, blocked, dom)
        if not ((blocked >> idx) & 1):
            bt_is(idx + 1, cur | (1 << idx), blocked | adj[idx] | in_adj[idx] | (1 << idx), dom | npp[idx])
    bt_is(0, 0, 0, 0)
    return qks

def get_mcomp(n, adj):
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    npp = [0] * n
    for u in range(n):
        m = (1 << u) | adj[u]
        a = adj[u]
        while a:
            lb = a & -a
            v = lb.bit_length() - 1
            m |= adj[v]
            a ^= lb
        npp[u] = m

    mcomp = set()
    for u in range(n):
        M_mask = full ^ ((1 << u) | adj[u] | in_adj[u])
        verts = [v for v in range(n) if (M_mask >> v) & 1]
        k = len(verts)
        if k == 0:
            if npp[u] == full:
                mcomp.add(1 << u)
            continue
        sub_adj = [0] * k
        for i, v in enumerate(verts):
            for j, w in enumerate(verts):
                if (adj[v] >> w) & 1:
                    sub_adj[i] |= (1 << j)
        sub_qks = get_qks(k, sub_adj)
        for sq in sub_qks:
            Q = 1 << u
            dom = npp[u]
            tmp = sq
            while tmp:
                lb = tmp & -tmp
                i = lb.bit_length() - 1
                v = verts[i]
                Q |= (1 << v)
                dom |= npp[v]
                tmp ^= lb
            if dom == full:
                mcomp.add(Q)
    return sorted(mcomp)

def check_uncovered(n, adj, mcomp):
    cov = 0
    for Q in mcomp:
        npQ = Q
        tmp = Q
        while tmp:
            lb = tmp & -tmp
            u = lb.bit_length() - 1
            npQ |= adj[u]
            tmp ^= lb
        cov |= npQ
    uncov = ((1 << n) - 1) ^ cov
    return uncov

G9 = [320, 192, 384, 65, 130, 260, 32, 8, 16]
mc9 = get_mcomp(9, G9)
print("G9 mcomp sets:", [[i for i in range(9) if (q>>i)&1] for q in mc9])
print("G9 uncovered:", check_uncovered(9, G9, mc9))

union_mc9 = 0
for q in mc9: union_mc9 |= q
never = [i for i in range(9) if not ((union_mc9 >> i) & 1)]
print("G9 vertices never in M-Comp:", never)

found = 0
for in_mask in range(1, 8):
    real_in = 0
    for b in range(3):
        if (in_mask >> b) & 1:
            real_in |= (1 << (6 + b))
    for out_mask in range(0, 1 << 9):
        if out_mask & real_in:
            continue
        adj = list(G9) + [out_mask]
        for v in range(9):
            if (real_in >> v) & 1:
                adj[v] |= (1 << 9)
        mc = get_mcomp(10, adj)
        if not mc:
            print("EMPTY M-COMP! in=", [i for i in range(9) if (real_in>>i)&1], "out=", [i for i in range(9) if (out_mask>>i)&1])
            found += 1
            break
        uncov = check_uncovered(10, adj, mc)
        if uncov:
            print("UNCOVERED VERTEX! WLQK=0! uncov=", [i for i in range(10) if (uncov>>i)&1],
                  "in=", [i for i in range(9) if (real_in>>i)&1],
                  "out=", [i for i in range(9) if (out_mask>>i)&1],
                  "|mcomp|=", len(mc), "mcomp=", [[i for i in range(10) if (q>>i)&1] for q in mc])
            found += 1
            if found >= 5:
                break
    if found >= 5:
        break
print("Total found (1-vertex extension of G9):", found)
