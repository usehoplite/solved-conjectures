#!/usr/bin/env python3
"""Check dichromatic number bounds of Brandt-Grundbacher T_36."""

def build_t36():
    verts = [(i, j, k) for i in range(4) for j in (1, 2, 3) for k in (1, 2, 3)]
    idx = {v: r for r, v in enumerate(verts)}
    n = len(verts)
    def cyc_next(x): return (x % 3) + 1
    def cyc_prev(x): return ((x - 2) % 3) + 1
    adj = [0] * n
    def add_arc(u, v):
        adj[idx[u]] |= (1 << idx[v])
    for i in range(4):
        for j in (1, 2, 3):
            for k in (1, 2, 3):
                add_arc((i, j, k), (i, j, cyc_next(k)))
    for i in range(4):
        for j in (1, 2, 3):
            for k1 in (1, 2, 3):
                for k2 in (1, 2, 3):
                    add_arc((i, j, k1), (i, cyc_next(j), k2))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for l in (1, 2, 3):
                for r in (1, 2, 3):
                    add_arc((0, j, k), (j, l, r))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for l in (1, 2, 3):
                for r in (1, 2, 3):
                    if k == l:
                        add_arc((0, j, k), (cyc_prev(j), l, r))
                    else:
                        add_arc((cyc_prev(j), l, r), (0, j, k))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for r in (1, 2, 3):
                for l in (1, 2, 3):
                    if k == l:
                        add_arc((0, j, k), (cyc_next(j), r, l))
                    else:
                        add_arc((cyc_next(j), r, l), (0, j, k))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for r1 in (1, 2, 3):
                for r2 in (1, 2, 3):
                    for l in (1, 2, 3):
                        if k == cyc_prev(l):
                            add_arc((j, k, r1), (cyc_prev(j), r2, l))
                        else:
                            add_arc((cyc_prev(j), r2, l), (j, k, r1))
    return verts, adj

def max_transitive_size(n, adj):
    # Longest chain in tournament: v1 -> v2 -> ... -> vk where vi -> vj for all i < j
    memo = {}
    def dfs(cand):
        if cand == 0:
            return 0
        if cand in memo:
            return memo[cand]
        best = 0
        m = cand
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            val = 1 + dfs(cand & adj[u])
            if val > best:
                best = val
        memo[cand] = best
        return best
    return dfs((1 << n) - 1)

if __name__ == "__main__":
    verts, adj = build_t36()
    n = len(verts)
    mt = max_transitive_size(n, adj)
    print(f"T_36: n={n}, max transitive subtournament size = {mt}, lower bound on chi_vec(T_36) >= {(n + mt - 1) // mt}")
    # Also check Central_9
    c9_adj = [adj[i] & ((1 << 9) - 1) for i in range(9)]
    mt9 = max_transitive_size(9, c9_adj)
    print(f"Central_9: n=9, max transitive size = {mt9}, chi_vec >= {(9 + mt9 - 1) // mt9}")
