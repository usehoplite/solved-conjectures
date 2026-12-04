import random
from test_4col_rl_refutation import Nplus_closed, all_qks, all_dh_assignments, can_extend_dh

def bipartite_out_kernel(adj, A, B):
    K = set()
    remA, remB = set(A), set(B)
    while remA or remB:
        rem = remA | remB
        srcs = {u for u in rem if not any(u in adj[v] for v in rem)}
        if not srcs:
            K |= remA
            break
        K |= srcs
        cov = Nplus_closed(adj, srcs) & rem
        remA -= cov
        remB -= cov
    return frozenset(K)

def thm3_qks(adj, R, C1, C2, C3):
    rem = set(R)
    layers = []
    while rem:
        srcs = {u for u in rem if not any(u in adj[v] for v in rem)}
        if not srcs:
            break
        layers.append(srcs)
        rem -= (Nplus_closed(adj, srcs) & rem)
    c1, c2, c3 = C1 & rem, C2 & rem, C3 & rem
    res = []
    for (a, b) in [(c1, c2), (c2, c3), (c3, c1), (c2, c1), (c3, c2), (c1, c3)]:
        K = set(bipartite_out_kernel(adj, a, b))
        for L in reversed(layers):
            K |= L
        res.append(frozenset(K))
    return res

def build_f12_qks(n, adj, C):
    full = set(range(n))
    qks = set()
    for c in range(4):
        A = Nplus_closed(adj, C[c])
        R = full - A
        if not R:
            qks.add(frozenset(C[c]))
            continue
        others = [C[j] & R for j in range(4) if j != c]
        for Qr in thm3_qks(adj, R, others[0], others[1], others[2]):
            Qt = set(Qr) | (C[c] - Nplus_closed(adj, Qr))
            qks.add(frozenset(Qt))
    return list(qks)

def has_dh(n, adj, qks):
    covs = sorted(set(Nplus_closed(adj, Q) for Q in qks), key=lambda s: -len(s))
    max_covs = []
    for M in covs:
        if not any(M < X for X in max_covs):
            max_covs.append(M)
    opts = {v: [M for M in max_covs if v in M] for v in range(n)}
    if any(not opts[v] for v in range(n)):
        return False
    order = sorted(range(n), key=lambda v: len(opts[v]))
    assign = {}
    def dfs(idx):
        if idx == n:
            return True
        v = order[idx]
        for M in opts[v]:
            if all((u in M or v in Mu) for u, Mu in assign.items()):
                assign[v] = M
                if dfs(idx + 1):
                    return True
                del assign[v]
        return False
    return dfs(0)

def main():
    # 1. Verify 16-vertex 0/4 Color-Class RL refutation (2 copies of best_ex with c0 <-> c3 swapped in copy 2)
    adj8 = [
        {7}, {0, 6}, {4}, {2}, {3}, set(), {5, 7}, {1, 2}
    ]
    n = 16
    adj16 = [set() for _ in range(n)]
    for u in range(8):
        adj16[u] = set(adj8[u])
        adj16[u + 8] = {v + 8 for v in adj8[u]}
    # Copy 1 colors: 0,4->c0; 1,5->c1; 2,6->c2; 3,7->c3
    # Copy 2 colors (swap c0 and c3): 8,12->c3; 9,13->c1; 10,14->c2; 11,15->c0
    C16 = [
        {0, 4, 11, 15},
        {1, 5, 9, 13},
        {2, 6, 10, 14},
        {3, 7, 8, 12},
    ]
    # Verify proper 4-coloring
    for c in range(4):
        for u in C16[c]:
            assert not (adj16[u] & C16[c]), "Not a proper 4-coloring!"

    # Check F12 DH on best_ex and on D16!
    C8 = [{0, 4}, {1, 5}, {2, 6}, {3, 7}]
    f12_8 = build_f12_qks(8, adj8, C8)
    f12_16 = build_f12_qks(16, adj16, C16)
    print(f"best_ex (n=8): |F12|={len(f12_8)}, F12_DH={has_dh(8, adj8, f12_8)}")
    print(f"D16 (0/4 Color-Class RL refutation, n=16): |F12|={len(f12_16)}, F12_DH={has_dh(16, adj16, f12_16)}")

    # Test F12_DH on 1,000 random 4-colorable digraphs (sparse & dense, n=8, 10, 12)
    rng = random.Random(20261204)
    for n in [8, 10, 12]:
        C = [{i for i in range(n) if i % 4 == c} for c in range(4)]
        tested = 0
        f12_fail = 0
        for trial in range(400):
            density = rng.choice([0.3, 0.5, 0.7, 0.9])
            digons = (trial % 4 == 0)
            adj = [set() for _ in range(n)]
            for u in range(n):
                for v in range(u + 1, n):
                    if u % 4 == v % 4: continue
                    r = rng.random()
                    if not digons:
                        if r < density / 2: adj[u].add(v)
                        elif r < density: adj[v].add(u)
                    else:
                        if r < density * 0.4: adj[u].add(v)
                        elif r < density * 0.8: adj[v].add(u)
                        elif r < density: adj[u].add(v); adj[v].add(u)
            for v in range(n):
                if not any(v in adj[u] for u in range(n)):
                    adj[(v + 1) % n].add(v)
            tested += 1
            f12 = build_f12_qks(n, adj, C)
            if not has_dh(n, adj, f12):
                f12_fail += 1
        print(f"Random 4-col n={n}: tested={tested}, F12_DH_fail={f12_fail}")

if __name__ == "__main__":
    main()
