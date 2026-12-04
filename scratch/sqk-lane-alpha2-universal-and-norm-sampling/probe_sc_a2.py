import random
from probe_universal_a2_and_a3 import get_B, get_non_adj, all_qks_alpha2, gen_alpha2

def is_strongly_connected(n, adj):
    # BFS from 0 in adj and reverse adj
    for graph in [adj, [sum(((adj[u] >> v) & 1) << u for u in range(n)) for v in range(n)]]:
        seen = 1
        q = [0]
        while q:
            u = q.pop()
            m = graph[u] & ~seen
            while m:
                v = (m & -m).bit_length() - 1
                seen |= (1 << v)
                q.append(v)
                m &= m - 1
        if seen != (1 << n) - 1:
            return False
    return True

random.seed(42)
sc_total = 0
sc_h1_fail = 0
sc_h2_fail = 0
h1_ex = None
h2_ex = None
for n in [4, 5, 6, 7, 8, 9, 10]:
    for _ in range(800):
        adj = gen_alpha2(n, random.uniform(0.05, 0.5), random.uniform(0.0, 0.1))
        if not is_strongly_connected(n, adj):
            continue
        sc_total += 1
        B = get_B(n, adj)
        M, _ = get_non_adj(n, adj)
        h1f = 0
        for u in range(n):
            m = M[u] & ~((1 << (u + 1)) - 1)
            while m:
                v = (m & -m).bit_length() - 1
                if (B[u] & B[v]) != 0:
                    h1f += 1
                m &= m - 1
        h2f = 0
        for u in range(n):
            if B[u] != 0:
                ok = False
                m = M[u]
                while m:
                    v = (m & -m).bit_length() - 1
                    if (B[u] & B[v]) == 0:
                        ok = True; break
                    m &= m - 1
                if not ok:
                    h2f += 1
        if h1f > 0:
            sc_h1_fail += 1
            if h1_ex is None: h1_ex = (n, adj, B, M)
        if h2f > 0:
            sc_h2_fail += 1
            if h2_ex is None: h2_ex = (n, adj, B, M)

print(f"SC alpha<=2: total={sc_total}, h1_fail={sc_h1_fail}, h2_fail={sc_h2_fail}")
if h1_ex:
    n, adj, B, M = h1_ex
    print(f"Smallest SC H1-fail: n={n}")
    for u in range(n):
        print(f"  u={u}: adj={bin(adj[u])}, B={bin(B[u])}, M={bin(M[u])}")
if h2_ex:
    n, adj, B, M = h2_ex
    print(f"Smallest SC H2-fail: n={n}")
    for u in range(n):
        print(f"  u={u}: adj={bin(adj[u])}, B={bin(B[u])}, M={bin(M[u])}")
