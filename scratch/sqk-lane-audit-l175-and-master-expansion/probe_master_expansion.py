from fractions import Fraction
import itertools
from math import comb

def check_digraph(n, adj, name=""):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            assert u != v, "loop"
            in_adj[v].add(u)
    d_out = [len(adj[u]) for u in range(n)]
    d_in = [len(in_adj[u]) for u in range(n)]
    assert min(d_in) >= 1, "has source"
    e = 1 if n % 2 == 0 else 0
    g = [sum(Fraction(1, d_in[u]) for u in adj[x]) for x in range(n)]
    assert sum(g) == n

    min_3b = None
    min_thm2_sharp = None
    min_mfde1 = None
    m_vals = [0] * n
    for y in range(n):
        Np = adj[y] | {y}
        S = {s for s in range(n) if s not in Np and in_adj[s].issubset(Np)}
        for s in S:
            m_vals[s] += 1
        U = set()
        for s in S:
            for u in adj[s]:
                if u not in Np and u not in S:
                    U.add(u)
        m3b = len(S) - len(U) - (d_out[y] + 2 + e)
        frac_U = sum(Fraction(len(in_adj[u] & S), d_in[u]) for u in U)
        m2s = len(S) - frac_U - (d_out[y] + 2 + e)
        mf1 = sum(1 - g[s] for s in S) - (g[y] + 1 + e)
        min_3b = m3b if min_3b is None else min(min_3b, m3b)
        min_thm2_sharp = m2s if min_thm2_sharp is None else min(min_thm2_sharp, m2s)
        min_mfde1 = mf1 if min_mfde1 is None else min(min_mfde1, mf1)
    glob_lhs = sum(m_vals[s] * (1 - g[s]) for s in range(n))
    glob_rhs = n * (2 + e)
    oriented = all(u not in adj[v] for u in range(n) for v in adj[u])
    print(
        f"{name}: n={n}(e={e}), ori={oriented}, D+={max(d_out)}, d+={min(d_out)}, "
        f"D-={max(d_in)}, d-={min(d_in)} | 3B={min_3b}, Thm2S={min_thm2_sharp}, "
        f"MFDE1={min_mfde1} | glob={glob_lhs}/{glob_rhs}"
    )

def build_H(m, k, L):
    sz = m * (k + 1)
    n = L * sz
    adj = [set() for _ in range(n)]
    for i in range(L):
        nxt = (i + 1) % L
        hubs_i = [i * sz + h for h in range(m)]
        hubs_nxt = [nxt * sz + h for h in range(m)]
        for h_idx, h in enumerate(hubs_i):
            leaves = [i * sz + m + h_idx * k + j for j in range(k)]
            for s in leaves:
                adj[h].add(s)
                for h2 in hubs_nxt:
                    adj[s].add(h2)
            for h2 in hubs_nxt:
                adj[h].add(h2)
    return n, adj

def build_H_general_r(m, d, r, L):
    subsets = list(itertools.combinations(range(m), r))
    deg_per_copy = comb(m - 1, r - 1)
    assert d % deg_per_copy == 0
    copies = d // deg_per_copy
    b = len(subsets) * copies
    sz = m + b
    n = L * sz
    adj = [set() for _ in range(n)]
    for i in range(L):
        nxt = (i + 1) % L
        hubs_i = [i * sz + h for h in range(m)]
        hubs_nxt = [nxt * sz + h for h in range(m)]
        for h in hubs_i:
            for h2 in hubs_nxt:
                adj[h].add(h2)
        idx = 0
        for sub in subsets:
            for _ in range(copies):
                s = i * sz + m + idx
                idx += 1
                for h_idx in sub:
                    adj[hubs_i[h_idx]].add(s)
                for h2 in hubs_nxt:
                    adj[s].add(h2)
    return n, adj

if __name__ == "__main__":
    print("=== H(m, k, L) family (W_1 leaves) ===")
    for m, k, L in [
        (3, 5, 4), (4, 4, 4), (3, 4, 5), (4, 3, 5),
        (3, 3, 4), (2, 4, 4), (2, 3, 5), (3, 2, 5),
        (2, 3, 4), (3, 3, 5),
    ]:
        n, adj = build_H(m, k, L)
        check_digraph(n, adj, f"H({m},{k},{L})")

    print("\n=== Pure W_2 family H_2(m, d, r=2, L) ===")
    for m, d, L in [(4, 3, 4), (4, 6, 4), (5, 4, 4), (5, 8, 4), (6, 5, 4), (7, 6, 4), (8, 7, 4), (6, 10, 4)]:
        n, adj = build_H_general_r(m, d, 2, L)
        check_digraph(n, adj, f"H2({m},{d},{L})")
