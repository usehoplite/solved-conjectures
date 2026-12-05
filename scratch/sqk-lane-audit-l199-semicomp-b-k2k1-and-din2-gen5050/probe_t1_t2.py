from fractions import Fraction
import random
from itertools import combinations

def kings_and_U(n, adj):
    U = []
    K = []
    full = (1 << n) - 1
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            reach |= adj[v]
            m ^= lsb
        uncov = full ^ reach
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def max_indep_size_le_2(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    for a in range(n):
        for b in range(a + 1, n):
            if (undir[a] >> b) & 1:
                continue
            for c in range(b + 1, n):
                if not ((undir[a] >> c) & 1) and not ((undir[b] >> c) & 1):
                    return False
    return True

def all_qks(n, adj):
    full = (1 << n) - 1
    reach2 = []
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r |= adj[v]
            m ^= lsb
        reach2.append(r)
    qks = []
    for u in range(n):
        if reach2[u] == full:
            qks.append((u,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (reach2[u] | reach2[v]) == full:
                qks.append((u, v))
    return qks

def test_D6():
    n = 6
    adj = [0] * n
    edges = [
        (0, 1), (1, 2), (2, 0),
        (5, 0), (5, 1), (5, 2), (5, 3),
        (4, 5),
        (3, 4),
        (0, 3), (1, 3), (2, 3),
    ]
    for u, v in edges:
        adj[u] |= (1 << v)
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if v not in K]
    qks = all_qks(n, adj)
    print("D6 test:")
    print("  source_free:", is_source_free(n, adj), "alpha<=2:", max_indep_size_le_2(n, adj))
    print("  K:", K, "B:", B)
    print("  U:", [(i, [j for j in range(n) if (U[i] >> j) & 1]) for i in range(n)])
    b_semi = all(((adj[u] >> v) & 1) or ((adj[v] >> u) & 1) for u in B for v in B if u != v)
    print("  B semicomplete:", b_semi)
    S = {0, 1, 2}
    vstar = 5
    print("  v* in U(b) for all b in S:", all((U[b] >> vstar) & 1 for b in S))
    print("  All QKs:", qks)
    vstar_avoid_cov_S = []
    for Q in qks:
        if vstar in Q:
            continue
        cov = 0
        for q in Q:
            cov |= (1 << q) | adj[q]
        if all((cov >> b) & 1 for b in S):
            vstar_avoid_cov_S.append(Q)
    print("  v*-avoiding QKs 1-covering S:", vstar_avoid_cov_S)

def test_Witness1_NoQy():
    n = 7
    adj = [0] * n
    edges = [
        (0, 1), (1, 2), (2, 0),
        (3, 0), (3, 1), (3, 2), (3, 6),
        (4, 3), (4, 0), (4, 1), (4, 2),
        (5, 4), (5, 3), (5, 0), (5, 1), (5, 2),
        (6, 5), (0, 5), (1, 5), (2, 5),
    ]
    for u, v in edges:
        adj[u] |= (1 << v)
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if v not in K]
    qks = all_qks(n, adj)
    print("\nWitness1_NoQy reconstruction:")
    print("  source_free:", is_source_free(n, adj), "alpha<=2:", max_indep_size_le_2(n, adj))
    print("  K:", K, "B:", B)
    print("  U:", [(i, [j for j in range(n) if (U[i] >> j) & 1]) for i in range(n)])
    b_semi = all(((adj[u] >> v) & 1) or ((adj[v] >> u) & 1) for u in B for v in B if u != v)
    print("  B semicomplete:", b_semi)
    print("  N^-(v*=6):", [u for u in range(n) if (adj[u] >> 6) & 1])
    print("  QKs containing 3:", [Q for Q in qks if 3 in Q])
    S = {0, 1, 2}
    vstar_avoid_cov_S = [Q for Q in qks if 6 not in Q and all(any(q == b or ((adj[q] >> b) & 1) for q in Q) for b in S)]
    print("  v*-avoiding QKs 1-covering S:", vstar_avoid_cov_S)

test_D6()
test_Witness1_NoQy()
