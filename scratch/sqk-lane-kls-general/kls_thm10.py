#!/usr/bin/env python3
"""
Exact reconstruction and verification of Kostochka-Luo-Shan (2022) Theorem 10
(Theorem 2 in arXiv:2001.04003), plus comparison with naive 2-way Reverse-Lifting.
"""
import random


def is_kernel(adj, Vset, K):
    if not K.issubset(Vset):
        return False
    for u in K:
        for v in adj[u]:
            if v in K:
                return False
    dom = set(K)
    for u in K:
        dom |= (adj[u] & Vset)
    return dom == Vset


def is_qk(adj, n, Q):
    for u in Q:
        for v in adj[u]:
            if v in Q:
                return False
    n1 = set(Q)
    for u in Q:
        n1 |= adj[u]
    n2 = set(n1)
    for u in n1:
        n2 |= adj[u]
    return len(n2) == n


def find_kernel(adj, Vset):
    """Exact backtracking to find a 1-kernel of D[Vset]."""
    Vlist = sorted(Vset)
    m = len(Vlist)
    if m == 0:
        return set()
    idx = {v: i for i, v in enumerate(Vlist)}
    out_m = [0] * m
    in_m = [0] * m
    for i, u in enumerate(Vlist):
        for v in adj[u]:
            if v in idx:
                j = idx[v]
                out_m[i] |= (1 << j)
                in_m[j] |= (1 << i)
    full = (1 << m) - 1

    def bt(rem, cur, dom):
        if dom == full:
            return cur
        if rem == 0:
            return None
        undom = full ^ dom
        best_u = -1
        best_cnt = m + 1
        tmp = undom
        while tmp:
            b = tmp & -tmp
            tmp ^= b
            u = b.bit_length() - 1
            cands = (in_m[u] | (1 << u)) & rem
            cnt = cands.bit_count()
            if cnt == 0:
                return None
            if cnt < best_cnt:
                best_cnt = cnt
                best_u = u
                if cnt == 1:
                    break
        cands = (in_m[best_u] | (1 << best_u)) & rem
        while cands:
            c = cands & -cands
            cands ^= c
            ci = c.bit_length() - 1
            nrem = rem & ~(c | out_m[ci] | in_m[ci])
            ndom = dom | c | out_m[ci]
            res = bt(nrem, cur | c, ndom)
            if res is not None:
                return res
        return None

    res = bt(full, 0, 0)
    assert res is not None, f"No kernel found in {Vlist}"
    return {Vlist[i] for i in range(m) if (res >> i) & 1}


def kls_theorem10_qk(adj, n, V1_init, V2_init):
    r"""
    Exact KLS (2022) Theorem 2 / Theorem 10 construction.
    Input: digraph (adj, n), and a partition V(D) \ N^+[S] = V1_init U V2_init
    with D[V1_init], D[V2_init] kernel-perfect.
    Returns (Q, branch_used, details_dict).
    """
    in_deg = [0] * n
    for u in range(n):
        for v in adj[u]:
            in_deg[v] += 1
    S = {v for v in range(n) if in_deg[v] == 0}
    NS = set()
    for s in S:
        NS |= adj[s]
    NS -= S
    V_D1 = set(range(n)) - S - NS
    assert V1_init | V2_init == V_D1 and not (V1_init & V2_init)

    V1 = set(V1_init)
    V2 = set(V2_init)
    changed = True
    while changed:
        changed = False
        for v in list(V2):
            if not any(v in adj[u] for u in V1):
                V2.remove(v)
                V1.add(v)
                changed = True

    for v in V2:
        assert any(v in adj[u] for u in V1)

    R = find_kernel(adj, V1)
    assert is_kernel(adj, V1, R)

    NR = set()
    for r in R:
        NR |= (adj[r] & V_D1)
    NR -= R

    R0 = set(R)
    for r in list(R):
        cand = R0 - {r}
        Ncand = set()
        for u in cand:
            Ncand |= (adj[u] & V_D1)
        Ncand -= R
        if Ncand == NR:
            R0 = cand
    assert len(R0) <= len(NR), f"|R0|={len(R0)} > |NR|={len(NR)}"

    V_D2 = V_D1 - R0 - NR
    assert V_D2 == (R - R0) | (V2 - NR)

    S2 = {v for v in V_D2 if not any(v in adj[u] for u in V_D2)}
    S2_prime = S2 & (R - R0)
    T2 = (R - R0) - S2_prime

    for t in T2:
        assert any(t in adj[u] for u in (V2 - NR))

    K1 = S | R0 | T2
    assert is_qk(adj, n, K1), "K1 is not a valid QK!"

    V_D2_minus_T2 = V_D2 - T2
    W = find_kernel(adj, V_D2_minus_T2)
    assert is_kernel(adj, V_D2_minus_T2, W)
    NW = set()
    for w in W:
        NW |= adj[w]
    K2 = S | W | (R0 - NW)
    assert is_qk(adj, n, K2), "K2 is not a valid QK!"

    bound = n + len(S) - len(NS)
    if 2 * len(T2) <= len(V_D2):
        assert 2 * len(K1) <= bound
        return K1, "K1", {"S": len(S), "NS": len(NS), "K1": len(K1), "K2": len(K2), "bound": bound}
    else:
        assert 2 * len(K2) <= bound
        return K2, "K2", {"S": len(S), "NS": len(NS), "K1": len(K1), "K2": len(K2), "bound": bound}


def naive_rev_lift(adj, V1, V2):
    K1 = find_kernel(adj, V1)
    n1 = set()
    for u in K1:
        n1 |= adj[u]
    U2 = V2 - n1
    K2 = find_kernel(adj, U2)
    n2 = set()
    for u in K2:
        n2 |= adj[u]
    return K2 | (K1 - n2)


def main():
    random.seed(42)
    sf_ok = 0
    src_ok = 0
    branch_counts = {"K1": 0, "K2": 0}
    naive_both_big = 0
    first_naive_fail = None

    for t in range(1000):
        n = random.randint(6, 14)
        cols = [i % 4 for i in range(n)]
        random.shuffle(cols)
        adj = [set() for _ in range(n)]
        p = random.uniform(0.15, 0.7)
        for i in range(n):
            for j in range(i + 1, n):
                if cols[i] == cols[j]:
                    continue
                if random.random() < p:
                    if random.random() < 0.5:
                        adj[i].add(j)
                    else:
                        adj[j].add(i)
                    if random.random() < 0.2:
                        adj[i].add(j)
                        adj[j].add(i)
        make_sf = (t < 500)
        if make_sf:
            for v in range(n):
                if not any(v in adj[u] for u in range(n)):
                    cands = [u for u in range(n) if cols[u] != cols[v]]
                    adj[random.choice(cands)].add(v)

        in_deg = [0] * n
        for u in range(n):
            for v in adj[u]:
                in_deg[v] += 1
        S = {v for v in range(n) if in_deg[v] == 0}
        NS = set()
        for s in S:
            NS |= adj[s]
        NS -= S
        V_D1 = set(range(n)) - S - NS
        V1 = {v for v in V_D1 if cols[v] in (0, 1)}
        V2 = {v for v in V_D1 if cols[v] in (2, 3)}

        Q, br, info = kls_theorem10_qk(adj, n, V1, V2)
        branch_counts[br] += 1
        if make_sf:
            sf_ok += 1
            Q12 = naive_rev_lift(adj, V1, V2)
            Q21 = naive_rev_lift(adj, V2, V1)
            assert is_qk(adj, n, Q12) and is_qk(adj, n, Q21)
            if len(Q12) > n // 2 and len(Q21) > n // 2:
                naive_both_big += 1
                if first_naive_fail is None:
                    first_naive_fail = (n, cols, [sorted(a) for a in adj], sorted(Q12), sorted(Q21), sorted(Q))
        else:
            src_ok += 1

    print(f"KLS Theorem 10 verified: {sf_ok} source-free + {src_ok} source-bearing = {sf_ok+src_ok}/1000 PASS")
    print(f"Branch counts: {branch_counts}")
    print(f"Naive 2-way Reverse-Lifting BOTH > floor(n/2) on 500 source-free: {naive_both_big}/500")
    if first_naive_fail:
        n, cols, adj, q12, q21, qkls = first_naive_fail
        print(f"First naive 2-way fail at n={n}: |Q12|={len(q12)}, |Q21|={len(q21)}, |Q_KLS|={len(qkls)}")
        print(f"  cols={cols}")
        print(f"  adj={adj}")


if __name__ == "__main__":
    main()
