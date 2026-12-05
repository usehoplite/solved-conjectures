import random
from fractions import Fraction


def get_S_init_and_U(n, adj, radj, y):
    Ny_closed = {y} | adj[y]
    S = {s for s in range(n) if s not in Ny_closed and radj[s].issubset(Ny_closed)}
    U = set()
    for s in S:
        for u in adj[s]:
            if u not in Ny_closed and u not in S:
                U.add(u)
    return S, U


def test_zstar_cascade(n, adj, radj, v, s1):
    Nv_closed = {v} | adj[v]
    S_v, U_v = get_S_init_and_U(n, adj, radj, v)
    assert s1 in S_v
    S_s1, U_s1 = get_S_init_and_U(n, adj, radj, s1)
    c1 = len(adj[s1] & Nv_closed)

    H = set(range(n)) - Nv_closed
    Q0 = {s1}
    rem = H - ({s1} | (adj[s1] & H))
    Zstar = S_s1 & rem
    assert len(Zstar) >= len(S_s1) - (1 + len(adj[v]) - c1), "Zstar lower bound failed!"
    rem = rem - Zstar

    def reached2(Qset):
        r1 = set(Qset)
        for q in Qset:
            r1 |= adj[q]
        r2 = set(r1)
        for u in r1:
            r2 |= adj[u]
        return r2

    S_rem = set()
    I_bad = set()

    while True:
        sources = [x for x in rem if len(radj[x] & rem) == 0]
        if not sources:
            break
        r2 = reached2(Q0)
        cov_iso = [x for x in sources if x in r2 and len(adj[x] & rem) == 0]
        if cov_iso:
            for x in cov_iso:
                rem.remove(x)
            continue
        noniso = [x for x in sources if len(adj[x] & rem) > 0]
        if noniso:
            x = noniso[0]
            Q0.add(x)
            rem -= ({x} | (adj[x] & rem))
            continue
        x = sources[0]
        rem.remove(x)
        if x in S_v:
            S_rem.add(x)
        else:
            I_bad.add(x)
            assert x in U_s1, f"I_bad vertex {x} NOT in U(s1)!"

    Q_pre = Q0 | S_rem | I_bad
    for u in Q_pre:
        for w in adj[u]:
            assert w not in Q_pre, "Q_pre not independent!"
            assert w not in rem, "arc from Q_pre to rem!"
    for u in rem:
        for w in adj[u]:
            assert w not in Q_pre, "arc from rem to Q_pre!"
    r2_pre = reached2(Q_pre)
    assert (H - rem).issubset(r2_pre), "Q_pre does not 2-reach H\\rem!"

    lhs = 2 * len(Q_pre) + len(rem)
    rhs_exact = len(H) + 1 - (len(adj[s1]) - c1) - len(Zstar) + len(S_rem) + len(I_bad)
    assert lhs <= rhs_exact, f"lhs {lhs} > rhs_exact {rhs_exact}"

    # Case 1 (Q_H cap N^-(v) != empty):
    rhs_case1 = n - len(adj[s1]) - (len(S_s1) - len(U_s1)) + len(S_v) - 1
    # Wait: check exact constant (-1 vs 0)!
    # |H| = n - 1 - d+(v)
    # rhs_exact = (n - 1 - d+(v)) + 1 - d+(s1) + c1 - |Z*| + |S_rem| + |I_bad|
    #           <= n - d+(v) - d+(s1) + c1 - (|S_s1| - 1 - d+(v) + c1) + (|S_v| - 1) + |U_s1|
    #           = n - d+(s1) - (|S_s1| - |U_s1|) + |S_v|
    rhs_case1 = n - len(adj[s1]) - (len(S_s1) - len(U_s1)) + len(S_v)
    assert lhs <= rhs_case1, f"Case 1 failed: {lhs} > {rhs_case1}"

    lhs2 = 2 + 2 * len(Q_pre) - 2 * len(S_rem) + len(rem)
    rhs_case2 = n + 3 - len(adj[s1]) - (len(S_s1) - len(U_s1))
    assert lhs2 <= rhs_case2, f"Case 2 failed: {lhs2} > {rhs_case2}"
    return len(I_bad) > 0, c1 > 0


random.seed(42)
tested = 0
c1_pos = 0
ibad_pos = 0
digons_total = 0
sinks_total = 0
for trial in range(1000):
    n = random.randint(8, 22)
    p = random.uniform(0.1, 0.35)
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    for u in range(n):
        for w in range(n):
            if u != w and random.random() < p:
                adj[u].add(w)
                radj[w].add(u)
    for w in range(n):
        if not radj[w]:
            u = random.choice([x for x in range(n) if x != w])
            adj[u].add(w)
            radj[w].add(u)
    digons = sum(1 for u in range(n) for w in adj[u] if u in adj[w]) // 2
    sinks = sum(1 for u in range(n) if len(adj[u]) == 0)
    for v in range(n):
        S_v, _ = get_S_init_and_U(n, adj, radj, v)
        if S_v:
            s1 = next(iter(S_v))
            has_ibad, has_c1 = test_zstar_cascade(n, adj, radj, v, s1)
            tested += 1
            if has_c1:
                c1_pos += 1
            if has_ibad:
                ibad_pos += 1
            digons_total += digons
            sinks_total += sinks
            break

print(f"SHARPENED THM 1 (c1=0) PASSED {tested} random digraphs! (c1>0: {c1_pos}, I_bad>0: {ibad_pos}, digons: {digons_total}, sinks: {sinks_total})")
