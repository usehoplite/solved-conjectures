from fractions import Fraction

def make_circulant(n, jumps):
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in jumps:
            adj[i].add((i + j) % n)
    return adj

def make_f21():
    # Frobenius group F_21 = Z_7 x| Z_3: elements (a, b), a in Z_7, b in Z_3
    # multiplication: (a1, b1)*(a2, b2) = (a1 + 2^{b1}*a2 mod 7, (b1+b2) mod 3)
    # generators: x = (1, 0) (order 7) and y = (0, 1) (order 3) -> 2-regular oriented!
    def idx(a, b): return a * 3 + b
    adj = [set() for _ in range(21)]
    for a in range(7):
        for b in range(3):
            u = idx(a, b)
            # right multiply by (1, 0): (a + 2^b, b)
            v1 = idx((a + (1 << b)) % 7, b)
            # right multiply by (0, 1): (a, b + 1)
            v2 = idx(a, (b + 1) % 3)
            adj[u].add(v1)
            adj[u].add(v2)
    return adj

def add_private_sinks(adj0, L):
    m = len(adj0)
    n = m * (1 + L)
    adj = [set(s) for s in adj0] + [set() for _ in range(m * L)]
    for v in range(m):
        for t in range(L):
            z = m + v * L + t
            adj[v].add(z)
    return adj

def greedy_peel(adj, v):
    n = len(adj)
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            in_adj[w].add(u)
    removed = {v} | adj[v]
    rem = set(range(n)) - removed
    Q0 = set()
    R0 = set()
    S_iso = set()
    I_cov = set()
    # track sources at each step
    while True:
        sources = [x for x in sorted(rem) if all(p not in rem for p in in_adj[x])]
        if not sources:
            break
        non_iso = [x for x in sources if any(y in rem for y in adj[x])]
        if non_iso:
            q = non_iso[0]
            Q0.add(q)
            out_q = {y for y in adj[q] if y in rem}
            for y in out_q:
                if y in sources:
                    I_cov.add(y)
            R0 |= out_q
            rem.remove(q)
            rem -= out_q
        else:
            for x in sources:
                S_iso.add(x)
                rem.remove(x)
    # Clean-Dom: N^+(v) <= N^+(S_iso u I_cov)
    out_clean = set()
    for s in S_iso | I_cov:
        out_clean |= adj[s]
    cd_fail = adj[v].issubset(out_clean)
    # Q0-Dom: N^+(v) <= N^+(Q0)
    out_q0 = set()
    for q in Q0:
        out_q0 |= adj[q]
    q0_fail = adj[v].issubset(out_q0)
    # Hit-Cap: N^-(v) cap (Q0 u rem) != empty
    hit_fail = len(in_adj[v] & (Q0 | rem)) == 0
    # Thm 2.1+ margin: |S_iso| - (d^+(v) + 2 + e + |R0| - |Q0|)
    e = 1 if n % 2 == 0 else 0
    margin = len(S_iso) - (len(adj[v]) + 2 + e + len(R0) - len(Q0))
    return margin, cd_fail, q0_fail, hit_fail, len(S_iso), len(Q0), len(R0), len(rem)

def check_digraph(name, adj, m):
    n = len(adj)
    in_deg = [0] * n
    for u in range(n):
        for w in adj[u]:
            in_deg[w] += 1
    D_in = max(in_deg)
    # check oriented
    digons = sum(1 for u in range(n) for w in adj[u] if u in adj[w])
    min_m = 999
    cd_fails = 0
    q0_fails = 0
    hit_fails = 0
    for v in range(m):
        margin, cd, q0, hit, siso, lq, lr, lrem = greedy_peel(adj, v)
        if margin < min_m: min_m = margin
        if cd: cd_fails += 1
        if q0: q0_fails += 1
        if hit: hit_fails += 1
    print(f"{name}: n={n}, |D0|={m}, |Z|={n-m}, Delta^-={D_in}, digons={digons}, min_Thm21+={min_m}, CD_fails={cd_fails}, Q0_fails={q0_fails}, Hit_fails={hit_fails}")

# Test C11(1,3,4) and C11(1,2,4) with L=4
for jumps in [(1, 2, 4), (1, 3, 4), (1, 2, 5)]:
    adj0 = make_circulant(11, jumps)
    adj = add_private_sinks(adj0, 4)
    check_digraph(f"D_sink(C11{jumps}, L=4)", adj, 11)

# Test F_21 with L=4
adj_f21 = make_f21()
check_digraph("D_sink(F_21, L=4)", add_private_sinks(adj_f21, 4), 21)

# Also test C_21(1, 4) or C_21(1, 5) with L=4
for jumps in [(1, 4), (1, 5), (1, 8)]:
    adj0 = make_circulant(21, jumps)
    check_digraph(f"D_sink(C21{jumps}, L=4)", add_private_sinks(adj0, 4), 21)
