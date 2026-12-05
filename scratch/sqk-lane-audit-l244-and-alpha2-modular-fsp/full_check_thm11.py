import random

def test_digraph(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    if any(len(radj[u]) == 0 or len(adj[u]) == 0 for u in range(n)):
        return None

    def get_SU(v):
        Av = {v} | adj[v]
        Sv = {s for s in range(n) if s not in Av and radj[s].issubset(Av)}
        Uv = set()
        for s in Sv:
            Uv |= (adj[s] - Av)
        return Av, Sv, Uv

    def peel(Vset):
        R = set(Vset)
        J, NJ, I = set(), set(), set()
        while True:
            srcs = [u for u in R if not (radj[u] & R)]
            if not srcs:
                break
            non_iso = [u for u in srcs if (adj[u] & R)]
            if non_iso:
                u = non_iso[0]
                J.add(u)
                out = adj[u] & R
                NJ |= out
                R -= ({u} | out)
            else:
                u = srcs[0]
                I.add(u)
                R.remove(u)
        return J, NJ, I, R

    def is_indep(S):
        for u in S:
            if adj[u] & S:
                return False
        return True

    def reaches_in_2(Q, target_set):
        r1 = set(Q)
        for u in Q:
            r1 |= adj[u]
        r2 = set(r1)
        for u in r1:
            r2 |= adj[u]
        return target_set.issubset(r2)

    # Pick v minimizing |Sv| - |Uv|
    SU = [get_SU(v) for v in range(n)]
    vals = [len(SU[v][1]) - len(SU[v][2]) for v in range(n)]
    v = min(range(n), key=lambda x: vals[x])
    Av, Sv, Uv = SU[v]
    d = len(adj[v])

    for s1 in Sv:
        As1, Ss1, Us1 = SU[s1]
        if v in Ss1:
            continue
        Sboth = Sv & Ss1
        Sonly = Sv - {s1} - Sboth
        c_sv = len(Ss1 & Av)
        u_sv = len(Us1 & Av)
        w_out = len(adj[s1] - Av)

        # Check 1: Theorem 1.1-Keep on H2
        H2 = set(range(n)) - (Av | Sv | Uv)
        Jk, NJk, Ik, Rk = peel(H2)
        # Check exact partition size
        assert len(Av) + len(Sv) + len(Uv) + len(Jk) + len(NJk) + len(Ik) + len(Rk) == n
        # Check |Ik| bound
        S1rem = Ss1 - Av - Sboth
        assert S1rem.issubset(H2), f"S1rem not in H2"
        rhs_Ik = (len(Ss1) - len(Us1)) - c_sv + u_sv - len(Sboth) + len(Us1 & Uv) + len(Us1 & Sv)
        if len(Ik) < rhs_Ik:
            return ("FAIL_Ik", len(Ik), rhs_Ik)

        # Check Q_keep upper bound (assuming 2|Q_Rk| <= |Rk|):
        # 2|Q_keep| = 2|Q_Rk| + 2|Jk| + 2|Sv| <= |Rk| + |Jk| + |NJk| + 2|Sv|
        #           = n - (1+d) - |Sv| - |Uv| - |Ik| + 2|Sv|
        #           = n - 1 - d + (|Sv| - |Uv|) - |Ik|
        ub_keep = n - 1 - d + (len(Sv) - len(Uv)) - len(Ik)

        # Check 2: Theorem 1.1++ on Hpp
        Uonly = set()
        for s in Sonly:
            Uonly |= (adj[s] - Av - As1)
        B2pp = Av | As1 | Sonly | Uonly
        Hpp = set(range(n)) - B2pp
        Jp, NJp, Ip, Rp = peel(Hpp)
        assert len(B2pp) == 1 + d + 1 + w_out + len(Sonly) + len(Uonly)
        assert len(B2pp) + len(Jp) + len(NJp) + len(Ip) + len(Rp) == n
        Urem = (Uv - adj[s1]) - Uonly
        assert len(Uv) == w_out + len(Uonly) + len(Urem)
        assert Urem.issubset(Us1 & Uv)
        rhs_Ip = (len(Ss1) - len(Us1)) - c_sv + u_sv
        if len(Ip) < rhs_Ip:
            return ("FAIL_Ip", len(Ip), rhs_Ip)

        # Check Q_pp upper bound:
        # Case 1 (s1 -> v): 2|Q_pp| <= n - d - 1 + (|Sv| - |Uv|) - |Sboth| + |Urem| - |Ip|
        # Case 2 (s1 -/-> v): 2|Q_pp U {v}| <= n - d + 1 + (|Sv| - |Uv|) - |Sboth| + |Urem| - |Ip|
        c_arc = 1 if v in adj[s1] else 0
        if c_arc == 0:
            assert c_sv == 0, "c_sv != 0 when s1 -/-> v!"
        ub_pp = n - d + (1 - 2 * c_arc) + (len(Sv) - len(Uv)) - len(Sboth) + len(Urem) - len(Ip)

        # Check average!
        # Wait: if min(ub_keep, ub_pp) > n, print it!
        if min(ub_keep, ub_pp) > n:
            return ("FAIL_MIN_UB_GT_N", n, d, vals[v], vals[s1], ub_keep, ub_pp, c_arc, c_sv, len(Sboth))

    return "OK"

random.seed(123)
tested = 0
for trial in range(2000):
    n = random.randint(4, 20)
    p = random.uniform(0.1, 0.5)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                adj[u].add(v)
    res = test_digraph(n, adj)
    if res is None:
        continue
    tested += 1
    if res != "OK":
        print("FOUND FAILURE:", res)
        break
else:
    print(f"Tested {tested} sink-free SF digraphs: 0 failures!")
