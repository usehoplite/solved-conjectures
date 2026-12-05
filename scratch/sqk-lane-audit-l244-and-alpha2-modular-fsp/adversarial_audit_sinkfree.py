import random

def verify_qk(Q, n, adj):
    for u in Q:
        if adj[u] & Q:
            return False, f"NOT_INDEP ({u}, {adj[u] & Q})"
    r1 = set(Q)
    for u in Q:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    if len(r2) != n:
        return False, f"NOT_2REACH ({len(r2)}/{n}, missing={set(range(n)) - r2})"
    return True, "OK"

def find_small_qk(Vset, adj, radj):
    verts = list(Vset)
    m = len(verts)
    if m == 0:
        return set()
    idx = {v: i for i, v in enumerate(verts)}
    out_mask = [0] * m
    in_mask = [0] * m
    for i, u in enumerate(verts):
        for w in adj[u]:
            if w in idx:
                j = idx[w]
                out_mask[i] |= (1 << j)
                in_mask[j] |= (1 << i)
    full = (1 << m) - 1
    max_sz = m // 2
    order = sorted(range(m), key=lambda i: -out_mask[i].bit_count())
    def reaches2(qmask):
        r1 = qmask
        x = qmask
        while x:
            b = x & -x
            r1 |= out_mask[b.bit_length() - 1]
            x ^= b
        r2 = r1
        x = r1
        while x:
            b = x & -x
            r2 |= out_mask[b.bit_length() - 1]
            x ^= b
        return r2 == full
    def dfs(pos, qmask, sz, forbidden):
        if reaches2(qmask):
            return qmask
        if sz == max_sz or pos == m:
            return None
        for p in range(pos, m):
            i = order[p]
            if (forbidden >> i) & 1:
                continue
            res = dfs(p + 1, qmask | (1 << i), sz + 1, forbidden | (1 << i) | out_mask[i] | in_mask[i])
            if res is not None:
                return res
        return None
    ans = dfs(0, 0, 0, 0)
    assert ans is not None
    return {verts[i] for i in range(m) if (ans >> i) & 1}

def audit_digraph(n, adj, stats):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    if any(len(radj[u]) == 0 or len(adj[u]) == 0 for u in range(n)):
        return
    stats["graphs"] += 1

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

    SU = [get_SU(v) for v in range(n)]
    for v in range(n):
        Av, Sv, Uv = SU[v]
        d = len(adj[v])
        H2 = set(range(n)) - (Av | Sv | Uv)
        Jk, NJk, Ik, Rk = peel(H2)
        QRk = find_small_qk(Rk, adj, radj)
        Qbase = QRk | Jk | Sv

        # Check Lemma 2
        if Qbase & radj[v]:
            ok, msg = verify_qk(Qbase, n, adj)
            assert ok, f"Qbase fail: {msg}"
            assert 2 * len(Qbase) <= n - 1 - d + len(Sv) - len(Uv) - len(Ik)
            case_v = "A"
            best_v = 2 * len(Qbase)
        else:
            Q1 = Qbase | {v}
            uncov = set(Uv)
            Speel = set()
            for s in Sv:
                if adj[s] & uncov:
                    Speel.add(s)
                    uncov -= adj[s]
            Q2 = QRk | Jk | Speel | {v}
            ok1, msg1 = verify_qk(Q1, n, adj)
            ok2, msg2 = verify_qk(Q2, n, adj)
            assert ok1 and ok2, f"Case B fail: {msg1}, {msg2}"
            assert 2 * len(Q1) + 2 * len(Q2) <= 2 * n + 2 - 2 * d - 2 * len(Ik)
            assert min(2 * len(Q1), 2 * len(Q2)) <= n
            case_v = "B"
            best_v = min(2 * len(Q1), 2 * len(Q2))

        for s1 in Sv:
            As1, Ss1, Us1 = SU[s1]
            if v in Ss1:
                assert case_v == "B", "v in Ss1 yet Case A held!"
                continue
            stats["pairs"] += 1
            Sboth = Sv & Ss1
            Sonly = Sv - {s1} - Sboth
            if len(Sboth) > 0:
                stats["Sboth_pos"] += 1
            Uonly = set()
            for s in Sonly:
                Uonly |= (adj[s] - Av - As1)
            Urem = (Uv - adj[s1]) - Uonly
            if len(Urem) > 0:
                stats["Urem_pos"] += 1
            B2pp = Av | As1 | Sonly | Uonly
            Hpp = set(range(n)) - B2pp
            Jp, NJp, Ip, Rp = peel(Hpp)
            QRp = find_small_qk(Rp, adj, radj)
            Qpp = QRp | Jp | {s1} | Sonly

            c_sv = len(Ss1 & Av)
            u_sv = len(Us1 & Av)
            c_arc = 1 if v in adj[s1] else 0
            if c_arc == 0:
                assert c_sv == 0

            # Check Lemma 3 bound on Ik
            assert len(Ik) >= (len(Ss1) - len(Us1)) - c_sv + u_sv - len(Sboth) + len(Us1 & Uv)
            # Check Lemma 4 bound on Ip
            assert len(Ip) >= (len(Ss1) - len(Us1)) - c_sv + u_sv

            if Qpp & radj[v]:
                ok, msg = verify_qk(Qpp, n, adj)
                assert ok, f"Qpp C1 fail: {msg}"
                best_pp = 2 * len(Qpp)
                assert best_pp <= n - d - 1 + (len(Sv) - len(Uv)) - len(Sboth) + len(Urem) - len(Ip)
                stats["pp_C1"] += 1
            else:
                assert c_arc == 0
                Qpp1 = Qpp | {v}
                ok, msg = verify_qk(Qpp1, n, adj)
                assert ok, f"Qpp C2 fail: {msg}"
                best_pp = 2 * len(Qpp1)
                assert best_pp <= n - d + 1 + (len(Sv) - len(Uv)) - len(Sboth) + len(Urem) - len(Ip)
                stats["pp_C2"] += 1

            # Check combined bound whenever |Sv|-|Uv| <= |Ss1|-|Us1|
            if len(Sv) - len(Uv) <= len(Ss1) - len(Us1):
                stats["min_pairs"] += 1
                assert min(best_v, best_pp) <= n, f"FAILED min(best_v, best_pp) <= n: {best_v}, {best_pp}, n={n}"

stats = {"graphs": 0, "pairs": 0, "Sboth_pos": 0, "Urem_pos": 0, "pp_C1": 0, "pp_C2": 0, "min_pairs": 0}
random.seed(2026)

# 1. Random sparse & dense digraphs (including digons)
for trial in range(1500):
    n = random.randint(4, 15)
    p = random.uniform(0.1, 0.45)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                adj[u].add(v)
    audit_digraph(n, adj, stats)

# 2. Engineered S_both-rich graphs: v -> W (size 2..3), W -> s1 and W -> Sboth (size 3..5), s1 -> W' -> Sboth
for trial in range(500):
    d = random.randint(2, 3)
    sb = random.randint(2, 5)
    so = random.randint(1, 3)
    extra = random.randint(2, 4)
    n = 1 + d + 1 + sb + so + extra
    adj = [set() for _ in range(n)]
    v = 0
    W = list(range(1, 1 + d))
    s1 = 1 + d
    Sboth_nodes = list(range(s1 + 1, s1 + 1 + sb))
    Sonly_nodes = list(range(s1 + 1 + sb, s1 + 1 + sb + so))
    Rest = list(range(s1 + 1 + sb + so, n))
    for w in W:
        adj[v].add(w)
        if random.random() < 0.4:
            adj[w].add(v)
    adj[W[0]].add(s1)
    # s1 -> some of W so Sboth_nodes have in-neighbors in W cap N^+(s1)
    for w in W:
        if random.random() < 0.7:
            adj[s1].add(w)
    if random.random() < 0.3:
        adj[s1].add(v)
    for s in Sboth_nodes:
        w = random.choice(W)
        adj[w].add(s)
        adj[s1].add(w)
        # give s an out-neighbor in Rest or W
        adj[s].add(random.choice(Rest + W))
    for s in Sonly_nodes:
        adj[random.choice(W)].add(s)
        adj[s].add(random.choice(Rest + W))
    # connect Rest to make SF and sink-free
    for r in Rest:
        adj[r].add(random.choice([v] + Rest))
        if r in adj[r]:
            adj[r].remove(r)
        if not adj[r]:
            adj[r].add(v)
    for u in range(n):
        if not adj[u]:
            adj[u].add((u + 1) % n)
    audit_digraph(n, adj, stats)

print("ADVERSARIAL AUDIT PASSED 100%!", stats)
