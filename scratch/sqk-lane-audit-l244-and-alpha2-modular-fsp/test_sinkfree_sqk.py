import random

def find_small_qk_exact(Vset, adj, radj):
    """Find an independent QK Q of D[Vset] with 2|Q| <= |Vset| (by backtracking / greedy)."""
    verts = list(Vset)
    m = len(verts)
    if m == 0:
        return set()
    # Use simple exact search for small m, or greedy + local for larger
    # Actually for m <= 16, branch-and-bound on independent sets of size <= m//2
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

    # Quick check: singletons or pairs
    def reaches2(qmask):
        r1 = qmask
        x = qmask
        while x:
            b = x & -x
            i = b.bit_length() - 1
            r1 |= out_mask[i]
            x ^= b
        r2 = r1
        x = r1
        while x:
            b = x & -x
            i = b.bit_length() - 1
            r2 |= out_mask[i]
            x ^= b
        return r2 == full

    # Recursive search with size limit max_sz
    # Order vertices by out-degree descending
    order = sorted(range(m), key=lambda i: -out_mask[i].bit_count())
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
    assert ans is not None, f"No small QK found for m={m}!"
    return {verts[i] for i in range(m) if (ans >> i) & 1}

def verify_qk(Q, n, adj):
    for u in Q:
        if adj[u] & Q:
            return False, "NOT_INDEP"
    r1 = set(Q)
    for u in Q:
        r1 |= adj[u]
    r2 = set(r1)
    for u in r1:
        r2 |= adj[u]
    if len(r2) != n:
        return False, f"NOT_2REACH ({len(r2)}/{n})"
    return True, "OK"

def construct_from_proof(n, adj):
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

    SU = [get_SU(v) for v in range(n)]
    vals = [len(SU[v][1]) - len(SU[v][2]) for v in range(n)]
    v = min(range(n), key=lambda x: vals[x])
    Av, Sv, Uv = SU[v]

    # Build Q_keep candidates for v
    H2 = set(range(n)) - (Av | Sv | Uv)
    Jk, NJk, Ik, Rk = peel(H2)
    QRk = find_small_qk_exact(Rk, adj, radj)
    Qbase = QRk | Jk | Sv

    candidates = []
    if Qbase & radj[v]:
        candidates.append(("Q_keep", Qbase))
    else:
        candidates.append(("Q_keep_1", Qbase | {v}))
        # Build S_peel minimally 1-dominating Uv
        uncov = set(Uv)
        Speel = set()
        for s in Sv:
            if adj[s] & uncov:
                Speel.add(s)
                uncov -= adj[s]
        candidates.append(("Q_keep_2", QRk | Jk | Speel | {v}))

    # If any candidate already has 2|Q| <= n, verify and return!
    for name, Q in candidates:
        ok, msg = verify_qk(Q, n, adj)
        assert ok, f"{name} invalid: {msg}"
        if 2 * len(Q) <= n:
            return True, name

    # Otherwise, we MUST have Sv != empty (by Thm 3.B!)
    assert len(Sv) > 0, "Sv empty yet Q_keep > n/2!"
    s1 = next(iter(Sv))
    As1, Ss1, Us1 = SU[s1]
    assert v not in Ss1, "v in Ss1 yet Q_keep had arc to v!"

    Sboth = Sv & Ss1
    Sonly = Sv - {s1} - Sboth
    Uonly = set()
    for s in Sonly:
        Uonly |= (adj[s] - Av - As1)
    B2pp = Av | As1 | Sonly | Uonly
    Hpp = set(range(n)) - B2pp
    Jp, NJp, Ip, Rp = peel(Hpp)
    QRp = find_small_qk_exact(Rp, adj, radj)
    Qpp = QRp | Jp | {s1} | Sonly
    if Qpp & radj[v]:
        cand = ("Q_pp_C1", Qpp)
    else:
        cand = ("Q_pp_C2", Qpp | {v})
    ok, msg = verify_qk(cand[1], n, adj)
    assert ok, f"{cand[0]} invalid: {msg}"
    if 2 * len(cand[1]) <= n:
        return True, cand[0]
    return False, (n, len(Qbase), len(cand[1]))

random.seed(777)
counts = {}
tested = 0
for trial in range(2000):
    n = random.randint(4, 14)
    p = random.uniform(0.12, 0.5)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                adj[u].add(v)
    res = construct_from_proof(n, adj)
    if res is None:
        continue
    tested += 1
    ok, info = res
    assert ok, f"COUNTEREXAMPLE TO PROOF: {info}"
    counts[info] = counts.get(info, 0) + 1
print(f"Tested {tested} sink-free SF digraphs, 0 failures! Winning QKs: {counts}")
