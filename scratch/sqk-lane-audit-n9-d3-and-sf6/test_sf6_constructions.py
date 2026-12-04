def eval_digraph(n, out_adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            assert u != v and u not in out_adj[v], f"Not oriented at {u},{v}"
            in_adj[v].add(u)
    dmax_in = max(len(in_adj[v]) for v in range(n))
    dmin_in = min(len(in_adj[v]) for v in range(n))
    dmin_out = min(len(out_adj[v]) for v in range(n))
    assert dmin_in >= 1 and dmin_out >= 1, "Not source-free/sink-free"

    v0v1_margins = []
    thm21_margins = []
    cdom_fails = []
    v_types = []
    for v in range(n):
        Npv = out_adj[v]
        rem = set(range(n)) - ({v} | Npv)
        Sv = {u for u in rem if in_adj[u].issubset(Npv)}
        # Greedy peeling
        jrem = set(rem)
        Q0, R0 = set(), set()
        while True:
            cand = [u for u in sorted(jrem) if len(in_adj[u] & jrem) == 0 and len(out_adj[u] & jrem) > 0]
            if not cand:
                break
            q = cand[0]
            Q0.add(q)
            delset = ({q} | out_adj[q]) & jrem
            R0 |= delset
            jrem -= delset
        Siso = {u for u in jrem if len(in_adj[u] & jrem) == 0 and u in Sv}
        Icov = {u for u in jrem if len(in_adj[u] & jrem) == 0 and u not in Sv}
        is_v1 = 1 if Q0 else 0
        v_types.append(is_v1)
        e = 1 if n % 2 == 0 else 0
        v0v1_m = len(Sv) - (len(Npv) + 2 + e + is_v1)
        thm21_m = len(Siso) - (len(Npv) + 2 + e + (len(R0) - 2 * len(Q0)) + len(Icov))
        v0v1_margins.append(v0v1_m)
        thm21_margins.append(thm21_m)
        cov = set()
        for s in Siso:
            cov |= out_adj[s]
        if Npv.issubset(cov):
            cdom_fails.append(v)
    return {
        "n": n, "dmax_in": dmax_in,
        "min_v0v1": min(v0v1_margins), "v0v1_def": sum(max(0, -x) for x in v0v1_margins),
        "min_thm21": min(thm21_margins), "thm21_def": sum(max(0, -x) for x in thm21_margins),
        "cdom_fails": len(cdom_fails),
        "v0_cnt": v_types.count(0), "v1_cnt": v_types.count(1),
    }

def build_ck_hub_leaves(k, L, leaf_shifts, hub_shifts=(1, 2)):
    # Hubs: 0..k-1; leaves of hub i: k + i*L + j
    n = k * (1 + L)
    out = [set() for _ in range(n)]
    for i in range(k):
        for sh in hub_shifts:
            out[i].add((i + sh) % k)
        for j in range(L):
            lf = k + i * L + j
            out[i].add(lf)
            shs = leaf_shifts[j]
            if isinstance(shs, int):
                shs = (shs,)
            for s in shs:
                out[lf].add((i + s) % k)
    return n, out

tests = [
    ("C5_prev (sh=2,2,2,2)", build_ck_hub_leaves(5, 4, [2, 2, 2, 2])),
    ("C5_mu1 (sh=3,3,3,3)", build_ck_hub_leaves(5, 4, [3, 3, 3, 3])),
    ("C7_mu1 (sh=3,3,3,3)", build_ck_hub_leaves(7, 4, [3, 3, 3, 3])),
    ("C5_split (sh=1,2,2,2)", build_ck_hub_leaves(5, 4, [1, 2, 2, 2])),
    ("C5_split22 (sh=1,1,2,2)", build_ck_hub_leaves(5, 4, [1, 1, 2, 2])),
    ("C7_distinct (sh=3,4,5,6)", build_ck_hub_leaves(7, 4, [3, 4, 5, 6])),
    ("C9_distinct (sh=3,4,5,6)", build_ck_hub_leaves(9, 4, [3, 4, 5, 6])),
]
for name, (n, out) in tests:
    print(name, eval_digraph(n, out))
