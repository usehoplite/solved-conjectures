import random

def test_graph(n, adj, name, num_orders=12):
    in_adj = [set() for _ in range(n)]
    digons = 0
    trans = 0
    for u in range(n):
        for w in adj[u]:
            in_adj[w].add(u)
            if u in adj[w]: digons += 1
        for w in adj[u]:
            if adj[u] & adj[w]: trans += 1
    digons //= 2
    d_in = [len(in_adj[u]) for u in range(n)]
    d_out = [len(adj[u]) for u in range(n)]
    if min(d_in) == 0 or min(d_out) == 0:
        print(f"{name}: NOT sf")
        return None
    e = 1 if n % 2 == 0 else 0
    min_margin = 10**9
    dom_fails = 0
    worst_v = -1
    for v in range(n):
        rem0 = set(range(n)) - (adj[v] | {v})
        for trial in range(num_orders):
            rem = set(rem0)
            Q0, R0 = set(), set()
            while True:
                non_iso = [x for x in rem if not (in_adj[x] & rem) and (adj[x] & rem)]
                if not non_iso: break
                if trial == 0: q = min(non_iso)
                elif trial == 1: q = max(non_iso)
                else: q = random.choice(non_iso)
                Q0.add(q)
                out_q = adj[q] & rem
                R0 |= out_q
                rem -= ({q} | out_q)
            S_iso = {x for x in rem if not (in_adj[x] & rem)}
            I_cov = {s for s in S_iso if (in_adj[s] & R0)}
            S_un = S_iso - I_cov
            margin = len(S_un) - (len(adj[v]) + 2 + e + (len(R0) - len(Q0)) + len(I_cov))
            if margin < min_margin:
                min_margin = margin
                worst_v = v
            covered = set()
            for s in S_iso:
                covered |= adj[s]
            if adj[v].issubset(covered):
                dom_fails += 1
    # Also check Theorem U+: for every v, Delta(v) = |S_v| - d^+(v) - ... wait:
    # Theorem U+ is |S_v| - d^+(v) >= 2 (actually min_{v} (|S_v| - d^+(v)) >= 2)
    min_uplus = min(len({x for x in range(n) if x not in (adj[v]|{v}) and in_adj[x].issubset(adj[v])}) - len(adj[v]) for v in range(n))
    print(f"{name}: n={n} D+={max(d_out)} D-={max(d_in)} dig={digons} trans={trans} "
          f"min_thm21p={min_margin} (v={worst_v}) dom_fails={dom_fails} min_Sv-d+={min_uplus}")
    return min_margin, dom_fails

# G_guarded(k, m, Lp, Lg):
# Layer c in Z_k:
#   - m hubs H_c = {h(c,j)}
#   - for each hub h(c,j): Lp pure leaves p(c,j,r)
#   - for each hub h(c,j): Lg guard leaves g(c,j,s)
# Wait: instead of Lg = Lp, we only need ONE guard leaf g(c, j) per hub (Lg = 1)!!
# Check: if ALL Lp pure leaves of h(c,j) point to g(c+1, j), AND g(c, j) points to g(c+1, j):
#   Wait: then p(c,j,0) and p(c,j,1) BOTH point to g(c+1, j)!
#   And p(c,j,1) lands in S_iso(p(c,j,0)) (via I_cov when h(c,j) is deleted in R0)!
#   So p(c,j,1) WOULD cover g(c+1, j)!
#   THEREFORE each pure leaf p(c,j,r) needs a DISTINCT guard g(c+1, j, r) (so Lg = Lp), OR
#   we just need 1 guard per r in {0..Lp-1} shared across DIFFERENT hubs? No, cousins p(c,j',r) are also in S_iso!
#   So Lg = 1 per (j, r), i.e., Lg = Lp (or even simpler: a single ring of m*Lp guards per layer,
#   Wait: do guards even need to be leaves of h(c,j)?
#   YES, if g(c,j,r) has h(c,j) -> g(c,j,r), then d^+(h) increases by Lp!
#   Wait: does g(c,j,r) NEED an arc from h(c,j)? NO!!
#   g(c,j,r) ALREADY has in-neighbors p(c-1,j,r) and g(c-1,j,r), so g(c,j,r) is ALREADY source-free WITHOUT h(c,j)->g(c,j,r)!!
#   OH!! MY!! GOD!!
#   IF h(c,j) DOES NOT POINT TO g(c,j,r), THEN d^+(h) DOES NOT EVEN INCREASE!!
#   AND g(c,j,r) -> (H_c \ {h(c,j)}) u {g(c+1, j, r)} (or H_c u {g(c+1, j, r)})!!
#   WAIT A SECOND!! TEST THAT RIGHT NOW!!

for k in [3]:
    for m in [3, 4, 5]:
        for L in [4, 5, 6]:
            # Per layer c: m hubs, m*L pure leaves, m*L guards
            stride = m * (1 + 2 * L)
            n = k * stride
            adj = [set() for _ in range(n)]
            def hub(c, j): return (c % k) * stride + j
            def pleaf(c, j, r): return (c % k) * stride + m + j * L + r
            def guard(c, j, r): return (c % k) * stride + m + m * L + j * L + r
            for c in range(k):
                for j in range(m):
                    h = hub(c, j)
                    for j2 in range(m):
                        adj[h].add(hub(c + 1, j2))
                    for r in range(L):
                        p = pleaf(c, j, r)
                        g = guard(c, j, r)
                        adj[h].add(p)
                        # pure leaf p -> H_c \ {h} u {guard(c+1, j, r)}
                        for j2 in range(m):
                            if j2 != j:
                                adj[p].add(hub(c, j2))
                        adj[p].add(guard(c + 1, j, r))
                        # guard g -> H_c u {guard(c+1, j, r)} (Wait: H_c \ {h} or all H_c? Try H_c!)
                        for j2 in range(m):
                            adj[g].add(hub(c, j2))
                        adj[g].add(guard(c + 1, j, r))
            res = test_graph(n, adj, f"G_guard_allH({k},{m},{L})", num_orders=8)
            if res and res[0] >= 0 and res[1] == 0:
                print("  >>> JACKPOT!! PASSES THM 2.1+ AND CLEAN-DOM EXCLUSION!! <<<")
