from probe_sf import ok_acyclic, two_set_2okp, is_qk, peel_sf

def eval_peel_Hpp(n, adj, x, A1, A2):
    """Repaired peel_H++ with x-swap+ (adds back uncovered U_swap in S_iso(H) \\ S_0)."""
    H = set(range(n)) - {x}
    in_x = {u for u in range(n) if x in adj[u]}
    Ih, Sh, Rsh = peel_sf(n, adj, H)
    r1I = Ih | (set().union(*(adj[u] for u in Ih)) & H if Ih else set())
    r2I = r1I | (set().union(*(adj[u] for u in r1I)) & H if r1I else set())
    S0 = Sh - r2I
    best = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsh, a1, a2)
        for Q in (Q1, Q2):
            B = Ih | Q
            cands = [B, B | S0]
            for v in (Sh & in_x):
                cands.append(B | {v})
            # x-swap+: if (B - N^+(x)) misses N^-(x), add x and uncovered U_swap in Sh
            Bswap = B - adj[x]
            if not (Bswap & in_x):
                base = Bswap | {x}
                r1 = base | set().union(*(adj[u] for u in base))
                r2 = r1 | set().union(*(adj[u] for u in r1))
                U_swap = (Sh - r2) - in_x
                cands.append(base | U_swap)
            names = ["B", "B|S0"] + [f"H2({v})" for v in (Sh & in_x)] + (["x-swap+"] if not (Bswap & in_x) else [])
            for nm, K in zip(names, cands):
                if is_qk(n, adj, K) and len(K) < best:
                    best = len(K)
                    best_info = (nm, sorted(K))
    return best, best_info

def eval_peel_Rx(n, adj, x, A1, A2):
    H = set(range(n)) - {x}
    in_x = {u for u in range(n) if x in adj[u]}
    Rx = H - adj[x]
    Ix, Sx, Rsx = peel_sf(n, adj, Rx)
    best = 999
    for a1, a2 in [(A1, A2), (A2, A1)]:
        Q1, Q2 = two_set_2okp(n, adj, Rsx, a1, a2)
        for Q in (Q1, Q2):
            B = Ix | Q
            if not (B & in_x):
                K = B | {x}
            else:
                r1 = B | set().union(*(adj[u] for u in B))
                r2 = r1 | set().union(*(adj[u] for u in r1))
                K = B | (Sx - r2)
            if is_qk(n, adj, K):
                best = min(best, len(K))
    return best

# Strictly oriented, sink-free Almost-2-OKP breaking peel_Rx AND peel_H++ (with x-swap+)!
# To break x-swap+ on BOTH Q1 and Q2:
# In C3_1 (y1 -> v1 -> w1 -> y1), y1 in Q1 & N^+(x) must be the ONLY 2-reacher of w1 (don't put c1->w1;
# instead put c1 -> v1! Wait: if c1 -> v1, then in A1={c1,y1,v2,w2} and A2={v1,w1,y2}, check if w1 shifts!).
# Better: use a 4-cycle y1 -> v1 -> z1 -> w1 -> y1? No, just check c1 -> y1 or c1 -> v1!
# Let's add a vertex t1 with v1 -> t1 -> y1 (so y1 -> v1 -> t1 is distance 2 from y1, distance 3 from x!
# And t1 is ONLY reached by v1, not by c1!).
def build_sf_ori_break_hpp(k, p):
    # x=0, a1=1, b1=2, c1=3, c2=4
    # C3_1 + t1: y1=5 -> v1=6 -> w1=7 -> y1=5, plus v1 -> t1=8 -> y1=5
    # C3_2 + t2: y2=9 -> v2=10 -> w2=11 -> y2=9, plus v2 -> t2=12 -> y2=9
    idx = 13
    S0 = list(range(idx, idx + k)); idx += k
    U1 = list(range(idx, idx + p)); idx += p
    U2 = list(range(idx, idx + p)); idx += p
    n = idx
    adj = [set() for _ in range(n)]
    x, a1, b1, c1, c2 = 0, 1, 2, 3, 4
    y1, v1, w1, t1 = 5, 6, 7, 8
    y2, v2, w2, t2 = 9, 10, 11, 12
    adj[x].update([a1, y1, y2] + S0)
    adj[a1].add(b1)
    adj[b1].update([c1, c2, x])
    adj[c1].add(w1)
    adj[c2].add(w2)
    for s in S0:
        adj[s].add(b1)
    adj[y1].add(v1); adj[v1].update([w1, t1]); adj[w1].add(y1); adj[t1].add(c1)
    adj[y2].add(v2); adj[v2].update([w2, t2]); adj[w2].add(y2); adj[t2].add(c2)
    adj[w2].add(t1); adj[w1].add(t2)
    for u in U1:
        adj[y1].add(u); adj[u].add(c1)
    for u in U2:
        adj[y2].add(u); adj[u].add(c2)
    # A1: {a1, c1, y1, v2, w2, t2} u U2 (acyclic: v2->w2, v2->t2)
    # A2: {b1, c2, v1, w1, t1, y2} u S0 u U1 (acyclic: S0->b1->c2, v1->w1, v1->t1)
    A1 = {a1, c1, y1, v2, w2, t2} | set(U2)
    A2 = {b1, c2, v1, w1, t1, y2} | set(S0) | set(U1)
    return n, adj, x, A1, A2

for k, p in [(4, 6), (5, 7), (5, 8), (6, 9)]:
    n, adj, x, A1, A2 = build_sf_ori_break_hpp(k, p)
    H = set(range(n)) - {x}
    assert A1 | A2 == H and not (A1 & A2)
    assert ok_acyclic(n, adj, A1) is not None
    assert ok_acyclic(n, adj, A2) is not None
    indeg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
    assert all(dd > 0 for dd in indeg)
    assert all(len(adj[u]) > 0 for u in range(n))
    assert all(not (u in adj[v] and v in adj[u]) for u in range(n) for v in range(n))
    rx = eval_peel_Rx(n, adj, x, A1, A2)
    hpp, info = eval_peel_Hpp(n, adj, x, A1, A2)
    print(f"SF_ORI_HPP(k={k},p={p}): n={n}, half={n//2}, peel_Rx={rx}, peel_H++={hpp} ({info[0]}), BREAK={min(rx,hpp)>n//2}")
