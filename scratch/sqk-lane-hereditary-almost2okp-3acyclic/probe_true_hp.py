from probe_sf import ok_acyclic, two_set_2okp, is_qk, peel_sf

def eval_true_peel_Hplus(n, adj, x, A1, A2):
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
            # If B hits N^-(x), B alone 2-reaches S0!
            cands = [B, B | S0]
            # Case H2: add one v in S_iso(H) & N^-(x) (without S0!)
            for v in (Sh & in_x):
                cands.append(B | {v})
            # add_x and x-swap
            if not (B & in_x):
                cands.append((B - adj[x]) | {x})
            for K in cands:
                if is_qk(n, adj, K):
                    best = min(best, len(K))
    return best, Ih, Sh, S0, Rsh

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

# Build sink-free strictly oriented Almost-2-OKP breaking BOTH peel_Rx AND true peel_H+!
# Note: b -> x (so b in N^+_H(I_H) hits N^-(x), while neither B1^H nor B2^H hits N^-(x)).
# To block x-swap (dropping a in I_H & N^+(x)): add a vertex d with b -> d and d -> c1!
# Wait: if d -> c1, then d is NOT isolated in H\{a,b}, it's in I_H or R_sf(H)!
# Better: add a' -> b' in I_H where x -> a' -> b' -> d, and d -> b (so d IS in S_iso(H) \ S0, not a sink)!
# Even simpler: just add d with b -> d and d -> b? No, digon! For oriented:
# Have TWO active sources in I_H: a1 -> b1, a2 -> b2, with b1 -> d -> b2?
# Wait: when a1->b1 and a2->b2 are peeled, d has only in-neighbor b1 and only out-neighbor b2,
# so d is in S_iso(H) \ S0 (NOT a sink!), and dropping a1 in x-swap leaves d UN-2-REACHED!
# Wait: in x-swap, we only drop a1 if x -> a1. Since x -> a1 and x -> a2, BOTH a1 and a2 are dropped,
# so d (at distance 3 from x via x -> a1 -> b1 -> d) is UN-2-REACHED!
def build_sf_ori_true(k, p):
    # x=0, a1=1, b1=2, a2=3, b2=4, d=5, c1=6, c2=7
    # C3_1: y1=8 -> v1=9 -> w1=10 -> y1=8
    # C3_2: y2=11 -> v2=12 -> w2=13 -> y2=11
    idx = 14
    S0 = list(range(idx, idx + k)); idx += k
    U1 = list(range(idx, idx + p)); idx += p
    U2 = list(range(idx, idx + p)); idx += p
    n = idx
    adj = [set() for _ in range(n)]
    x, a1, b1, a2, b2, d, c1, c2 = 0, 1, 2, 3, 4, 5, 6, 7
    y1, v1, w1 = 8, 9, 10
    y2, v2, w2 = 11, 12, 13
    adj[x].update([a1, a2, y1, y2] + S0)
    adj[a1].add(b1)
    adj[a2].add(b2)
    adj[b1].update([c1, c2, x, d])
    adj[b2].add(c1)
    adj[d].add(b2)
    adj[c1].add(w1)
    adj[c2].add(w2)
    for s in S0:
        adj[s].add(b1)
    adj[y1].add(v1); adj[v1].add(w1); adj[w1].add(y1)
    adj[y2].add(v2); adj[v2].add(w2); adj[w2].add(y2)
    for u in U1:
        adj[y1].add(u)
        adj[u].add(c1)
    for u in U2:
        adj[y2].add(u)
        adj[u].add(c2)
    # Check 2-OKP partition:
    # A1: {a1, a2, d, c1, y1, v2, w2} u U2 (acyclic: v2->w2; rest isolated in A1!)
    # A2: {b1, b2, c2, v1, w1, y2} u S0 u U1 (acyclic: S0->b1->c2, b1,b2, v1->w1!)
    A1 = {a1, a2, d, c1, y1, v2, w2} | set(U2)
    A2 = {b1, b2, c2, v1, w1, y2} | set(S0) | set(U1)
    return n, adj, x, A1, A2

for k, p in [(5, 7), (6, 8), (6, 9), (7, 10)]:
    n, adj, x, A1, A2 = build_sf_ori_true(k, p)
    H = set(range(n)) - {x}
    assert A1 | A2 == H and not (A1 & A2)
    assert ok_acyclic(n, adj, A1) is not None
    assert ok_acyclic(n, adj, A2) is not None
    indeg = [0]*n
    digons = 0
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
            if u in adj[v] and u < v: digons += 1
    assert all(dd > 0 for dd in indeg)
    assert all(len(adj[u]) > 0 for u in range(n))
    assert digons == 0
    rx = eval_peel_Rx(n, adj, x, A1, A2)
    hp, Ih, Sh, S0, Rsh = eval_true_peel_Hplus(n, adj, x, A1, A2)
    print(f"k={k}, p={p}: n={n}, half={n//2}, peel_Rx={rx}, true_peel_H+={hp}, |S0|={len(S0)}, |Siso\\S0|={len(Sh-S0)}, BREAK={min(rx,hp)>n//2}")
