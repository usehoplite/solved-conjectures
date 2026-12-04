def peel(n, adj, radj, S, order_mode="min"):
    S = set(S)
    Nplus_S = set()
    for s in S:
        Nplus_S |= adj[s]
    if not S.isdisjoint(Nplus_S):
        return None
    R = set(range(n)) - S - Nplus_S
    Q0 = set()
    P0 = set()
    while True:
        cands = [u for u in R if len(radj[u] & R) == 0 and len(adj[u] & R) >= 1]
        if not cands:
            break
        if order_mode == "min":
            u = min(cands)
        elif order_mode == "max":
            u = max(cands)
        elif order_mode == "max_out":
            u = max(cands, key=lambda x: (len(adj[x] & R), x))
        elif order_mode == "min_out":
            u = min(cands, key=lambda x: (len(adj[x] & R), x))
        Q0.add(u)
        cov = adj[u] & R
        P0 |= cov
        R -= ({u} | cov)
    S_iso_all = {w for w in R if len(radj[w] & R) == 0}
    R_sf = R - S_iso_all
    I_cov = {w for w in S_iso_all if len(radj[w] & P0) >= 1}
    S_rem = S_iso_all - I_cov
    return Nplus_S, Q0, P0, I_cov, S_rem, S_iso_all, R_sf

def check_graph(name, n, adj, radj):
    e = 1 if n % 2 == 0 else 0
    digons = sum(1 for u in range(n) for v in adj[u] if u in adj[v]) // 2
    sinks = sum(1 for u in range(n) if len(adj[u]) == 0)
    sources = sum(1 for u in range(n) if len(radj[u]) == 0)
    trans_out = sum(1 for u in range(n) for v in adj[u] if len(radj[v]) >= 2 and adj[v].issubset(adj[u] | {u}))
    dplus = max(len(adj[u]) for u in range(n))
    dminus = max(len(radj[u]) for u in range(n))
    min_21 = 10**9
    cd_iso_fails = 0
    cd_rem_fails = 0
    for mode in ["min", "max", "max_out", "min_out"]:
        for v in range(n):
            Nplus_S, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, {v}, mode)
            mg = len(S_rem) - (len(adj[v]) + 2 + (len(P0) - len(Q0)) + len(I_cov) + e)
            if mg < min_21:
                min_21 = mg
            out_iso = set()
            for w in S_iso_all: out_iso |= adj[w]
            out_rem = set()
            for w in S_rem: out_rem |= adj[w]
            if adj[v].issubset(out_iso): cd_iso_fails += 1
            if adj[v].issubset(out_rem): cd_rem_fails += 1
    print(f"{name}: n={n} D+={dplus} D-={dminus} dig={digons} snk={sinks} src={sources} tr={trans_out} | min_21+={min_21} cd_iso_fails={cd_iso_fails} cd_rem_fails={cd_rem_fails}")

# Idea 1: Leaf -> H_{c+1} u {g_{c,j}} (instead of H_c \ {h_{c,j}})
# Wait: then h_{c,j} -> H_{c+1} u L_{c,j}, L_{c,j} -> H_{c+1} u {g_{c,j}}, g_{c,j} -> H_{c+1} u {g_{c-1,j}}
# Wait: if L_{c,j} -> H_{c+1}, then deleting v in L_{0,0} deletes H_1, so L_1 becomes sources, and h_{0,0} is NOT in P0!
# Wait: what about deleting h_{0,0}? N+(h_{0,0}) = H_1 u L_{0,0}. L_1 becomes sources, L_1 -> H_2 u G_1.
# When L_{1,0} is peeled, it covers H_2 AND g_{1,0}. Then H_2 is in P0, so L_2 becomes I_cov!
# To avoid L_2 becoming I_cov, make L_{c,j} -> {g_{c,j}} u (subset of G or H)?
# Wait: if L_{c,j} -> {g_{c,j}} ONLY (d+(l) = 1)!
# CHECK d+(l) = 1:
# h_{c,j} -> H_{c+1} u L_{c,j}
# l_{c,j,t} -> {g_{c,j}}
# g_{c,j} -> H_{c+1} u {g_{c-1,j}}
# Wait: if d+(l) = 1, then at v = l_{0,0,0}, N+(v) = {g_{0,0}}. Deleting {v, g_{0,0}} ONLY deletes g_{0,0}, so S_rem(v) = 0!
# So l MUST point to hubs!
# What if l_{c,j,t} -> H_{c-1} u {g_{c,j}} (point BACKWARD to H_{c-1})?!
# Wait: if k >= 4 and l_{c,j,t} -> H_{c-1} u {g_{c,j}}, then at v = l_{0,0,0}, N+(v) = H_{k-1} u {g_{0,0}}.
# Deleting N+[v] deletes H_{k-1}, so L_{k-1} becomes sources!
# L_{k-1} points to H_{k-2} u G_{k-1}. Since k >= 4, H_{k-2} != H_0!
# So h_{0,0} is NOT in P0! So L_{0,0}\{v} is NOT in I_cov!
# Wait: what about L_{k-2}? Since H_{k-2} is in P0, L_{k-2} enters I_cov — which is huge!
# UNLESS L_{c,j} -> (H_c \ {h_{c,j}}) u {g_{c,j}} AND we have TWO disjoint guard sets or L_{c,j} points to H_c\{h_{c,j}} with NO cascade into h_{c,j}?!
# Wait: HOW can we prevent h_{0,0} from entering P0 when v = l_{0,0,0}?!
# Because l_{0,1,0} -> h_{0,0} ONLY IF h_{0,0} is in N+(l_{0,1,0})!
# What if the arcs from L_{0,j} to H_0 are a DIRECTED CYCLE (or tournament/circulant) instead of complete?!
# E.g. h_{c,j} -> H_{c+1} u L_{c,j}, and l_{c,j,t} -> {h_{c, j+1}, ..., h_{c, j+r}} u {g_{c,j}}!
# Wait: if l_{0,0,0} points to h_{0,1}, ..., h_{0,r}, and l_{0,1,0} points to h_{0,2}, ..., h_{0,r+1}:
# As long as h_{0,0} is NOT in N+(l_{0,1}), ..., N+(l_{0,r}) (i.e. r < m/2, e.g. m=5, r=2: j -> j+1, j+2 mod 5)!
# Then when v = l_{0,0,0}, N+(v) = {h_{0,1}, h_{0,2}, g_{0,0}}.
# L_{0,1} -> {h_{0,2}, h_{0,3}, g_{0,1}} (h_{0,2} already deleted; covers h_{0,3}, g_{0,1}).
# L_{0,2} -> {h_{0,3}, h_{0,4}, g_{0,2}} (covers h_{0,4}, g_{0,2}).
# h_{0,0} IS NEVER COVERED BY P0!!
# Wait: what about L_{0,3} and L_{0,4}? They enter I_cov (since h_{0,3}, h_{0,4} in P0), AND THEIR OUT-NEIGHBORS DO NOT CONTAIN g_{0,0}!!
# OH!! MY!! GOD!! TEST THAT RIGHT NOW!!

def build_g_guard_circ(k, m, r, L):
    # m hubs per block, l_{c,j,t} -> {h_{c, (j+d)%m} : 1<=d<=r} u {g_{c,j}}
    # g_{c,j} -> H_{c+1} u {g_{c-1,j}}
    n = k * m * (L + 2)
    def H(c, j): return (c % k) * m + (j % m)
    def Lv(c, j, t): return k * m + ((c % k) * m + (j % m)) * L + t
    def G(c, j): return k * m * (L + 1) + (c % k) * m + (j % m)
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    def add(u, v):
        assert u != v
        adj[u].add(v); radj[v].add(u)
    for c in range(k):
        for j in range(m):
            for j2 in range(m):
                add(H(c, j), H(c + 1, j2))
            for t in range(L):
                add(H(c, j), Lv(c, j, t))
            for t in range(L):
                for d in range(1, r + 1):
                    add(Lv(c, j, t), H(c, j + d))
                add(Lv(c, j, t), G(c, j))
            for j2 in range(m):
                add(G(c, j), H(c + 1, j2))
            add(G(c, j), G(c - 1, j))
    return n, adj, radj

for (k, m, r, L) in [(3, 5, 2, 7), (3, 5, 2, 10), (3, 7, 3, 7), (3, 7, 3, 10), (3, 7, 3, 12)]:
    n, adj, radj = build_g_guard_circ(k, m, r, L)
    check_graph(f"G_guard_circ({k},{m},{r},{L})", n, adj, radj)
