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
        u = min(cands) if order_mode == "min" else max(cands)
        Q0.add(u)
        cov = adj[u] & R
        P0 |= cov
        R -= ({u} | cov)
    S_iso_all = {w for w in R if len(radj[w] & R) == 0}
    R_sf = R - S_iso_all
    I_cov = {w for w in S_iso_all if len(radj[w] & P0) >= 1}
    S_rem = S_iso_all - I_cov
    return Nplus_S, Q0, P0, I_cov, S_rem, S_iso_all, R_sf

def eval_multiseed(n, adj, radj, S):
    e = 1 if n % 2 == 0 else 0
    res = peel(n, adj, radj, S)
    if res is None:
        return None
    Nplus_S, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = res
    S_list = sorted(S)
    k = len(S_list)
    Q0_out = set()
    for q in Q0: Q0_out |= adj[q]
    Rsf_out = set()
    for r in R_sf: Rsf_out |= adj[r]
    best = -10**9
    for mask in range(1 << k):
        B = {S_list[i] for i in range(k) if (mask >> i) & 1}
        A_prime = S - B
        if not B.isdisjoint(Q0_out): continue
        NB = set()
        for b in B: NB |= adj[b]
        U = {w for w in S_rem if radj[w].isdisjoint(NB)}
        U_out = set()
        for u in U: U_out |= adj[u]
        if not U_out.isdisjoint(B): continue
        if not A_prime.issubset(Q0_out | Rsf_out | U_out): continue
        mg = (2 * len(U) - len(S_rem)) - (len(Nplus_S) + len(S) - 2 * len(B) + (len(P0) - len(Q0)) + len(I_cov) + 1 + e)
        if mg > best: best = mg
    return best

def build_g_guard_tourn(k, m, L):
    # m odd >= 3: H_c is a regular tournament (j -> j+1, ..., j+(m-1)//2 mod m)
    # h_{c,j} -> H_{c+1} u L_{c,j} u N^+_{T_m}(h_{c,j})
    # l_{c,j,t} -> (H_c \ {h_{c,j}}) u {g_{c,j}}
    # g_{c,j} -> H_{c+1} u {g_{c-1,j}}
    assert m % 2 == 1
    n = k * m * (L + 2)
    def H(c, j): return (c % k) * m + (j % m)
    def Lv(c, j, t): return k * m + ((c % k) * m + (j % m)) * L + t
    def G(c, j): return k * m * (L + 1) + (c % k) * m + (j % m)
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    def add(u, v):
        assert u != v
        adj[u].add(v); radj[v].add(u)
    half = (m - 1) // 2
    for c in range(k):
        for j in range(m):
            for d in range(1, half + 1):
                add(H(c, j), H(c, j + d))
            for j2 in range(m):
                add(H(c, j), H(c + 1, j2))
            for t in range(L):
                add(H(c, j), Lv(c, j, t))
            for t in range(L):
                for j2 in range(m):
                    if j2 != j:
                        add(Lv(c, j, t), H(c, j2))
                add(Lv(c, j, t), G(c, j))
            for j2 in range(m):
                add(G(c, j), H(c + 1, j2))
            add(G(c, j), G(c - 1, j))
    return n, adj, radj, H, Lv, G

for (k, m, L) in [(3, 3, 7), (3, 3, 9), (3, 5, 5), (3, 5, 7)]:
    n, adj, radj, H, Lv, G = build_g_guard_tourn(k, m, L)
    e = 1 if n % 2 == 0 else 0
    dig = sum(1 for u in range(n) for v in adj[u] if u in adj[v]) // 2
    dplus = max(len(adj[u]) for u in range(n))
    min21 = 10**9
    cd_rem = 0; cd_iso = 0
    for v in range(n):
        Nplus_S, Q0, P0, I_cov, S_rem, S_iso_all, R_sf = peel(n, adj, radj, {v})
        mg = len(S_rem) - (len(adj[v]) + 2 + (len(P0) - len(Q0)) + len(I_cov) + e)
        if mg < min21: min21 = mg
        out_rem = set().union(*(adj[w] for w in S_rem)) if S_rem else set()
        out_iso = set().union(*(adj[w] for w in S_iso_all)) if S_iso_all else set()
        if adj[v].issubset(out_rem): cd_rem += 1
        if adj[v].issubset(out_iso): cd_iso += 1
    # Test multi-seed on G_0 (still independent!) and on pairs of leaves from same L_{0,0}
    G0 = {G(0, j) for j in range(m)}
    mg_G0 = eval_multiseed(n, adj, radj, G0)
    # Pair of sibling leaves in L_{0,0}:
    S_2L = {Lv(0, 0, 0), Lv(0, 0, 1)}
    mg_2L = eval_multiseed(n, adj, radj, S_2L)
    # All L leaves in L_{0,0}:
    S_allL = {Lv(0, 0, t) for t in range(L)}
    mg_allL = eval_multiseed(n, adj, radj, S_allL)
    print(f"G_guard_tourn({k},{m},{L}) n={n} D+={dplus} dig={dig}: min21+={min21} cd_rem={cd_rem} cd_iso={cd_iso} | G0:{mg_G0} 2L:{mg_2L} allL:{mg_allL}")
