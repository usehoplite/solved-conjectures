from fractions import Fraction
import random

def build_g_guard_cycle(k, m, L):
    # Vertices:
    # H_{c,j}: c*m + j (0 .. k*m - 1)
    # L_{c,j,t}: k*m + (c*m + j)*L + t
    # G_{c,j}: k*m*(L+1) + c*m + j
    n = k * m * (L + 2)
    def H(c, j): return (c % k) * m + j
    def Lv(c, j, t): return k * m + ((c % k) * m + j) * L + t
    def G(c, j): return k * m * (L + 1) + (c % k) * m + j

    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    def add(u, v):
        assert u != v
        adj[u].add(v)
        radj[v].add(u)

    for c in range(k):
        for j in range(m):
            # h_{c,j} -> H_{c+1} u L_{c,j}
            for j2 in range(m):
                add(H(c, j), H(c + 1, j2))
            for t in range(L):
                add(H(c, j), Lv(c, j, t))
            # L_{c,j} -> (H_c \ {h_{c,j}}) u {g_{c,j}}
            for t in range(L):
                for j2 in range(m):
                    if j2 != j:
                        add(Lv(c, j, t), H(c, j2))
                add(Lv(c, j, t), G(c, j))
            # g_{c,j} -> H_{c+1} u {g_{c-1,j}}
            for j2 in range(m):
                add(G(c, j), H(c + 1, j2))
            add(G(c, j), G(c - 1, j))

    return n, adj, radj, H, Lv, G

def check_basic(n, adj, radj):
    digons = sum(1 for u in range(n) for v in adj[u] if u in adj[v]) // 2
    sinks = sum(1 for u in range(n) if len(adj[u]) == 0)
    sources = sum(1 for u in range(n) if len(radj[u]) == 0)
    trans_out = 0
    for u in range(n):
        nu_closed = adj[u] | {u}
        for v in adj[u]:
            if len(radj[v]) >= 2 and adj[v].issubset(nu_closed):
                trans_out += 1
    dplus = max(len(adj[u]) for u in range(n))
    dminus = max(len(radj[u]) for u in range(n))
    return digons, sinks, sources, trans_out, dplus, dminus

def peel(n, adj, radj, S, order_mode="min", rng=None):
    S = set(S)
    Nplus_S = set()
    for s in S:
        Nplus_S |= adj[s]
    assert S.isdisjoint(Nplus_S), "S not independent"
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
        elif order_mode == "rand":
            u = rng.choice(cands)
        Q0.add(u)
        cov = adj[u] & R
        P0 |= cov
        R -= ({u} | cov)
    S_iso_all = {w for w in R if len(radj[w] & R) == 0}
    for w in S_iso_all:
        assert len(adj[w] & R) == 0
    R_sf = R - S_iso_all
    for x in R_sf:
        assert len(radj[x] & R_sf) >= 1
    I_cov = {w for w in S_iso_all if len(radj[w] & P0) >= 1}
    S_rem = S_iso_all - I_cov
    return Nplus_S, Q0, P0, I_cov, S_rem, R_sf

def eval_single_seed(n, adj, radj, v, order_mode="min", rng=None):
    e = 1 if n % 2 == 0 else 0
    Nplus_S, Q0, P0, I_cov, S_rem, R_sf = peel(n, adj, radj, {v}, order_mode, rng)
    # Thm 2.1+ margin: |S_rem| - (d+(v) + 2 + (|P0|-|Q0|) + |I_cov| + e)
    margin = len(S_rem) - (len(adj[v]) + 2 + (len(P0) - len(Q0)) + len(I_cov) + e)
    # Clean-Dom: S_clean = {s in S_iso_all : N+(s) cap Q0 = empty} (note S_iso_all -> Q0 is ALWAYS empty!)
    # Wait: S_clean = S_rem or S_iso_all? Let's check BOTH!
    out_Srem = set()
    for w in S_rem:
        out_Srem |= adj[w]
    out_Siso = set()
    for w in (S_rem | I_cov):
        out_Siso |= adj[w]
    cd_rem_fail = adj[v].issubset(out_Srem)
    cd_iso_fail = adj[v].issubset(out_Siso)
    return margin, cd_rem_fail, cd_iso_fail, len(Q0), len(P0), len(I_cov), len(S_rem), len(R_sf)

def eval_multiseed_exact(n, adj, radj, S, order_mode="min"):
    e = 1 if n % 2 == 0 else 0
    S = set(S)
    Nplus_S, Q0, P0, I_cov, S_rem, R_sf = peel(n, adj, radj, S, order_mode)
    # Check all subsets B <= S \ N+(Q0) that are valid terminal sets (no U(B)->B arcs, and S\B <= N+(Q0 u R_sf u U(B)))
    S_list = sorted(S)
    k = len(S_list)
    Q0_out = set()
    for q in Q0: Q0_out |= adj[q]
    Rsf_out = set()
    for r in R_sf: Rsf_out |= adj[r]
    best_margin = -10**9
    best_margin_relaxed = -10**9 # without C1/C2 (just all B <= S, or all non-empty A'=S\B)
    for mask in range(1 << k):
        B = {S_list[i] for i in range(k) if (mask >> i) & 1}
        A_prime = S - B
        NB = set()
        for b in B: NB |= adj[b]
        U = {w for w in S_rem if radj[w].isdisjoint(NB)}
        margin = (2 * len(U) - len(S_rem)) - (len(Nplus_S) + len(S) - 2 * len(B) + (len(P0) - len(Q0)) + len(I_cov) + 1 + e)
        if len(A_prime) >= 1:
            if margin > best_margin_relaxed:
                best_margin_relaxed = margin
        # Check exact realizability conditions C1, C2:
        if not B.isdisjoint(Q0_out):
            continue
        U_out = set()
        for u in U: U_out |= adj[u]
        if not U_out.isdisjoint(B):
            continue
        if not A_prime.issubset(Q0_out | Rsf_out | U_out):
            continue
        if margin > best_margin:
            best_margin = margin
    return best_margin, best_margin_relaxed, len(Nplus_S), len(Q0), len(P0), len(I_cov), len(S_rem), len(R_sf)

for (k, m, L) in [(3, 3, 7), (3, 4, 5)]:
    n, adj, radj, H, Lv, G = build_g_guard_cycle(k, m, L)
    print(f"=== G_guard_cycle({k},{m},{L}) n={n} ===")
    print("basic (digons, sinks, sources, trans_out, D+, D-):", check_basic(n, adj, radj))
    for mode in ["min", "max", "max_out", "min_out"]:
        margins = {}
        cd_rem = 0
        cd_iso = 0
        for v in range(n):
            mg, cr, ci, q0, p0, ic, sr, rsf = eval_single_seed(n, adj, radj, v, mode)
            vtype = "H" if v < k*m else ("L" if v < k*m*(L+1) else "G")
            margins.setdefault(vtype, set()).add((mg, q0, p0, ic, sr))
            cd_rem += int(cr)
            cd_iso += int(ci)
        print(f"  mode={mode}: cd_rem={cd_rem}, cd_iso={cd_iso}, types={margins}")
    H0 = {H(0, j) for j in range(m)}
    print("  m-Seed on H0:", eval_multiseed_exact(n, adj, radj, H0))
