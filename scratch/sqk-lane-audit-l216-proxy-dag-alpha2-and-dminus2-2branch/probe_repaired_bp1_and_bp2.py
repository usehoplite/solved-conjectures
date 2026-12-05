import itertools
import random
from fractions import Fraction

def compute_U(n, adj):
    U = []
    for v in range(n):
        r = (1 << v) | adj[v]
        for w in range(n):
            if (adj[v] >> w) & 1:
                r |= adj[w]
        U.append([u for u in range(n) if not ((r >> u) & 1)])
    return U

def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))

def alpha_le_2(n, adj):
    for a, b, c in itertools.combinations(range(n), 3):
        if not (((adj[a]>>b)&1) or ((adj[b]>>a)&1) or ((adj[a]>>c)&1) or ((adj[c]>>a)&1) or ((adj[b]>>c)&1) or ((adj[c]>>b)&1)):
            return False
    return True

def all_qks(n, adj, U):
    qks = []
    for v in range(n):
        if not U[v]:
            qks.append((v,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if not (set(U[u]) & set(U[v])):
                qks.append((u, v))
    return qks

def phi(adj, Q, p, m):
    cov = 0
    for q in Q:
        cov |= (1 << q) | adj[q]
    p_cov = sum(p[v] for v in range(len(p)) if (cov >> v) & 1)
    m_q = sum(m[v] for v in Q)
    return p_cov - m_q - Fraction(sum(p) - sum(m), 2)

def king_cover_nu(n, adj, X, w):
    tot = sum(w[x] for x in X)
    assert tot > 0
    nu = {}
    for x in X:
        if w[x] == 0:
            continue
        Ix = [y for y in X if y != x and not ((adj[x] >> y) & 1) and not ((adj[y] >> x) & 1)]
        if not Ix:
            Q = (x,)
        else:
            best_y = max(Ix, key=lambda y: sum(w[u] for u in Ix if u == y or ((adj[y] >> u) & 1)))
            Q = tuple(sorted((x, best_y)))
        nu[Q] = nu.get(Q, Fraction(0)) + w[x] / tot
    return nu

def eval_nu(adj, nu, p, m):
    return sum(prob * phi(adj, Q, p, m) for Q, prob in nu.items())

def seal_bp1(n, adj, U, qks, p, m):
    # P cap M = empty, B_P = {b}
    K = [v for v in range(n) if not U[v]]
    B = [v for v in range(n) if U[v]]
    P = [v for v in range(n) if p[v] > 0]
    M = [v for v in range(n) if m[v] > 0]
    B_P = [v for v in P if v in B]
    K_P = [v for v in P if v in K]
    assert len(B_P) == 1
    b = B_P[0]
    qks_set = set(qks)

    # Helper: find QK avoiding a given vertex v
    def qk_avoiding(v):
        for Q in qks:
            if v not in Q:
                return Q
        raise RuntimeError("No QK avoiding v in SF digraph!")

    # 1. If I(b) cap K_P != empty: King-Set 50/50 Cover on X = {b} U K_P
    Ib_KP = [k for k in K_P if not ((adj[b]>>k)&1) and not ((adj[k]>>b)&1)]
    if Ib_KP:
        X = [b] + K_P
        w = {x: p[x] for x in X}
        nu = king_cover_nu(n, adj, X, w)
        assert all(Q in qks_set for Q in nu)
        val = eval_nu(adj, nu, p, m)
        return val >= 0, "Case1_Ib_KP", val

    # Now K_P subset N[b]! Split K_P into K+ = K_P cap N^+(b) and K- = K_P \ K+ subset N^-(b)
    K_plus = [k for k in K_P if (adj[b] >> k) & 1]
    K_minus = [k for k in K_P if k not in K_plus]
    p_b = p[b]
    p_plus = sum(p[k] for k in K_plus)
    p_minus = sum(p[k] for k in K_minus)
    p_KP = p_plus + p_minus

    # 0. Universal quick win: if p_minus >= p_plus and K_P != empty: nu_{K_P} alone!
    if K_P and p_minus >= p_plus:
        nu = king_cover_nu(n, adj, K_P, {k: p[k] for k in K_P})
        val = eval_nu(adj, nu, p, m)
        if val >= 0:
            return True, "Case0_nu_KP_Kminus", val

    # 2. If there exists ANY QK {b, y*} containing b:
    qks_with_b = [Q for Q in qks if b in Q]
    if qks_with_b:
        # Prefer y* not in M if available
        qks_with_b.sort(key=lambda Q: sum(m[v] for v in Q))
        Q_b = qks_with_b[0]
        y_star = [v for v in Q_b if v != b][0]
        if m[y_star] == 0 or p_b <= p_KP:
            # King-Set 50/50 cover on X = {b} U K_P, using Q_b for x=b
            tot = p_b + p_KP
            nu = {Q_b: p_b / tot}
            for k in K_P:
                Ik = [y for y in K_P if y != k and not ((adj[k]>>y)&1) and not ((adj[y]>>k)&1)]
                if not Ik:
                    Qk = (k,)
                else:
                    best_y = max(Ik, key=lambda y: sum(p[u] for u in Ik if u == y or ((adj[y]>>u)&1)))
                    Qk = tuple(sorted((k, best_y)))
                nu[Qk] = nu.get(Qk, Fraction(0)) + p[k] / tot
            val = eval_nu(adj, nu, p, m)
            return val >= 0, "Case2a_QK_b_small_pb", val
        else:
            # p_b > p_KP and y* in M
            if K_minus:
                nu_km = king_cover_nu(n, adj, K_minus, {k: p[k] for k in K_minus})
                nu = {Q_b: Fraction(1, 2)}
                for Q, pr in nu_km.items():
                    nu[Q] = nu.get(Q, Fraction(0)) + pr / 2
                val = eval_nu(adj, nu, p, m)
                return val >= 0, "Case2b_QK_b_Kminus", val
            else:
                Q_av = qk_avoiding(y_star)
                nu = {Q_b: Fraction(1, 2), Q_av: Fraction(1, 2)}
                val = eval_nu(adj, nu, p, m)
                return val >= 0, "Case2c_QK_b_avoid", val

    # 3. Now b is in NO QK of D!
    # Try 1-step proxy z in U(b) cap N^-(b) cap K (king proxy)
    king_proxies = [z for z in U[b] if ((adj[z]>>b)&1) and z in K]
    if king_proxies:
        # Prefer z not in M
        king_proxies.sort(key=lambda z: m[z])
        z = king_proxies[0]
        if m[z] == 0:
            X = [z] + [k for k in K_P if k != z]
            w = {x: p[x] for x in X}
            w[z] = w.get(z, Fraction(0)) + p_b
            nu = king_cover_nu(n, adj, X, w)
            val = eval_nu(adj, nu, p, m)
            return val >= 0, "Case3a_1step_K_noM", val
        else:
            # z in K cap M!
            # Check: Q_z = {z} or {z, y*} where y* in K+ cap I(z)
            Kp_Iz = [k for k in K_plus if not ((adj[z]>>k)&1) and not ((adj[k]>>z)&1)]
            if not Kp_Iz:
                Q_z = (z,)
            else:
                best_y = max(Kp_Iz, key=lambda y: sum(p[u] for u in Kp_Iz if u == y or ((adj[y]>>u)&1)))
                Q_z = tuple(sorted((z, best_y)))
            # Try 1/2 Q_z + 1/2 nu_{K_P} (or nu_{K-} or Q_av)
            cands = []
            if K_P:
                nu_kp = king_cover_nu(n, adj, K_P, {k: p[k] for k in K_P})
                nu1 = {Q_z: Fraction(1, 2)}
                for Q, pr in nu_kp.items(): nu1[Q] = nu1.get(Q, Fraction(0)) + pr / 2
                cands.append(("Case3b_zM_KP", nu1))
            if K_minus:
                nu_km = king_cover_nu(n, adj, K_minus, {k: p[k] for k in K_minus})
                nu2 = {Q_z: Fraction(1, 2)}
                for Q, pr in nu_km.items(): nu2[Q] = nu2.get(Q, Fraction(0)) + pr / 2
                cands.append(("Case3b_zM_Km", nu2))
            Q_av = qk_avoiding(z)
            cands.append(("Case3b_zM_av", {Q_z: Fraction(1, 2), Q_av: Fraction(1, 2)}))
            # Also try modified nu_X' where z is NOT chosen as y(x) for x in K_P!
            if p_b <= p_KP:
                tot = p_b + p_KP
                nu3 = {Q_z: p_b / tot}
                for k in K_P:
                    Ik = [y for y in K_P if y != k and not ((adj[k]>>y)&1) and not ((adj[y]>>k)&1)]
                    Qk = (k,) if not Ik else tuple(sorted((k, max(Ik, key=lambda y: sum(p[u] for u in Ik if u == y or ((adj[y]>>u)&1))))))
                    nu3[Qk] = nu3.get(Qk, Fraction(0)) + p[k] / tot
                cands.append(("Case3b_zM_clamped", nu3))
            for tag, nu in cands:
                val = eval_nu(adj, nu, p, m)
                if val >= 0:
                    return True, tag, val
            return False, "FAIL_Case3b_zM", max(eval_nu(adj, nu, p, m) for _, nu in cands)

    # 4. b is in NO QK of D, AND no 1-step king proxy!
    # Find ANY QK Q_0 of D that 1-covers b (guaranteed by Chvatal-Lovasz on D - N^+[b]!)
    cov_b_qks = [Q for Q in qks if any((adj[q] >> b) & 1 for q in Q)]
    assert cov_b_qks, "Impossible: no QK covers b!"
    # Wait: what if we pick Q_0 in cov_b_qks minimizing m(Q_0) and covering as much of K+ as possible?
    # Even better: check if there is a 1-step proxy z in U(b) cap N^-(b) (now z in B) that belongs to a QK!
    proxy_qks = [Q for Q in qks if any((z in U[b]) and ((adj[z]>>b)&1) for z in Q)]
    best_val = Fraction(-10**9)
    best_tag = "FAIL_Case4"
    for Q_z in (proxy_qks if proxy_qks else cov_b_qks):
        cands = []
        if K_P:
            nu_kp = king_cover_nu(n, adj, K_P, {k: p[k] for k in K_P})
            nu1 = {Q_z: Fraction(1, 2)}
            for Q, pr in nu_kp.items(): nu1[Q] = nu1.get(Q, Fraction(0)) + pr / 2
            cands.append(("Case4_Qz_KP", nu1))
        if K_minus:
            nu_km = king_cover_nu(n, adj, K_minus, {k: p[k] for k in K_minus})
            nu2 = {Q_z: Fraction(1, 2)}
            for Q, pr in nu_km.items(): nu2[Q] = nu2.get(Q, Fraction(0)) + pr / 2
            cands.append(("Case4_Qz_Km", nu2))
        # Also check 1/2 Q_z + 1/2 Q_av (disjoint from Q_z cap M)
        for Q2 in qks:
            if not (set(Q2) & set(Q_z) & set(M)):
                cands.append(("Case4_Qz_Q2", {Q_z: Fraction(1, 2), Q2: Fraction(1, 2)}))
                break
        for tag, nu in cands:
            val = eval_nu(adj, nu, p, m)
            if val >= 0:
                return True, tag, val
            if val > best_val:
                best_val = val
    return False, best_tag, best_val

# Test on 400 adversarial |B_P|=1 instances across |B|=4, 5, 6 (including heavy M on proxies!)
rng = random.Random(20261205)
cases_hist = {}
fails = 0
tested = 0
for target_B in [4, 5, 6]:
    found = 0
    attempts = 0
    while found < 50 and attempts < 50000:
        attempts += 1
        n = target_B + rng.randint(1, 3)
        adj = [0]*n
        cut = rng.randint(1, n - 1)
        for u in range(n):
            for v in range(u + 1, n):
                same = (u < cut and v < cut) or (u >= cut and v >= cut)
                r = rng.random()
                if same:
                    if r < 0.45: adj[u] |= 1<<v
                    elif r < 0.90: adj[v] |= 1<<u
                    else: adj[u] |= 1<<v; adj[v] |= 1<<u
                else:
                    if r < 0.25: adj[u] |= 1<<v
                    elif r < 0.50: adj[v] |= 1<<u
                    elif r < 0.55: adj[u] |= 1<<v; adj[v] |= 1<<u
        if not is_source_free(n, adj) or not alpha_le_2(n, adj): continue
        U = compute_U(n, adj)
        B = [v for v in range(n) if U[v]]
        K = [v for v in range(n) if not U[v]]
        if len(B) != target_B: continue
        found += 1
        qks = all_qks(n, adj, U)
        # Test 3 adversarial weightings per digraph: heavy p(b), balanced, heavy M on proxies
        for mode in range(3):
            b = rng.choice(B)
            p = [Fraction(0)] * n
            m = [Fraction(0)] * n
            p[b] = Fraction(rng.randint(1, 20) if mode != 0 else rng.randint(50, 100))
            # Pick subset of K as K_P (preferring N^+(b) to be adversarial!)
            Kp_cand = [k for k in K if (adj[b]>>k)&1]
            for k in K:
                if rng.random() < (0.8 if k in Kp_cand else 0.3):
                    p[k] = Fraction(rng.randint(1, 20))
            # Put heavy M on vertices not in P (especially proxies of b!)
            for v in range(n):
                if p[v] == 0:
                    if mode == 2 and v in U[b]:
                        m[v] = Fraction(1000)
                    elif rng.random() < 0.4:
                        m[v] = Fraction(rng.randint(1, 500))
            ok, tag, val = seal_bp1(n, adj, U, qks, p, m)
            tested += 1
            cases_hist[tag] = cases_hist.get(tag, 0) + 1
            if not ok:
                fails += 1
                if fails <= 3:
                    print(f"FAIL #{fails}: target_B={target_B}, tag={tag}, val={val}, b={b}, K={K}, U[b]={U[b]}, p={p}, m={m}")

print(f"Tested {tested} adversarial |B_P|=1 instances: {tested - fails}/{tested} PASS, fails={fails}")
print("Breakdown:", cases_hist)
