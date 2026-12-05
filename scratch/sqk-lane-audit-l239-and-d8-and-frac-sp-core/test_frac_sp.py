import random
import time
from fractions import Fraction

def all_qks(n, adj_out):
    """Enumerate all independent quasi-kernels of digraph (n, adj_out as bitmasks)."""
    full = (1 << n) - 1
    n1 = [(1 << v) | adj_out[v] for v in range(n)]
    n2 = [0] * n
    for v in range(n):
        m = n1[v]
        x = adj_out[v]
        while x:
            b = x & -x
            u = b.bit_length() - 1
            m |= adj_out[u]
            x ^= b
        n2[v] = m
    adj_undir = [0] * n
    for u in range(n):
        adj_undir[u] |= adj_out[u]
        x = adj_out[u]
        while x:
            b = x & -x
            v = b.bit_length() - 1
            adj_undir[v] |= (1 << u)
            x ^= b

    qks = []
    suf_n2 = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suf_n2[i] = suf_n2[i + 1] | n2[i]

    def dfs(idx, q_mask, banned, cov2, cov1):
        if idx == n:
            if cov2 == full:
                qks.append((q_mask, cov1))
            return
        if (cov2 | suf_n2[idx]) != full:
            return
        if not (banned & (1 << idx)):
            dfs(idx + 1, q_mask | (1 << idx), banned | adj_undir[idx] | (1 << idx),
                cov2 | n2[idx], cov1 | n1[idx])
        dfs(idx + 1, q_mask, banned, cov2, cov1)

    dfs(0, 0, 0, 0, 0)
    return qks


def solve_frac_sp_simplex(n, qks, exact_verify=True):
    """
    Solve LP:
      maximize t
      subject to:
        sum_j x_j = 1, x_j >= 0
        sum_j |Q_j| x_j <= n/2
        sum_{j : v in N^+[Q_j]} x_j >= t   for all v = 0..n-1
    """
    if not qks:
        return Fraction(0), None, "NO_QKS"

    best_by_cov1 = {}
    for q_mask, cov1 in qks:
        sz = q_mask.bit_count()
        if cov1 not in best_by_cov1 or sz < best_by_cov1[cov1][0]:
            best_by_cov1[cov1] = (sz, q_mask)
    cols = [(sz, q_mask, cov1) for cov1, (sz, q_mask) in best_by_cov1.items()]
    K = len(cols)

    j0 = min(range(K), key=lambda j: cols[j][0])
    if 2 * cols[j0][0] > n:
        return Fraction(0), None, "NO_SMALL_QK"

    m = n + 2
    num_vars = K + 1 + n + 1
    T = [[0.0] * (num_vars + 1) for _ in range(m + 1)]
    for v in range(n):
        bit = 1 << v
        row = T[v]
        for j in range(K):
            if cols[j][2] & bit:
                row[j] = -1.0
        row[K] = 1.0
        row[K + 1 + v] = 1.0
    for j in range(K):
        T[n][j] = float(cols[j][0])
    T[n][K + n + 1] = 1.0
    T[n][num_vars] = n / 2.0
    for j in range(K):
        T[n + 1][j] = 1.0
    T[n + 1][num_vars] = 1.0
    T[m][K] = -1.0

    basis = [K + 1 + v for v in range(n)] + [K + n + 1, -1]

    def pivot(pr, pc):
        piv = T[pr][pc]
        inv = 1.0 / piv
        prow = T[pr]
        for c in range(num_vars + 1):
            prow[c] *= inv
        for r in range(m + 1):
            if r == pr:
                continue
            f = T[r][pc]
            if f != 0.0:
                rrow = T[r]
                for c in range(num_vars + 1):
                    rrow[c] -= f * prow[c]
        basis[pr] = pc

    pivot(n + 1, j0)

    eps = 1e-11
    for _ in range(5000):
        obj = T[m]
        pc = -1
        best_val = -1e-9
        for c in range(num_vars):
            if obj[c] < best_val:
                best_val = obj[c]
                pc = c
        if pc == -1:
            break
        pr = -1
        best_ratio = 1e30
        for r in range(m):
            a = T[r][pc]
            if a > eps:
                ratio = T[r][num_vars] / a
                if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and (pr == -1 or basis[r] < basis[pr])):
                    best_ratio = ratio
                    pr = r
        if pr == -1:
            break
        pivot(pr, pc)

    t_float = T[m][num_vars]
    if not exact_verify:
        return t_float, None, None

    def get_col_frac(var_idx):
        col = [Fraction(0)] * m
        if var_idx < K:
            sz, qm, cov1 = cols[var_idx]
            for v in range(n):
                if cov1 & (1 << v):
                    col[v] = Fraction(-1)
            col[n] = Fraction(sz)
            col[n + 1] = Fraction(1)
        elif var_idx == K:
            for v in range(n):
                col[v] = Fraction(1)
        elif var_idx < K + 1 + n:
            col[var_idx - (K + 1)] = Fraction(1)
        else:
            col[n] = Fraction(1)
        return col

    b_vec = [Fraction(0)] * n + [Fraction(n, 2), Fraction(1)]
    M = [[Fraction(0)] * (m + 1) for _ in range(m)]
    for col_i, var_idx in enumerate(basis):
        cvec = get_col_frac(var_idx)
        for r in range(m):
            M[r][col_i] = cvec[r]
    for r in range(m):
        M[r][m] = b_vec[r]

    for col_i in range(m):
        piv_r = -1
        for r in range(col_i, m):
            if M[r][col_i] != 0:
                piv_r = r
                break
        if piv_r == -1:
            return Fraction(int(round(t_float * 1000000)), 1000000), None, "SINGULAR_BASIS"
        M[col_i], M[piv_r] = M[piv_r], M[col_i]
        pv = M[col_i][col_i]
        for c in range(col_i, m + 1):
            M[col_i][c] /= pv
        for r in range(m):
            if r != col_i and M[r][col_i] != 0:
                f = M[r][col_i]
                for c in range(col_i, m + 1):
                    M[r][c] -= f * M[col_i][c]

    x_B = [M[r][m] for r in range(m)]
    mu = {}
    ok_primal = all(val >= 0 for val in x_B)
    cov_by_qm = {qm: cov1 for sz, qm, cov1 in cols}
    for var_idx, val in zip(basis, x_B):
        if var_idx < K and val > 0:
            mu[cols[var_idx][1]] = val

    if ok_primal:
        assert sum(mu.values()) == 1
        assert sum(qm.bit_count() * p for qm, p in mu.items()) <= Fraction(n, 2)
        min_cov = Fraction(1)
        for v in range(n):
            bit = 1 << v
            cov_p = sum(p for qm, p in mu.items() if cov_by_qm[qm] & bit)
            if cov_p < min_cov:
                min_cov = cov_p
        return min_cov, mu, None
    return Fraction(int(round(t_float * 1000000)), 1000000), None, "PRIMAL_INFEAS_BASIS"


def solve_tournament_kings_lp(n, adj):
    """Fast exact LP for tournaments: QKs are exactly singletons {k} for kings k."""
    full = (1 << n) - 1
    kings = []
    for v in range(n):
        cov = (1 << v) | adj[v]
        x = adj[v]
        while x:
            b = x & -x
            u = b.bit_length() - 1
            cov |= adj[u]
            x ^= b
        if cov == full:
            kings.append((1 << v, (1 << v) | adj[v]))
    return kings


def hill_climb_tournaments(rng, ns=(7, 8, 9, 10, 11, 12, 13), restarts=40, steps=120):
    best_t = 1.0
    best_info = None
    fails = []
    for n in ns:
        for _ in range(restarts):
            adj = [0] * n
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            if not is_sink_free_source_free(n, adj):
                continue
            kings = solve_tournament_kings_lp(n, adj)
            cur_t, _, _ = solve_frac_sp_simplex(n, kings, exact_verify=False)
            for _s in range(steps):
                u = rng.randrange(n)
                v = rng.randrange(n - 1)
                if v >= u:
                    v += 1
                if (adj[u] >> v) & 1:
                    adj[u] ^= (1 << v)
                    adj[v] |= (1 << u)
                    flipped_uv = True
                else:
                    adj[v] ^= (1 << u)
                    adj[u] |= (1 << v)
                    flipped_uv = False
                if not is_sink_free_source_free(n, adj):
                    if flipped_uv:
                        adj[v] ^= (1 << u); adj[u] |= (1 << v)
                    else:
                        adj[u] ^= (1 << v); adj[v] |= (1 << u)
                    continue
                kings2 = solve_tournament_kings_lp(n, adj)
                t2, _, _ = solve_frac_sp_simplex(n, kings2, exact_verify=False)
                if t2 <= cur_t + 1e-9:
                    cur_t = t2
                    kings = kings2
                    if cur_t < best_t - 1e-9:
                        val_ex, mu_ex, err_ex = solve_frac_sp_simplex(n, kings, exact_verify=True)
                        if float(val_ex) < best_t:
                            best_t = float(val_ex)
                            best_info = (n, list(adj), val_ex, len(kings))
                        if val_ex < Fraction(1, 2):
                            fails.append((n, list(adj), val_ex, len(kings)))
                            return best_info, fails
                else:
                    if flipped_uv:
                        adj[v] ^= (1 << u); adj[u] |= (1 << v)
                    else:
                        adj[u] ^= (1 << v); adj[v] |= (1 << u)
    return best_info, fails

def hill_climb_general(rng, ns=(6, 7, 8, 9, 10), restarts=35, steps=60, time_budget=14.0):
    t0 = time.time()
    best_t = 1.0
    best_info = None
    fails = []
    evals = 0
    for n in ns:
        for _ in range(restarts):
            if time.time() - t0 > time_budget:
                return best_info, fails, evals
            p = rng.choice([0.18, 0.25, 0.35, 0.5])
            oriented = rng.random() < 0.7
            adj = [0] * n
            for u in range(n):
                for v in range(n):
                    if u == v: continue
                    if oriented and u > v: continue
                    if rng.random() < p:
                        if oriented and rng.random() < 0.5:
                            adj[v] |= (1 << u)
                        else:
                            adj[u] |= (1 << v)
            for u in range(n):
                if adj[u] == 0:
                    v = rng.choice([x for x in range(n) if x != u])
                    adj[u] |= (1 << v)
            for v in range(n):
                if not any((adj[u] >> v) & 1 for u in range(n)):
                    u = rng.choice([x for x in range(n) if x != v])
                    adj[u] |= (1 << v)
            qks = all_qks(n, adj)
            if not qks or len(qks) > 600:
                continue
            cur_t, _, _ = solve_frac_sp_simplex(n, qks, exact_verify=False)
            evals += 1
            for _s in range(steps):
                if time.time() - t0 > time_budget:
                    return best_info, fails, evals
                u = rng.randrange(n)
                v = rng.randrange(n - 1)
                if v >= u: v += 1
                old_u, old_v = adj[u], adj[v]
                op = rng.randrange(3)
                if op == 0:
                    adj[u] ^= (1 << v)
                elif op == 1:
                    if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                        adj[u] ^= (1 << v); adj[v] ^= (1 << u)
                    else:
                        adj[u] ^= (1 << v)
                else:
                    adj[u] |= (1 << v)
                    adj[v] &= ~(1 << u)
                if not is_sink_free_source_free(n, adj):
                    adj[u], adj[v] = old_u, old_v
                    continue
                qks2 = all_qks(n, adj)
                if not qks2 or len(qks2) > 600:
                    adj[u], adj[v] = old_u, old_v
                    continue
                t2, _, _ = solve_frac_sp_simplex(n, qks2, exact_verify=False)
                evals += 1
                if t2 <= cur_t + 1e-9:
                    cur_t = t2
                    if cur_t < best_t - 1e-9:
                        val_ex, mu_ex, err_ex = solve_frac_sp_simplex(n, qks2, exact_verify=True)
                        if float(val_ex) < best_t:
                            best_t = float(val_ex)
                            best_info = (n, list(adj), val_ex, len(qks2))
                        if val_ex < Fraction(1, 2):
                            fails.append((n, list(adj), val_ex, len(qks2)))
                            return best_info, fails, evals
                else:
                    adj[u], adj[v] = old_u, old_v
    return best_info, fails, evals

def make_paley(p):
    qr = set((x * x) % p for x in range(1, p))
    adj = [0] * p
    for u in range(p):
        for d in qr:
            adj[u] |= (1 << ((u + d) % p))
    return p, adj

def make_c3_blowup():
    n = 9
    adj = [0] * n
    for b in range(3):
        for i in range(3):
            u = 3 * b + i
            adj[u] |= (1 << (3 * b + (i + 1) % 3))
            nb = (b + 1) % 3
            for j in range(3):
                adj[u] |= (1 << (3 * nb + j))
    return n, adj

def make_c2_to_p7_plus_v():
    p, padj = make_paley(7)
    n = 10
    adj = [0] * n
    adj[0] = (1 << 1) | sum(1 << i for i in range(2, 10))
    adj[1] = (1 << 0) | sum(1 << i for i in range(2, 10))
    for i in range(7):
        for j in range(7):
            if (padj[i] >> j) & 1:
                adj[2 + i] |= (1 << (2 + j))
    adj[9] |= (1 << 0) | (1 << 1)
    for i in range(7):
        adj[2 + i] |= (1 << 9)
    return n, adj

def is_sink_free_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        if adj[u] == 0:
            return False
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d > 0 for d in in_deg)

def main():
    t0 = time.time()
    print("=== 1. Canonical Non-Integral-Strong-P Digraphs ===")
    for name, (n, adj) in [
        ("P_7 (Paley 7)", make_paley(7)),
        ("P_11 (Paley 11)", make_paley(11)),
        ("C_3[C_3,C_3,C_3] (9v)", make_c3_blowup()),
        ("C_2 -> (P_7 + v) (10v)", make_c2_to_p7_plus_v()),
    ]:
        qks = all_qks(n, adj)
        val, mu, err = solve_frac_sp_simplex(n, qks)
        print(f"  {name}: n={n}, #QKs={len(qks)}, max_t={val} ({float(val):.4f}), >=1/2? {val >= Fraction(1,2)}, err={err}")

    print("\n=== 2. Adversarial Search over 1,500+ Sink-Free Digraphs (n=4..11) ===")
    rng = random.Random(20261205)
    tested = 0
    min_t = Fraction(1)
    min_witness = None
    fails = []

    # Family A: Random tournaments n=5..11
    for n in [5, 7, 8, 9, 10, 11]:
        cnt = 80 if n <= 9 else 40
        for _ in range(cnt):
            adj = [0] * n
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            if not is_sink_free_source_free(n, adj):
                continue
            qks = all_qks(n, adj)
            val, mu, err = solve_frac_sp_simplex(n, qks, exact_verify=False)
            tested += 1
            if val < float(min_t) or val < 0.5001:
                val_ex, mu_ex, err_ex = solve_frac_sp_simplex(n, qks, exact_verify=True)
                if val_ex < min_t:
                    min_t = val_ex
                    min_witness = (f"Tournament n={n}", n, adj, val_ex, len(qks))
                if val_ex < Fraction(1, 2):
                    fails.append((f"Tournament n={n}", n, adj, val_ex))

    # Family B: Random general sink-free source-free digraphs
    for n in [5, 6, 7, 8, 9, 10, 11]:
        cnt = 160 if n <= 9 else 80
        for _ in range(cnt):
            p = rng.choice([0.15, 0.25, 0.35, 0.5, 0.7])
            oriented = rng.random() < 0.5
            adj = [0] * n
            if oriented:
                for u in range(n):
                    for v in range(u + 1, n):
                        r = rng.random()
                        if r < p / 2:
                            adj[u] |= (1 << v)
                        elif r < p:
                            adj[v] |= (1 << u)
            else:
                for u in range(n):
                    for v in range(n):
                        if u != v and rng.random() < p:
                            adj[u] |= (1 << v)
            for u in range(n):
                if adj[u] == 0:
                    v = rng.choice([x for x in range(n) if x != u])
                    adj[u] |= (1 << v)
            for v in range(n):
                if not any((adj[u] >> v) & 1 for u in range(n)):
                    u = rng.choice([x for x in range(n) if x != v])
                    adj[u] |= (1 << v)
            qks = all_qks(n, adj)
            if len(qks) > 2000:
                continue
            val, mu, err = solve_frac_sp_simplex(n, qks, exact_verify=False)
            tested += 1
            if val < float(min_t) or val < 0.5001:
                val_ex, mu_ex, err_ex = solve_frac_sp_simplex(n, qks, exact_verify=True)
                if val_ex < min_t:
                    min_t = val_ex
                    min_witness = (f"Random({'ori' if oriented else 'gen'}) n={n} p={p}", n, adj, val_ex, len(qks))
                if val_ex < Fraction(1, 2):
                    fails.append((f"Random({'ori' if oriented else 'gen'}) n={n}", n, adj, val_ex))

    # Family C: Biased tournaments
    for _ in range(300):
        n = rng.choice([7, 8, 9, 10, 11])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                prob = 0.8 if (v - u) <= 2 else 0.2
                if rng.random() < prob:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if not is_sink_free_source_free(n, adj):
            continue
        qks = all_qks(n, adj)
        if len(qks) > 2000:
            continue
        val, mu, err = solve_frac_sp_simplex(n, qks, exact_verify=False)
        tested += 1
        if val < float(min_t) or val < 0.5001:
            val_ex, mu_ex, err_ex = solve_frac_sp_simplex(n, qks, exact_verify=True)
            if val_ex < min_t:
                min_t = val_ex
                min_witness = (f"BiasedTour n={n}", n, adj, val_ex, len(qks))
            if val_ex < Fraction(1, 2):
                fails.append((f"BiasedTour n={n}", n, adj, val_ex))

    print(f"  Tested {tested} sink-free source-free digraphs in {time.time()-t0:.2f}s.")
    print(f"  Failures (max_t < 1/2): {len(fails)}")
    if min_witness:
        print(f"  Minimum max_t observed: {min_witness[3]} ({float(min_witness[3]):.6f}) on {min_witness[0]} (#QKs={min_witness[4]})")
    if fails:
        for f in fails[:5]:
            print(f"  COUNTEREXAMPLE: {f[0]}, max_t={f[3]}, adj={f[2]}")

    print("\n=== 3. Adversarial Hill-Climbing on Tournaments (n=7..13) ===")
    t1 = time.time()
    best_info, t_fails = hill_climb_tournaments(rng, ns=(7, 8, 9, 10, 11, 12, 13), restarts=30, steps=150)
    print(f"  Hill-climb finished in {time.time()-t1:.2f}s. Fails (<1/2): {len(t_fails)}")
    if best_info:
        print(f"  Lowest max_t found in tournaments: n={best_info[0]}, #kings={best_info[3]}, max_t={best_info[2]} ({float(best_info[2]):.6f})")
    if t_fails:
        print(f"  TOURNAMENT COUNTEREXAMPLE TO FRACTIONAL STRONG-P: n={t_fails[0][0]}, #kings={t_fails[0][3]}, max_t={t_fails[0][2]}, adj={t_fails[0][1]}")

    print("\n=== 4. Adversarial Hill-Climbing on General Sink-Free Digraphs (n=6..10) ===")
    t2 = time.time()
    g_best, g_fails, g_evals = hill_climb_general(rng, ns=(6, 7, 8, 9, 10), restarts=35, steps=60, time_budget=14.0)
    print(f"  General hill-climb finished in {time.time()-t2:.2f}s (evals={g_evals}). Fails (<1/2): {len(g_fails)}")
    if g_best:
        print(f"  Lowest max_t found in general sink-free: n={g_best[0]}, #QKs={g_best[3]}, max_t={g_best[2]} ({float(g_best[2]):.6f}), adj={g_best[1]}")
    if g_fails:
        print(f"  GENERAL COUNTEREXAMPLE TO FRACTIONAL STRONG-P: n={g_fails[0][0]}, #QKs={g_fails[0][3]}, max_t={g_fails[0][2]}, adj={g_fails[0][1]}")

if __name__ == "__main__":
    main()
