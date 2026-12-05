import itertools
import random
import time
from fractions import Fraction
from test_frac_sp import all_qks, solve_frac_sp_simplex, make_paley, is_sink_free_source_free

def make_true_c2_to_p7_plus_v():
    # C_2 = {0,1} (0<->1), P_7 = {2..8}, v = 9
    # C_2 -> P_7 (all), P_7 -> v (all), v -> C_2 (all)
    p, padj = make_paley(7)
    n = 10
    adj = [0] * n
    adj[0] = (1 << 1) | sum(1 << i for i in range(2, 9))
    adj[1] = (1 << 0) | sum(1 << i for i in range(2, 9))
    for i in range(7):
        for j in range(7):
            if (padj[i] >> j) & 1:
                adj[2 + i] |= (1 << (2 + j))
        adj[2 + i] |= (1 << 9)
    adj[9] = (1 << 0) | (1 << 1)
    return n, adj

def make_f21():
    # Frobenius group F_21 = Z_7 rtimes Z_3: elements (a, b) in Z_7 x Z_3
    # Multiplication: (a1, b1) * (a2, b2) = ((a1 + 2^{b1} * a2) % 7, (b1 + b2) % 3)
    # Generators: g1 = (1, 0), g2 = (0, 1) -> 2-regular Cayley digraph on 21 vertices!
    # Check K_{2,2}-free and QK size!
    n = 21
    def idx(a, b): return 3 * (a % 7) + (b % 3)
    adj = [0] * n
    pow2 = [1, 2, 4]
    for a in range(7):
        for b in range(3):
            u = idx(a, b)
            # right multiply by (1, 0) and (0, 1)
            v1 = idx(a + pow2[b], b)
            v2 = idx(a, b + 1)
            adj[u] = (1 << v1) | (1 << v2)
    return n, adj

def make_circulant(n, S):
    adj = [0] * n
    for u in range(n):
        m = 0
        for s in S:
            m |= (1 << ((u + s) % n))
        adj[u] = m
    return n, adj

def main():
    t0 = time.time()
    print("=== 1. True C_2 -> P_7 -> v -> C_2 (10v) ===")
    n, adj = make_true_c2_to_p7_plus_v()
    qks = all_qks(n, adj)
    val, mu, err = solve_frac_sp_simplex(n, qks)
    print(f"  n={n}, #QKs={len(qks)}, max_t={val} ({float(val):.6f}), >=1/2? {val >= Fraction(1,2)}, err={err}")

    print("\n=== 2. Frobenius F_21 (21v, 2-regular) — Vertex-Transitive QK check ===")
    n21, adj21 = make_f21()
    # Find a small QK by greedy / backtracking on F_21
    # Orbit of (0,0) under cyclic shift or check directly
    # Let's check independent QKs of F_21 of size <= 7 via DFS with small cutoff
    full21 = (1 << 21) - 1
    n1 = [(1 << v) | adj21[v] for v in range(21)]
    n2 = [0] * 21
    adj_u = [0] * 21
    for v in range(21):
        m = n1[v]
        x = adj21[v]
        while x:
            b = x & -x; u = b.bit_length() - 1
            m |= adj21[u]
            adj_u[v] |= (1 << u); adj_u[u] |= (1 << v)
            x ^= b
        n2[v] = m
    best_qk = None
    def dfs21(idx, qm, banned, cov2, cov1, sz):
        nonlocal best_qk
        if cov2 == full21:
            c1 = cov1.bit_count()
            if best_qk is None or (sz, -c1) < (best_qk[0], -best_qk[1]):
                best_qk = (sz, c1, qm)
            return
        if sz >= 7 or idx == 21:
            return
        # Pick an uncovered vertex u, must pick from N^{<=2,-}[u]
        # Simple: just branch on vertices that cover the first uncovered vertex
        uncov = full21 ^ cov2
        target = (uncov & -uncov).bit_length() - 1
        for v in range(21):
            if not (banned & (1 << v)) and ((n2[v] >> target) & 1):
                dfs21(idx + 1, qm | (1 << v), banned | adj_u[v] | (1 << v),
                      cov2 | n2[v], cov1 | n1[v], sz + 1)
    dfs21(0, 0, 0, 0, 0, 0)
    if best_qk:
        sz, c1, qm = best_qk
        r2 = 21 - c1
        print(f"  F_21: QK size={sz} (<=10), |N^+[Q]|={c1}, |R_2(Q)|={r2}, Pr[N^+]={Fraction(c1,21)}, Pr[R_2]={Fraction(r2,21)}")
        print(f"  G_105 = F_21 + 4 sinks/v: |Q| = {sz} + 4*{r2} = {sz + 4*r2} <= 52? {sz + 4*r2 <= 52}")

    print("\n=== 3. Circulants C_n(S) for n=7..13 ===")
    min_c = (Fraction(1), None)
    fails_c = []
    cnt_c = 0
    for n in [7, 8, 9, 10, 11, 12, 13]:
        # Test all oriented circulants of degree 2, 3, 4 (where s and n-s not both in S)
        half = list(range(1, (n + 1) // 2))
        for deg in range(2, min(5, len(half) + 1)):
            for comb in itertools.combinations(half, deg):
                # Pick orientations for each chord (fix first chord as +comb[0])
                for bits in range(1 << (deg - 1)):
                    S = [comb[0]]
                    for i in range(1, deg):
                        S.append(comb[i] if ((bits >> (i - 1)) & 1) == 0 else n - comb[i])
                    _, adj = make_circulant(n, S)
                    # Since vertex-transitive, Fractional Strong-P holds iff exists QK with |Q|<=n/2 and |N^+[Q]|>=n/2!
                    # Wait: check exact max |N^+[Q]|/n over QKs with |Q|<=n/2 (or LP over all QKs)!
                    qks = all_qks(n, adj)
                    # Vertex-transitive LP reduces to 2D! Maximize sum p_j |N^+[Q_j]| / n s.t. sum p_j |Q_j| <= n/2!
                    # Even simpler: check if ANY single QK has |Q|<=n/2 and |N^+[Q]|>=n/2, else run full LP!
                    best_single = max((cov1.bit_count() for qm, cov1 in qks if 2 * qm.bit_count() <= n), default=0)
                    val = Fraction(best_single, n)
                    if val < Fraction(1, 2):
                        val, _, _ = solve_frac_sp_simplex(n, qks)
                    cnt_c += 1
                    if val < min_c[0]:
                        min_c = (val, (n, S, len(qks)))
                    if val < Fraction(1, 2):
                        fails_c.append((n, S, val))
    print(f"  Tested {cnt_c} oriented circulants (n=7..13). Fails (<1/2): {len(fails_c)}. Min max_t={min_c[0]} on {min_c[1]}")

    print("\n=== 4. Small-alpha Ramsey Orientations: complement of C_13(1,5) (13v, alpha=2, deg=4) ===")
    # Undirected graph: Complement of C_13(1,5,8,12) has edges at distances {2,3,4,6} (and their negatives)
    # Every orientation of it has alpha <= 2!
    rng = random.Random(12345)
    min_r = (Fraction(1), None)
    fails_r = []
    for trial in range(100):
        n = 13
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                d = (v - u) % n
                if d in (1, 5, 8, 12):
                    continue # non-edge
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if not is_sink_free_source_free(n, adj):
            continue
        qks = all_qks(n, adj)
        val, _, _ = solve_frac_sp_simplex(n, qks, exact_verify=False)
        if val < float(min_r[0]) or val < 0.5001:
            val_ex, _, _ = solve_frac_sp_simplex(n, qks, exact_verify=True)
            if val_ex < min_r[0]:
                min_r = (val_ex, (trial, len(qks)))
            if val_ex < Fraction(1, 2):
                fails_r.append((trial, val_ex, adj))
    print(f"  Tested 100 alpha<=2 orientations on n=13. Fails (<1/2): {len(fails_r)}. Min max_t={min_r[0]} on {min_r[1]}")
    print(f"Total elapsed: {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
