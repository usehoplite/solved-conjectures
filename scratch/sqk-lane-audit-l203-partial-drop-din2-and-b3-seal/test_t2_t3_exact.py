import itertools
import random
from fractions import Fraction
from probe_din2_structure import is_sc, induced_is_sf, random_din2_sc
from probe_gen_partial_drop import has_gen_partial_drop
from check_k2k1_thm31 import kings, unreached, alpha_le_2, is_sf, all_qks, generate_remaining_k2k1

def all_qks_general(n, adj):
    """Exact enumeration of ALL independent QKs of a general digraph on n vertices."""
    all_v = (1 << n) - 1
    undir = [adj[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                undir[v] |= (1 << u)
    # precompute 2-step reach of each vertex
    reach2 = []
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r |= adj[v]
            m ^= lsb
        reach2.append(r)

    qks = []
    def dfs(v, q_mask, banned, cov2):
        if cov2 == all_v:
            qks.append(q_mask)
        for u in range(v, n):
            if (banned >> u) & 1:
                continue
            dfs(u + 1, q_mask | (1 << u), banned | (1 << u) | undir[u], cov2 | reach2[u])
    dfs(0, 0, 0, 0)
    return qks

def solve_jss_dist_exact(n, adj):
    """Return (t*, dist) where dist is list of (q_mask, Fraction prob) with t* >= 1/2 if feasible."""
    if n == 0:
        return Fraction(1), [(0, Fraction(1))]
    qks = all_qks_general(n, adj)
    m = len(qks)
    cov_masks = []
    for qm in qks:
        cm = qm
        tmp = qm
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            cm |= adj[u]
            tmp ^= lsb
        cov_masks.append(cm)

    nb = list(range(m))  # 0..m-2 are x_1..x_{m-1}; m-1 is t
    B = [m + i for i in range(2 * n + 1)]
    T = []
    rhs = []
    for v in range(n):
        c0 = 1 if (cov_masks[0] >> v) & 1 else 0
        row = [Fraction(c0 - (1 if (cov_masks[j] >> v) & 1 else 0)) for j in range(1, m)] + [Fraction(1)]
        T.append(row)
        rhs.append(Fraction(c0))
    for v in range(n):
        q0 = 1 if (qks[0] >> v) & 1 else 0
        row = [Fraction((1 if (qks[j] >> v) & 1 else 0) - q0) for j in range(1, m)] + [Fraction(1)]
        T.append(row)
        rhs.append(Fraction(1 - q0))
    T.append([Fraction(1)] * (m - 1) + [Fraction(0)])
    rhs.append(Fraction(1))
    c = [Fraction(0)] * (m - 1) + [Fraction(1)]
    obj = Fraction(0)

    num_rows = 2 * n + 1
    num_nb = m
    while True:
        enter = -1
        best_id = 10**9
        for j in range(num_nb):
            if c[j] > 0 and nb[j] < best_id:
                best_id = nb[j]
                enter = j
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(num_rows):
            a = T[i][enter]
            if a > 0:
                ratio = rhs[i] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and B[i] < B[leave]):
                    best_ratio = ratio
                    leave = i
        piv = T[leave][enter]
        inv_piv = Fraction(1) / piv
        rhs[leave] *= inv_piv
        for j in range(num_nb):
            if j != enter:
                T[leave][j] *= inv_piv
        T[leave][enter] = inv_piv
        for i in range(num_rows):
            if i == leave:
                continue
            factor = T[i][enter]
            if factor != 0:
                rhs[i] -= factor * rhs[leave]
                for j in range(num_nb):
                    if j != enter:
                        T[i][j] -= factor * T[leave][j]
                T[i][enter] = -factor * inv_piv
        cf = c[enter]
        if cf != 0:
            obj += cf * rhs[leave]
            for j in range(num_nb):
                if j != enter:
                    c[j] -= cf * T[leave][j]
            c[enter] = -cf * inv_piv
        B[leave], nb[enter] = nb[enter], B[leave]

    # Extract x_0..x_{m-1}
    vals = {B[i]: rhs[i] for i in range(num_rows)}
    dist = []
    x0 = vals.get(m + 2 * n, Fraction(0))
    if x0 > 0:
        dist.append((qks[0], x0))
    for j in range(1, m):
        xj = vals.get(j - 1, Fraction(0))
        if xj > 0:
            dist.append((qks[j], xj))
    return obj, dist

def induced_subdigraph(n, adj, keep_mask):
    verts = [v for v in range(n) if (keep_mask >> v) & 1]
    idx = {v: i for i, v in enumerate(verts)}
    k = len(verts)
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if (adj[u] >> v) & 1:
                sub_adj[i] |= (1 << j)
    return k, sub_adj, verts

def verify_gen_partial_drop_lift(n, adj, m1, m2):
    all_v = (1 << n) - 1
    # Compute D1 = D - N^+[A1] and D2 = D - N^+[A2]
    def nclosed(mask):
        c = mask
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            c |= adj[u]
            tmp ^= lsb
        return c
    keep1 = all_v & ~nclosed(m1)
    keep2 = all_v & ~nclosed(m2)
    k1, sub1, verts1 = induced_subdigraph(n, adj, keep1)
    k2, sub2, verts2 = induced_subdigraph(n, adj, keep2)
    t1, dist1 = solve_jss_dist_exact(k1, sub1)
    t2, dist2 = solve_jss_dist_exact(k2, sub2)
    assert t1 >= Fraction(1, 2) and t2 >= Fraction(1, 2)

    # Lift: 1/2 branch 1 + 1/2 branch 2, with Q' = Q U (A_i \ N^+(Q))
    lifted = {}
    for A_mask, verts, dist in [(m1, verts1, dist1), (m2, verts2, dist2)]:
        for q_sub, prob in dist:
            # map q_sub back to original vertex mask
            q_orig = 0
            nout_q = 0
            tmp = q_sub
            while tmp:
                lsb = tmp & -tmp
                u = verts[lsb.bit_length() - 1]
                q_orig |= (1 << u)
                nout_q |= adj[u]
                tmp ^= lsb
            q_prime = q_orig | (A_mask & ~nout_q)
            lifted[q_prime] = lifted.get(q_prime, Fraction(0)) + prob * Fraction(1, 2)

    # Verify every Q' is a valid independent QK of D, sum probs = 1, Pr[v in Q'] <= 1/2, Pr[v in N^+[Q']] >= 1/2
    assert sum(lifted.values()) == Fraction(1)
    pr_in = [Fraction(0)] * n
    pr_cov = [Fraction(0)] * n
    for qp, prob in lifted.items():
        # Check independence
        cov1 = qp
        cov2 = qp
        tmp = qp
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            assert (adj[u] & qp) == 0, "Not independent!"
            cov1 |= adj[u]
            tmp ^= lsb
        tmp = cov1
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            cov2 |= adj[u]
            tmp ^= lsb
        assert cov2 == all_v, "Not 2-reaching!"
        for v in range(n):
            if (qp >> v) & 1:
                pr_in[v] += prob
            if (cov1 >> v) & 1:
                pr_cov[v] += prob
    assert max(pr_in) <= Fraction(1, 2), f"max pr_in = {max(pr_in)}"
    assert min(pr_cov) >= Fraction(1, 2), f"min pr_cov = {min(pr_cov)}"
    return max(pr_in), min(pr_cov)

def main():
    rng = random.Random(205)
    print("=== Exact Fraction Verification of NEW Generalized Partial-Drop (A1, A2) JSS Lift ===")
    ori_passed = 0
    gen_passed = 0
    for n in [6, 7, 8]:
        # Purely oriented 2-in-regular SC
        cnt = 0
        for _ in range(300):
            if cnt >= 10:
                break
            adj = random_din2_sc(n, rng, oriented=True, two_in_reg=True)
            if adj is None:
                continue
            ok, pair = has_gen_partial_drop(n, adj, max_k=3)
            if ok:
                verify_gen_partial_drop_lift(n, adj, pair[0], pair[1])
                cnt += 1
                ori_passed += 1
        # General Delta^- <= 2 SC
        cnt2 = 0
        for _ in range(200):
            if cnt2 >= 10:
                break
            adj = random_din2_sc(n, rng, oriented=False, two_in_reg=False)
            if adj is None:
                continue
            ok, pair = has_gen_partial_drop(n, adj, max_k=3)
            if ok:
                verify_gen_partial_drop_lift(n, adj, pair[0], pair[1])
                cnt2 += 1
                gen_passed += 1
    print(f"  PASS: {ori_passed} purely oriented 2-in-regular SC + {gen_passed} general Delta^-<=2 SC exact Fraction lifts verified!")

    print("\n=== Checking K2+K1 remaining-subcase micro-cases across 200 instances ===")
    insts = generate_remaining_k2k1(200, seed=42)
    has_micro = 0
    for idx, (n, adj, b0, b1, b2, ks, U01, U02) in enumerate(insts):
        # Check if there is ANY z1 in U01 where exists x in A1 with x non-adj b0 and N_0^+ != empty and N_0^- != empty
        for z1 in U01:
            A1 = [k for k in ks if (adj[k] >> z1) & 1]
            for x in A1:
                if not ((adj[x] >> b0) & 1) and not ((adj[b0] >> x) & 1):
                    # non-neighbors of x in K U {b1, b2}
                    Pprime = [v for v in ks] + [b1, b2]
                    Nnon = [y for y in Pprime if y != x and not ((adj[x] >> y) & 1) and not ((adj[y] >> x) & 1)]
                    N0_plus = [y for y in Nnon if ((adj[b0] >> y) & 1) and not ((adj[y] >> b0) & 1)]
                    N0_minus = [y for y in Nnon if (adj[y] >> b0) & 1]
                    if N0_plus and N0_minus:
                        has_micro += 1
                        break
    print(f"  Instances with x in A1 (x non-adj b0) having BOTH N0+ and N0- non-empty: {has_micro}/200")

if __name__ == "__main__":
    main()
