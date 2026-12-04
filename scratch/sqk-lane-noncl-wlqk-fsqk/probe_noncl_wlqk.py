from fractions import Fraction
import random
from exact_lp import (
    build_t10,
    build_t32,
    closed_out_nbrs,
    is_independent,
    is_qk,
    solve_lp_min_max_game,
    two_step_out_nbrs,
)


def all_qks(n, adj):
    """Enumerate all QKs of small digraph (n <= 14)."""
    qks = []
    full = (1 << n) - 1
    # Recursive IS enumeration with pruning
    def dfs(u, mask, blocked):
        if u == n:
            if two_step_out_nbrs(n, adj, mask) == full:
                qks.append(mask)
            return
        # Option 1: skip u
        dfs(u + 1, mask, blocked)
        # Option 2: include u if not blocked
        if not ((blocked >> u) & 1):
            # Block all out-nbrs and in-nbrs of u
            nb = adj[u]
            for v in range(n):
                if (adj[v] >> u) & 1:
                    nb |= (1 << v)
            dfs(u + 1, mask | (1 << u), blocked | nb | (1 << u))

    dfs(0, 0, 0)
    return qks


def alpha_le_k(n, adj, k):
    """Check if independence number <= k."""
    # Symmetrized adjacency
    sym = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                sym[u] |= (1 << v)
    # Search for independent set of size k+1
    def has_is(start, need, avail):
        if need == 0:
            return True
        if avail.bit_count() < need:
            return False
        m = avail
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if u < start:
                continue
            if has_is(u + 1, need - 1, avail & ~sym[u] & ~(1 << u)):
                return True
        return False

    return not has_is(0, k + 1, (1 << n) - 1)


def solve_bipartisan(n, M):
    """
    Solve skew-symmetric game M (n x n, M[i][j] = -M[j][i]):
    Find p in Delta_n such that for all j, sum_i p_i M[i][j] >= 0.
    Equivalently: max_{p} min_j (p^T M)_j = 0.
    """
    v, _, p = solve_lp_min_max_game(M)
    assert v == 0
    return p


def test_noncl_engines_on_digraph(name, n, adj, qks=None):
    if qks is None:
        qks = all_qks(n, adj)
    assert len(qks) > 0

    # 1. Exact Plain WLQK value and worst-case w*
    A_wlqk = []
    for Q in qks:
        n1 = closed_out_nbrs(n, adj, Q)
        A_wlqk.append([Fraction(1) if ((n1 >> v) & 1) else Fraction(0) for v in range(n)])
    val_wlqk, w_star, mu_star = solve_lp_min_max_game(A_wlqk)

    # 2. Test QK-Bipartisan Game 1:
    #    B_hit(Q1, Q2) = 1[Q2 cap N^+[Q1] != empty] - 1[Q1 cap N^+[Q2] != empty]
    #    Check: for its bipartisan equilibrium mu_hit in Delta(Q(D)),
    #    what is min_{v in V} Pr_{Q ~ mu_hit}[v in N^+[Q]] ?!
    m = len(qks)
    n1s = [closed_out_nbrs(n, adj, Q) for Q in qks]
    B_hit = [[Fraction(0)] * m for _ in range(m)]
    B_sub = [[Fraction(0)] * m for _ in range(m)]
    B_cnt = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            h_ij = 1 if (qks[j] & n1s[i]) else 0
            h_ji = 1 if (qks[i] & n1s[j]) else 0
            B_hit[i][j] = Fraction(h_ij - h_ji)
            B_hit[j][i] = -B_hit[i][j]

            s_ij = 1 if (qks[j] & ~n1s[i]) == 0 else 0
            s_ji = 1 if (qks[i] & ~n1s[j]) == 0 else 0
            B_sub[i][j] = Fraction(s_ij - s_ji)
            B_sub[j][i] = -B_sub[i][j]

            c_ij = (qks[j] & n1s[i]).bit_count()
            c_ji = (qks[i] & n1s[j]).bit_count()
            B_cnt[i][j] = Fraction(c_ij - c_ji)
            B_cnt[j][i] = -B_cnt[i][j]

    def min_cov(mu):
        return min(
            sum(mu[i] for i in range(m) if (n1s[i] >> v) & 1) for v in range(n)
        )

    mu_hit = solve_bipartisan(m, B_hit)
    mu_sub = solve_bipartisan(m, B_sub)
    mu_cnt = solve_bipartisan(m, B_cnt)

    # 3. Vertex Bipartisan Set p* of M_{uv} = 1_{u->v} - 1_{v->u}
    M_v = [[Fraction(0)] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                M_v[u][v] = Fraction(((adj[u] >> v) & 1) - ((adj[v] >> u) & 1))
    p_v = solve_bipartisan(n, M_v)
    supp_pv = [u for u in range(n) if p_v[u] > 0]
    # Check if EVERY u in supp_pv is contained in SOME QK of D!
    all_in_qk = all(any((Q >> u) & 1 for Q in qks) for u in supp_pv)
    # If we restrict to QKs intersecting supp_pv, what is val_WLQK?
    qks_hit_pv = [i for i in range(m) if any((qks[i] >> u) & 1 for u in supp_pv)]
    if qks_hit_pv:
        val_pv_qks, _, _ = solve_lp_min_max_game([A_wlqk[i] for i in qks_hit_pv])
    else:
        val_pv_qks = Fraction(0)

    return {
        "name": name,
        "val_wlqk": val_wlqk,
        "cov_hit": min_cov(mu_hit),
        "cov_sub": min_cov(mu_sub),
        "cov_cnt": min_cov(mu_cnt),
        "all_in_qk": all_in_qk,
        "val_pv_qks": val_pv_qks,
    }


def main():
    random.seed(42)
    # Test on random alpha<=2 digraphs (n=4..8, both oriented and with digons & sources!)
    for alpha_lim in [2, 3]:
        print(f"\n=== Random digraphs with alpha(D) <= {alpha_lim} (incl. digons & sources) ===")
        worst = {k: Fraction(1) for k in ["val_wlqk", "cov_hit", "cov_sub", "cov_cnt", "val_pv_qks"]}
        all_in_qk_fails = 0
        tested = 0
        for trial in range(400):
            n = random.choice([5, 6, 7])
            # Generate dense random digraph so alpha <= alpha_lim
            p_arc = 0.55 if alpha_lim == 2 else 0.35
            adj = [0] * n
            for u in range(n):
                for v in range(n):
                    if u != v and random.random() < p_arc:
                        adj[u] |= (1 << v)
            if not alpha_le_k(n, adj, alpha_lim):
                continue
            tested += 1
            res = test_noncl_engines_on_digraph(f"rand_{trial}", n, adj)
            for k in worst:
                if res[k] < worst[k]:
                    worst[k] = res[k]
            if not res["all_in_qk"]:
                all_in_qk_fails += 1
            if tested >= 60:
                break
        print(f"Tested {tested} digraphs (alpha <= {alpha_lim}):")
        for k, v in worst.items():
            print(f"  min {k:10s} = {v} ({float(v):.6f})")
        print(f"  supp(p_v) not all in QKs: {all_in_qk_fails}/{tested}")


if __name__ == "__main__":
    main()
