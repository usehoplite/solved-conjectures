from fractions import Fraction
from probe_known import is_qk_in, mcomp_qks, dpruned_mcomp, is_indep, exact_simplex_min_max, n1, in_mask

# First inspect G_12 (k=4) from test_g3k_family
def build_G3k(k, add_a_tourn=False):
    n = 3 * k
    adj = [0] * n
    def add(u, v): adj[u] |= (1 << v)
    for i in range(k):
        a, x, v = i, k + i, 2 * k + i
        add(x, a)
        add(x, v)
        add(v, k + ((i - 1) % k))
        for j in range(k):
            if j != (i + 1) % k:
                add(a, 2 * k + j)
    if add_a_tourn:
        # Add regular tournament / cycle on {v_i} or {a_i}? Wait: check which QKs appeared first!
        for i in range(k):
            for j in range(i + 1, k):
                if ((j - i) % k) <= k // 2:
                    add(i, j)
                else:
                    add(j, i)
    return n, adj

n, adj = build_G3k(4, False)
dp = dpruned_mcomp(n, adj)
print("G_12 (no extra) D-pruned:", [[i for i in range(n) if (q>>i)&1] for q in dp])

for k in [3, 4, 5]:
    n, adj = build_G3k(k, True)
    # check oriented, SC, sf, sink-free
    for u in range(n):
        assert adj[u] != 0 and in_mask(n, adj, u) != 0
        for v in range(u + 1, n):
            assert not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1))
    full = (1 << n) - 1
    for u in range(n):
        vis = 1 << u
        for _ in range(n): vis = n1(n, adj, vis)
        assert vis == full
    mc = mcomp_qks(n, adj)
    dp = dpruned_mcomp(n, adj)
    q0 = sum(1 << (k + i) for i in range(k))
    assert is_indep(n, adj, q0)
    verts = [k + i for i in range(k)]
    M2 = [[1 if not ((q >> v) & 1) else 0 for v in verts] for q in dp]
    v_comp, wf = exact_simplex_min_max(M2)
    val_f = Fraction(1) - v_comp
    disj = sum(1 for i in range(len(dp)) for j in range(i + 1, len(dp)) if (dp[i] & dp[j]) == 0)
    print(f"G_{n}^+ (k={k}, tourn on A): |M-Comp|={len(mc)}, |D-pruned|={len(dp)}, disj={disj}, exact_FSQK={val_f} (expected {Fraction(k-1, k)})")
