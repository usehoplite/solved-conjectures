from fractions import Fraction
from probe_known import is_qk_in, mcomp_qks, dpruned_mcomp, is_indep, exact_simplex_min_max, n1, in_mask

# Test: in G9_FSQK_CE, X={3,4,5}, A={0,1,2}, V={6,7,8}.
# What if we take k >= 3 and vary the arcs between A and V, and X and A?
# Remember in G9: x_i -> a_i, x_i -> v_i; v_i -> x_{i-1}; a_i -> v_i, v_{i-1}.
# Why did k=4 have [0,1,6,7] = {a_0, a_1, x_2, x_3}? Because a_0 -> v_2 -> x_1 (in M(x_3))!
# Fix: make a_i ONLY point to v_i and v_{i-1} (NOT all v_j except v_{i+1})? Let's test!
def build_G3k_sparse(k, mode):
    n = 3 * k
    adj = [0] * n
    def add(u, v): adj[u] |= (1 << v)
    for i in range(k):
        a, x, v = i, k + i, 2 * k + i
        add(x, a)
        add(x, v)
        add(v, k + ((i - 1) % k))
        if mode == 0:
            # a_i -> v_i, v_{i-1}
            add(a, 2 * k + i)
            add(a, 2 * k + ((i - 1) % k))
        elif mode == 1:
            # a_i -> v_i, v_{i-1}, AND x_i -> a_j for all j != i (no, then a_i can't be with x_j!)
            # Wait: what if a_i -> v_i, v_{i-1}, AND v_i -> v_{i-1}?
            add(a, 2 * k + i)
            add(a, 2 * k + ((i - 1) % k))
            add(v, 2 * k + ((i - 1) % k))
        elif mode == 2:
            # What if X -> A is COMPLETE (x_i -> a_j for all i, j) and a_i -> v_j for all j != i+1?
            for j in range(k): add(x, j)
            for j in range(k):
                if j != (i + 1) % k: add(a, 2 * k + j)
        elif mode == 3:
            # Complete X -> A, a_i -> v_i, v_{i-1}
            for j in range(k): add(x, j)
            add(a, 2 * k + i)
            add(a, 2 * k + ((i - 1) % k))
    return n, adj

for mode in [0, 1, 2, 3]:
    print(f"\n=== Mode {mode} ===")
    for k in [3, 4, 5]:
        n, adj = build_G3k_sparse(k, mode)
        mc = mcomp_qks(n, adj)
        dp = dpruned_mcomp(n, adj)
        q0 = sum(1 << (k + i) for i in range(k))
        verts = [k + i for i in range(k)]
        if any((q & q0) == 0 for q in dp):
            val_f = Fraction(0)
        else:
            M2 = [[1 if not ((q >> v) & 1) else 0 for v in verts] for q in dp]
            v_comp, wf = exact_simplex_min_max(M2)
            val_f = Fraction(1) - v_comp
        disj = sum(1 for i in range(len(dp)) for j in range(i + 1, len(dp)) if (dp[i] & dp[j]) == 0)
        print(f"  k={k} (n={n}): |M-Comp|={len(mc)}, |dp|={len(dp)}, disj={disj}, FSQK_on_X={val_f}")
        if val_f > Fraction(1, 2) and k <= 4:
            print("    dp:", [[i for i in range(n) if (q>>i)&1] for q in dp])
