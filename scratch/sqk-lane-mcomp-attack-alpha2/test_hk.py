from fractions import Fraction
from probe_known import analyze, is_qk_in, mcomp_qks, dpruned_mcomp, is_indep, exact_simplex_min_max, n1

def build_Hk(k, extra_mode=0):
    n = 3 * k
    adj = [0] * n
    def add(u, v): adj[u] |= (1 << v)
    for i in range(k):
        a = i
        x = k + i
        v = 2 * k + i
        a_next = (i + 1) % k
        add(a, x)
        add(x, v)
        add(v, a_next)
        for j in range(k):
            if j != i:
                add(x, j)
    if extra_mode == 1:
        for i in range(k):
            for j in range(i + 1, k):
                if ((j - i) % k) <= k // 2:
                    add(2*k + i, 2*k + j)
                else:
                    add(2*k + j, 2*k + i)
    return n, adj

for k in [3, 4, 5]:
    n, adj = build_Hk(k, 1)
    print(f"\n--- H_{3*k}_tourn (k={k}) ---")
    mc = mcomp_qks(n, adj)
    dp = dpruned_mcomp(n, adj)
    print(f"|M-Comp|={len(mc)}, |D-pruned|={len(dp)}")
    print("D-pruned:", [[i for i in range(n) if (q>>i)&1] for q in dp])
    q0 = sum(1 << (k + i) for i in range(k))
    assert is_indep(n, adj, q0)
    verts = [k + i for i in range(k)]
    if any((q & q0) == 0 for q in dp):
        print("Q0={x_i} has a disjoint D-pruned QK!")
    else:
        M2 = [[1 if not ((q >> v) & 1) else 0 for v in verts] for q in dp]
        v_comp, wf = exact_simplex_min_max(M2)
        val_f = Fraction(1) - v_comp
        print(f"!!! D-pruned M-Comp FSQK on Q0={verts}: EXACT VAL = {val_f} ({float(val_f):.6f}), w = {[str(x) for x in wf]} !!!")
    M = [[1 if (n1(n, adj, q) >> j) & 1 else 0 for j in range(n)] for q in mc]
    val_w, ww = exact_simplex_min_max(M)
    print(f"M-Comp WLQK = {val_w} ({float(val_w):.6f})")
