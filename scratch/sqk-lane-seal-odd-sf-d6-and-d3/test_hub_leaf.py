import sys
sys.path.insert(0, "scratch/sqk-lane-seal-odd-sf-d6-and-d3")
from verify_all import compute_in_adj, greedy_peel

for k, shifts in [(3, [1,1,1,2,2,2]), (5, [1,1,2,2,3,4]), (7, [1,2,3,4,5,6])]:
    n = 7 * k
    out = [0] * n
    for i in range(k):
        for j in range(6):
            leaf = k + 6 * i + j
            out[i] |= (1 << leaf)
            out[leaf] |= (1 << ((i + shifts[j]) % k))
    in_adj = compute_in_adj(n, out)
    for label, v in [("hub", 0), ("leaf", k)]:
        Sv, is_v1, Q0, R0, S_iso, I_cov, Dp = greedy_peel(n, out, in_adj, v, pick_mode="min_deg")
        v0v1 = Sv.bit_count() - (out[v].bit_count() + 2 + (1 if is_v1 else 0))
        rhs = out[v].bit_count() + 2 + (R0.bit_count() - 2*Q0.bit_count()) + I_cov.bit_count()
        t21 = S_iso.bit_count() - rhs
        print(f"k={k} n={n} {label}: d+={out[v].bit_count()}, |Sv|={Sv.bit_count()}, v1={int(is_v1)}, v0v1={v0v1}, |Q0|={Q0.bit_count()}, |R0|={R0.bit_count()}, |S_iso|={S_iso.bit_count()}, |I_cov|={I_cov.bit_count()}, t21={t21}")
