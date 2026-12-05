import random
from probe_t22_deep import solve_bp_lp
from probe_t22_and_t3 import is_sc, has_gid, has_gnid, has_thm_c, has_thm_c_swap, has_u_star_star_peel_not_indep
from probe_t22_and_t3_v2 import has_thm_c_swap_w, has_thm_c_digon_w

# 1. Targeted stress test on b_cnt = 3 with T != empty (some vertices of K_P out-dominated by all of C_3)
random.seed(1337)
fails = 0
min_t = 1.0
best = None
for trial in range(10000):
    # K_P = S (size 3..5) U T (size 0..4)
    s_cnt = random.randint(3, 5)
    t_cnt = random.randint(0, 4)
    nP = 3 + s_cnt + t_cnt
    adjP = [0] * nP
    adjP[0] |= 1 << 1
    adjP[1] |= 1 << 2
    adjP[2] |= 1 << 0
    # T = 3+s_cnt .. nP-1: all b -> T
    for k in range(3 + s_cnt, nP):
        for b in range(3):
            adjP[b] |= 1 << k
    # S = 3 .. 3+s_cnt-1: each b gets at least 1 in-neighbor in S
    for b in range(3):
        adjP[3 + b] |= 1 << b
        for k in range(3, 3 + s_cnt):
            if k == 3 + b: continue
            if random.random() < 0.7: adjP[b] |= 1 << k
            else: adjP[k] |= 1 << b
    # K_P tournament (or alpha<=2 with T -> S or S -> T)
    # Try making T beat S so T has high out-degree and S has low out-degree!
    for a in range(3, nP):
        for b in range(a + 1, nP):
            if a < 3 + s_cnt and b >= 3 + s_cnt:
                # a in S, b in T
                if random.random() < 0.85: adjP[b] |= 1 << a
                else: adjP[a] |= 1 << b
            else:
                if random.random() < 0.5: adjP[a] |= 1 << b
                else: adjP[b] |= 1 << a
    t, dual = solve_bp_lp(nP, 3, adjP)
    if t < min_t:
        min_t = t
        best = (nP, adjP, t, dual)
    if t < 0.5 - 1e-7:
        fails += 1

print(f"[TARGETED b_cnt=3 (S U T)] 10000 trials: fails={fails}, min_t={min_t:.6f}")
if best and best[2] < 0.5 - 1e-7:
    print(f"  WITNESS: nP={best[0]}, t={best[2]:.6f}, dual={[round(x,4) for x in best[3]]}")

# 2. Exhaustive n=4 ALL labeled SC digraphs (Delta^- <= 3 is automatic for n=4!)
# There are 2^12 = 4096 labeled loopless digraphs on 4 vertices.
n = 4
arcs = [(i, j) for i in range(n) for j in range(n) if i != j]
sc_cnt = 0
esc_old = 0
esc_cswap = 0
esc_new = 0
for mask in range(1 << len(arcs)):
    adj = [0] * n
    for bit, (u, v) in enumerate(arcs):
        if (mask >> bit) & 1:
            adj[u] |= 1 << v
    if not is_sc(n, adj):
        continue
    sc_cnt += 1
    if has_gid(n, adj) or has_gnid(n, adj) or has_thm_c(n, adj) or has_u_star_star_peel_not_indep(n, adj):
        continue
    esc_old += 1
    if not has_thm_c_swap(n, adj):
        esc_cswap += 1
    if not (has_thm_c_swap_w(n, adj) or has_thm_c_digon_w(n, adj)):
        esc_new += 1

print(f"\n[EXHAUSTIVE n=4 ALL LABELED SC] sc={sc_cnt}:")
print(f"  Escapers of {{GID, GNID, C, U**}}:                {esc_old}")
print(f"  Escapers of {{GID, GNID, C, C-Swap, U**}}:        {esc_cswap}")
print(f"  Escapers of {{GID, GNID, C, C-Swap-W, C-DigonW, U**}}: {esc_new}")
