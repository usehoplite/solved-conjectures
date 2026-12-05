from fractions import Fraction
from explore import (
    make_digraph, is_sf, is_sink_free, is_sc, closed_out, two_out,
    is_indep, is_qk, all_qks, exact_fsp_lp
)
from probe_t2_t3 import gen_lifts, has_out_kernel

def test_construction(name, n, arcs):
    n, outD, inD = make_digraph(n, arcs)
    sf = is_sf(n, inD)
    snkf = is_sink_free(n, outD)
    sc = is_sc(n, outD)
    ok, ok_set = has_out_kernel(n, outD)
    qks = all_qks(n, outD)
    lp, ls, lfp, lfu = gen_lifts(n, outD, inD)
    U = sorted(lp | ls | lfp | lfu)
    t_full, w_full, _, _ = exact_fsp_lp(n, outD, qks)
    t_u, w_u, dw, dl = exact_fsp_lp(n, outD, U)
    print(f"{name}: n={n} SF={sf} sink_free={snkf} SC={sc} OK={ok} #QK={len(qks)} #U={len(U)} | Full={t_full} L_all={t_u}")
    if t_u is None or t_u < Fraction(1, 2):
        print("  *** CERTIFIED COUNTEREXAMPLE TO L-Pure + L-Seed-S_v + L-Force (peeled & unpeeled)! ***")
        print("  dual_w =", dw, "dual_lam =", dl)
        print("  Full QKs missed by U:", [q for q in qks if q not in set(U) and len(q) <= n//2][:10])
    return t_u

# Construction 1: 2-hub L-Force blocker + starved Z = {z0, z1, z2}
# Vertices:
#   0 = h1 (hub covering Z = {2, 3, 4}, and 2-covering R1 = {5, 6, 7} via Z -> R1!)
#   1 = h2 (second hub covering Y = {8, 9, 10}, and 2-covering R2 = {11, 12, 13} via Y -> R2!)
#   Wait: let's make Y = {a0, a1, a2} (a C3!) so a_i -> z_i (unique non-hub in-neighbor of z_i!),
#   and h2 -> Y, Y -> R2, R2 -> h1, R1 -> h2!
#   Wait: how do we stop z_i from being in Q?
#   Notice if z_i is in Q, z_i -> R1 (3 vertices), and R1 -> h2, so z_i 2-covers h2!
#   What if z_i is NOT independent of z_j? No, if z_0 -> z_1 -> z_2 -> z_0, z_0 covers 2/3 of Z.
#   What if z_0, z_1, z_2 has 4 vertices (or 3 vertices where z_i can't be in Q without hitting > n/2)?
#   Let's test BOTH:
#   (A) Make Z = {z0, z1, z2} have a_i -> z_i, and b_i = R2[i] -> a_i AND b_i -> z_i? No, then b_i covers z_i.
#   Wait: if z_i has ONLY in-neighbors {h1, a_i}, and z_i -> R1, let's see what QKs exist!
arcs = []
# 0=h1, 1=h2, Z={2,3,4}, R1={5,6,7} (C3), Y={8,9,10} (C3), R2={11,12,13} (C3)
Z = [2, 3, 4]
R1 = [5, 6, 7]
Y = [8, 9, 10]
R2 = [11, 12, 13]
for i in range(3):
    arcs.append((0, Z[i]))
    arcs.append((Y[i], Z[i]))
    for r in R1:
        arcs.append((Z[i], r))
    arcs.append((R1[i], R1[(i+1)%3]))
    arcs.append((R1[i], 1))
    arcs.append((1, Y[i]))
    arcs.append((Y[i], Y[(i+1)%3]))
    for r in R2:
        arcs.append((Y[i], r))
    arcs.append((R2[i], R2[(i+1)%3]))
    arcs.append((R2[i], 0))
test_construction("Base14", 14, arcs)

# Now kill z_i from being in ANY QK (or in U):
# If we add arcs Z[i] -> R2[i] (NO, that 2-covers 0).
# What if we add arcs R2 -> Z (no, then R2 covers Z!).
# Wait: why was L_all >= 1/2 in Base14? Let's print the QKs in U that cover Z!
n, outD, inD = make_digraph(14, arcs)
lp, ls, lfp, lfu = gen_lifts(14, outD, inD)
U = sorted(lp | ls | lfp | lfu)
print("Base14 QKs in U covering >=2 of Z={2,3,4}:")
for q in U:
    c1 = closed_out(14, outD, q)
    hit = len(c1 & {2,3,4})
    if hit >= 2 and len(q) <= 7:
        print(f"  q={q} (|q|={len(q)}) hits {hit} of Z, in_lp={q in lp} in_ls={q in ls} in_lfp={q in lfp} in_lfu={q in lfu}")
