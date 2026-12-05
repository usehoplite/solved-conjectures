import random
from fractions import Fraction
from explore import (
    make_digraph, is_sf, is_sink_free, is_sc, closed_out, two_out,
    is_indep, is_qk, is_out_kernel, all_qks, exact_fsp_lp, build_P7
)

def induced_sub(n, out_adj, keep_set):
    verts = sorted(keep_set)
    idx = {v: i for i, v in enumerate(verts)}
    arcs = [(idx[u], idx[v]) for u in verts for v in out_adj[u] if v in idx]
    return verts, make_digraph(len(verts), arcs)

def sf_core(n, out_adj, keep_set):
    S = set(keep_set)
    while True:
        in_deg = {v: 0 for v in S}
        for u in S:
            for v in out_adj[u]:
                if v in S: in_deg[v] += 1
        srcs = {v for v, d in in_deg.items() if d == 0}
        if not srcs: break
        S -= srcs
    return S

def gen_lifts(n, out_adj, in_adj):
    V = set(range(n))
    lp, ls, lfp, lfu = set(), set(), set(), set()
    for v in range(n):
        Av = closed_out(n, out_adj, {v})
        R = sf_core(n, out_adj, V - Av)
        if not R:
            if is_qk(n, out_adj, (v,)): lp.add((v,))
        else:
            verts, (nr, outR, _) = induced_sub(n, out_adj, R)
            for qr_idx in all_qks(nr, outR):
                qr = {verts[i] for i in qr_idx}
                cand = tuple(sorted(qr if (qr & in_adj[v]) else (qr | {v})))
                if is_qk(n, out_adj, cand): lp.add(cand)
        rem = V - Av
        Sv = {x for x in rem if not (in_adj[x] & rem)}
        Bv = Av | closed_out(n, out_adj, Sv)
        R2 = sf_core(n, out_adj, V - Bv)
        if not R2:
            q0 = set(Sv)
            cand = tuple(sorted(q0 if (q0 & in_adj[v]) else (q0 | {v})))
            if is_qk(n, out_adj, cand): ls.add(cand)
        else:
            verts, (nr, outR, _) = induced_sub(n, out_adj, R2)
            for qr_idx in all_qks(nr, outR):
                q0 = Sv | {verts[i] for i in qr_idx}
                cand = tuple(sorted(q0 if (q0 & in_adj[v]) else (q0 | {v})))
                if is_qk(n, out_adj, cand): ls.add(cand)
        Bu = Av | in_adj[v]
        rem_u = V - Bu
        Ru = sf_core(n, out_adj, rem_u)
        for target, Sset in [(Ru, lfp), (rem_u, lfu)]:
            if not target:
                if is_qk(n, out_adj, (v,)): Sset.add((v,))
            else:
                verts, (nr, outR, _) = induced_sub(n, out_adj, target)
                for qr_idx in all_qks(nr, outR):
                    cand = tuple(sorted({v} | {verts[i] for i in qr_idx}))
                    if is_qk(n, out_adj, cand): Sset.add(cand)
    return lp, ls, lfp, lfu

# Test adversarial mu_R on an explicit OUT-KERNEL-FREE sink-free SC digraph!
# Idea: Build a 10v or 11v OK-free SC digraph where:
#   - 0..6 is P_7 (out-kernel-free!) or C_3[C_3,C_3,C_3]
#   - Wait: let's build an OK-free analog of W10_PureSeed!
# First, build a clean 10v W10_PureSeed (or 9v/10v graph where PS < 1/2):
# Look at W7_a: 0->1->2->0, {0,1,2}->3, 3->{4,5,6}, {4,5,6}->0.
# In W7_a, LP = 0, PS = 5/6 (because v=0 gives S_0 = {4,5,6}!).
# Why did v=0 give S_0 = {4,5,6}? Because 4,5,6 had ONLY in-neighbor 3 in A_0!
# To make S_v NOT contain {4,5,6} (so BOTH L-Pure AND L-Seed-S_v miss {4,5,6} AND miss 3!),
# give {4,5,6} in-neighbors from a C_3 {7,8,9} (7->4, 8->5, 9->6), AND make 7,8,9 -> 3 (so 3 hits Case 1!),
# AND prevent {4,5,6} from being a QK by having 4,5,6 ONLY go to 1 (Wait: if 4,5,6 -> 0, then {4,5,6} -> 0 -> 1 -> 2, so 2 is distance 3 from {4,5,6}! Wait: earlier {4,5,6} wasn't a QK alone, {2,4,5,6} was!).
# To stop {2,4,5,6} from being a QK of size <= n/2, just add 2 -> 4,5,6? No, then 2 covers 4,5,6!
# Add 4,5,6 -> 2! Then {2,4,5,6} is NOT independent!
# WAIT A SECOND! If 4,5,6 -> {0, 1, 2} (Wait: then {4,5,6} IS a QK of size 3!).
# Instead: 4->0, 5->1, 6->2 AND 4->1, 5->2, 6->0? No, keep 4,5,6 -> 0 AND 0->1->2->0, and add ONE vertex 10:
# Let's test a small 10-vertex search for PS < 1/2 first!
def test_W10_variants():
    # Structure of W10_PureSeed from Lane 260/263:
    # K = {2, 3, 5, 7, 8} is a dominating kernel, {0, 4} is a 2-vertex QK, dual is on {2, 5, 8}!
    # Notice V \ K = {0, 1, 4, 6, 9}!
    # 4 -> {2, 5, 8} (hub 4 covers {2, 5, 8}!)
    # And {2, 5, 8} are 3 vertices, each also covered by 1 vertex of a C3: say 1->2, 6->5, 9->8?
    # Wait: 0 is in {0, 4}, so 0 covers {1, 6, 9}?! Or 0 -> {1, 6, 9} -> {2, 5, 8}?!
    # Wait: if 4 -> {2, 5, 8} and {1, 6, 9} -> 4 (C3: 1->6->9->1), then 0 -> {1, 6, 9} -> 4!
    # And what about 3, 7 in K = {2, 3, 5, 7, 8}?
    # Let's test!
    arcs = [
        (1, 6), (6, 9), (9, 1),     # C3 on {1,6,9}
        (1, 4), (6, 4), (9, 4),     # C3 -> hub 4
        (4, 2), (4, 5), (4, 8),     # hub 4 -> {2,5,8}
        (1, 2), (6, 5), (9, 8),     # 1-to-1 from C3 to {2,5,8}
        (0, 1), (0, 6), (0, 9),     # 0 -> C3
        (2, 0), (5, 0), (8, 0),     # {2,5,8} -> 0
        (0, 3), (0, 7),             # 0 -> {3, 7}
        (3, 1), (3, 6), (7, 9),     # {3,7} -> C3
        (3, 4), (7, 4),             # {3,7} -> 4
    ]
    # Check K = {2,3,5,7,8}: covers 0 (from 2,5,8), 1,6,9 (from 3,7), 4 (from 3,7)! YES! K is a dominating kernel!
    n, outD, inD = make_digraph(10, arcs)
    qks = all_qks(n, outD)
    lp, ls, lfp, lfu = gen_lifts(n, outD, inD)
    print("W10_cand1:",
          "SF=", is_sf(n, inD), "snkf=", is_sink_free(n, outD), "SC=", is_sc(n, outD),
          "K_ok=", is_out_kernel(n, outD, {2,3,5,7,8}),
          "(0,4)inQK=", (0,4) in qks, "(0,4)inPS=", (0,4) in (lp|ls), "(0,4)inF=", (0,4) in (lfp|lfu),
          "Full=", exact_fsp_lp(n, outD, qks)[0],
          "PS=", exact_fsp_lp(n, outD, sorted(lp|ls))[0],
          "PS+F=", exact_fsp_lp(n, outD, sorted(lp|ls|lfp|lfu))[0])
    if exact_fsp_lp(n, outD, sorted(lp|ls))[0] < Fraction(1, 2):
        print("  PS dual:", exact_fsp_lp(n, outD, sorted(lp|ls))[2:])
        print("  PS+{0,4}:", exact_fsp_lp(n, outD, sorted(lp|ls|{(0,4)}))[0])

test_W10_variants()
