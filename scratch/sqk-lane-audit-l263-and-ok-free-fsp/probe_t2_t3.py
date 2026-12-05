import random
from fractions import Fraction
from explore import (
    make_digraph, is_sf, is_sink_free, is_sc, closed_out, two_out,
    is_indep, is_qk, is_out_kernel, all_qks, exact_fsp_lp, build_P7, build_D15_SC
)

def induced_sub(n, out_adj, keep_set):
    verts = sorted(keep_set)
    idx = {v: i for i, v in enumerate(verts)}
    arcs = []
    for u in verts:
        for v in out_adj[u]:
            if v in idx:
                arcs.append((idx[u], idx[v]))
    return verts, make_digraph(len(verts), arcs)

def sf_core(n, out_adj, keep_set):
    S = set(keep_set)
    while True:
        in_deg = {v: 0 for v in S}
        for u in S:
            for v in out_adj[u]:
                if v in S:
                    in_deg[v] += 1
        srcs = {v for v, d in in_deg.items() if d == 0}
        if not srcs:
            break
        S -= srcs
    return S

def has_out_kernel(n, out_adj):
    for q in all_qks(n, out_adj):
        if len(closed_out(n, out_adj, q)) == n:
            return True, q
    return False, None

def gen_lifts(n, out_adj, in_adj, force_mode="both"):
    """
    Generate QK families:
      L_pure: for each v, delete N^+[v], peel to SF core R; for each Q_R of R:
              if Q_R hits N^-(v): try Q_R; else try {v} U Q_R.
      L_seed: for each v, S_v = src(D - N^+[v]), delete N^+[v] U N^+[S_v], peel to SF core R;
              for each Q_R of R: Q0 = S_v U Q_R; if Q0 hits N^-(v): try Q0; else try {v} U Q0.
      L_force: for each u, B_u = N^+[u] U N^-(u):
              peeled: R_u = sf_core(V \ B_u), try {u} U Q_R for Q_R of R_u.
              unpeeled: try {u} U Q' for Q' of D[V \ B_u].
    """
    V = set(range(n))
    L_pure = set()
    L_seed = set()
    L_force_peeled = set()
    L_force_unpeeled = set()

    for v in range(n):
        Av = closed_out(n, out_adj, {v})
        # L-Pure(v)
        R = sf_core(n, out_adj, V - Av)
        if not R:
            q_cand = (v,)
            if is_qk(n, out_adj, q_cand):
                L_pure.add(q_cand)
        else:
            verts, (nr, outR, _) = induced_sub(n, out_adj, R)
            for qr_idx in all_qks(nr, outR):
                qr = {verts[i] for i in qr_idx}
                if qr & in_adj[v]:
                    cand = tuple(sorted(qr))
                else:
                    cand = tuple(sorted(qr | {v}))
                if is_qk(n, out_adj, cand):
                    L_pure.add(cand)

        # L-Seed-S_v(v)
        rem = V - Av
        in_deg_rem = {x: 0 for x in rem}
        for u in rem:
            for w in out_adj[u]:
                if w in rem:
                    in_deg_rem[w] += 1
        Sv = {x for x, d in in_deg_rem.items() if d == 0}
        Bv = Av | closed_out(n, out_adj, Sv)
        R2 = sf_core(n, out_adj, V - Bv)
        if not R2:
            q0 = set(Sv)
            if q0 & in_adj[v]:
                cand = tuple(sorted(q0))
            else:
                cand = tuple(sorted(q0 | {v}))
            if is_qk(n, out_adj, cand):
                L_seed.add(cand)
        else:
            verts, (nr, outR, _) = induced_sub(n, out_adj, R2)
            for qr_idx in all_qks(nr, outR):
                q0 = Sv | {verts[i] for i in qr_idx}
                if q0 & in_adj[v]:
                    cand = tuple(sorted(q0))
                else:
                    cand = tuple(sorted(q0 | {v}))
                if is_qk(n, out_adj, cand):
                    L_seed.add(cand)

        # L-Force(v)
        Bu = Av | in_adj[v]
        rem_u = V - Bu
        # Peeled
        Ru = sf_core(n, out_adj, rem_u)
        if not Ru:
            cand = (v,)
            if is_qk(n, out_adj, cand):
                L_force_peeled.add(cand)
        else:
            verts, (nr, outR, _) = induced_sub(n, out_adj, Ru)
            for qr_idx in all_qks(nr, outR):
                cand = tuple(sorted({v} | {verts[i] for i in qr_idx}))
                if is_qk(n, out_adj, cand):
                    L_force_peeled.add(cand)
        # Unpeeled
        if not rem_u:
            cand = (v,)
            if is_qk(n, out_adj, cand):
                L_force_unpeeled.add(cand)
        else:
            verts, (nr, outR, _) = induced_sub(n, out_adj, rem_u)
            for qr_idx in all_qks(nr, outR):
                cand = tuple(sorted({v} | {verts[i] for i in qr_idx}))
                if is_qk(n, out_adj, cand):
                    L_force_unpeeled.add(cand)

    return L_pure, L_seed, L_force_peeled, L_force_unpeeled

def check_graph(name, n, out_adj, in_adj):
    has_ok, ok = has_out_kernel(n, out_adj)
    qks = all_qks(n, out_adj)
    lp, ls, lfp, lfu = gen_lifts(n, out_adj, in_adj)
    t_full, _, _, _ = exact_fsp_lp(n, out_adj, qks)
    t_ps, _, _, _ = exact_fsp_lp(n, out_adj, sorted(lp | ls))
    t_psfp, _, _, _ = exact_fsp_lp(n, out_adj, sorted(lp | ls | lfp))
    t_psfu, _, _, _ = exact_fsp_lp(n, out_adj, sorted(lp | ls | lfu))
    t_all, _, _, _ = exact_fsp_lp(n, out_adj, sorted(lp | ls | lfp | lfu))
    print(f"{name:18s}: n={n} OK={has_ok} #QK={len(qks):3d} | Full={t_full} PS={t_ps} +Fp={t_psfp} +Fu={t_psfu} +Both={t_all}")
    return t_all

# 1. Test C3[C3,C3,C3] (9v out-kernel-free!)
def build_C3_C3():
    arcs = []
    for g in range(3):
        ng = (g + 1) % 3
        for i in range(3):
            arcs.append((3*g + i, 3*g + (i+1)%3))
            for j in range(3):
                arcs.append((3*g + i, 3*ng + j))
    return make_digraph(9, arcs)

# 2. Test C3[C3,C3,C3] with some arcs deleted or C3[P7, 1, 1] or circulants
def build_circ(n, jumps):
    arcs = [(i, (i + d) % n) for i in range(n) for d in jumps]
    return make_digraph(n, arcs)

print("=== Benchmark Out-Kernel-Free Digraphs ===")
check_graph("P_7", *build_P7())
check_graph("C3[C3,C3,C3]", *build_C3_C3())
check_graph("D15_SC", *build_D15_SC())
for name, n, jumps in [
    ("Circ9(1,2,4)", 9, [1, 2, 4]),
    ("Circ9(1,2,3,5)", 9, [1, 2, 3, 5]),
    ("Circ10(1,2,4)", 10, [1, 2, 4]),
    ("Circ11(1,2,4)", 11, [1, 2, 4]),
    ("Circ11(1,3,4,5,9)", 11, [1, 3, 4, 5, 9]),
    ("Circ12(1,2,4)", 12, [1, 2, 4]),
]:
    check_graph(name, *build_circ(n, jumps))

# 3. Quick random search for out-kernel-free sink-free SF digraphs n=7..10!
print("\n=== Random OK-free Sink-Free SF Search (n=7..10) ===")
rng = random.Random(12345)
found_okfree = 0
fails_ps = 0
fails_all = 0
for trial in range(400):
    n = rng.choice([7, 8, 9, 10])
    p = rng.uniform(0.25, 0.55)
    arcs = []
    for u in range(n):
        for v in range(u + 1, n):
            r = rng.random()
            if r < p:
                arcs.append((u, v))
            elif r < 2 * p and r < 0.85:
                arcs.append((v, u))
            elif rng.random() < 0.1:
                arcs.append((u, v))
                arcs.append((v, u))
    n, outD, inD = make_digraph(n, arcs)
    if not (is_sf(n, inD) and is_sink_free(n, outD)):
        continue
    has_ok, _ = has_out_kernel(n, outD)
    if has_ok:
        continue
    found_okfree += 1
    lp, ls, lfp, lfu = gen_lifts(n, outD, inD)
    t_ps, _, _, _ = exact_fsp_lp(n, outD, sorted(lp | ls))
    t_all, _, _, _ = exact_fsp_lp(n, outD, sorted(lp | ls | lfp | lfu))
    if t_ps is None or t_ps < Fraction(1, 2):
        fails_ps += 1
        print(f"  [PS FAIL] trial={trial} n={n} t_ps={t_ps} t_all={t_all}")
    if t_all is None or t_all < Fraction(1, 2):
        fails_all += 1
        print(f"  [ALL FAIL!!!] trial={trial} n={n} t_all={t_all} arcs={sorted((u,v) for u in range(n) for v in outD[u])}")
        break
print(f"Checked {found_okfree} OK-free sink-free SF digraphs: PS fails={fails_ps}, ALL fails={fails_all}")
