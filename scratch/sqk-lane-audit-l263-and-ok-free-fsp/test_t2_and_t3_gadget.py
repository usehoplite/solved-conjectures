import random
from fractions import Fraction
from explore import (
    make_digraph, is_sf, is_sink_free, is_sc, closed_out, two_out,
    is_indep, is_qk, is_out_kernel, all_qks, exact_fsp_lp
)
from probe_t2_t3 import gen_lifts, has_out_kernel, induced_sub, sf_core

# === PART 1: Test the 2-hub symmetric L-Force obstruction ===
# h1=0, h2=1
# X1={2,3,4} (h1 -> X1), R1={5,6,7} (C3, X1 -> R1, R1 -> h2)
# X2={8,9,10} (h2 -> X2), R2={11,12,13} (C3, X2 -> R2, R2 -> h1)
# Wait: let's check smaller first! Can R1, R2 be C2 (digons) or C3?
def test_2hub(r_size=2, x_size=3, extra_arcs=()):
    # 0=h1, 1=h2
    # X1 = [2 .. 2+x-1]
    # R1 = [2+x .. 2+x+r-1]
    # X2 = [2+x+r .. 2+2x+r-1]
    # R2 = [2+2x+r .. 2+2x+2r-1]
    n = 2 + 2*x_size + 2*r_size
    X1 = list(range(2, 2 + x_size))
    R1 = list(range(2 + x_size, 2 + x_size + r_size))
    X2 = list(range(2 + x_size + r_size, 2 + 2*x_size + r_size))
    R2 = list(range(2 + 2*x_size + r_size, n))
    arcs = []
    for x in X1:
        arcs.append((0, x))
        for r in R1:
            arcs.append((x, r))
    for i in range(r_size):
        arcs.append((R1[i], R1[(i+1)%r_size]))
        arcs.append((R1[i], 1))
    for x in X2:
        arcs.append((1, x))
        for r in R2:
            arcs.append((x, r))
    for i in range(r_size):
        arcs.append((R2[i], R2[(i+1)%r_size]))
        arcs.append((R2[i], 0))
    arcs.extend(extra_arcs)
    n, outD, inD = make_digraph(n, arcs)
    ok, _ = has_out_kernel(n, outD)
    qks = all_qks(n, outD)
    lp, ls, lfp, lfu = gen_lifts(n, outD, inD)
    U = sorted(lp | ls | lfp | lfu)
    t_full, _, _, _ = exact_fsp_lp(n, outD, qks)
    t_u, _, dw, dl = exact_fsp_lp(n, outD, U)
    print(f"2hub(r={r_size},x={x_size},+={len(extra_arcs)}): n={n} SF={is_sf(n,inD)} SC={is_sc(n,outD)} OK={ok} (0,1)inQK={(0,1) in qks} (0,1)inU={(0,1) in U} | Full={t_full} L_all={t_u}")
    if t_u is None or t_u < Fraction(1, 2):
        print("  !!! COUNTEREXAMPLE TO L-Pure + L-Seed-S_v + L-Force !!!")
        print("  dual_w =", dw, "dual_lam =", dl)
    return n, outD, inD, t_u

print("=== Testing 2-Hub L-Force Obstruction ===")
test_2hub(r_size=2, x_size=2)
test_2hub(r_size=2, x_size=3)
test_2hub(r_size=3, x_size=3)
# Try making it out-kernel-free by adding arcs inside X1, X2 or making X1 a C3?
# Wait: if X1 is a C3, does {0,1} still work? Yes! And R1 is C3, R2 is C3!
def test_2hub_c3():
    # 0=h1, 1=h2, X1={2,3,4} (C3), R1={5,6,7} (C3), X2={8,9,10} (C3), R2={11,12,13} (C3)
    # Wait: let's also try n=10: X1={2,3,4} (C3), R1={5,6} (C2), X2={7,8,9} (C3), R2={...}
    extra = [(2,3),(3,4),(4,2), (8,9),(9,10),(10,8)]
    test_2hub(r_size=3, x_size=3, extra_arcs=extra)
    # Also try with r=2 (C2) and x=3 (C3), n=12:
    extra12 = [(2,3),(3,4),(4,2), (7,8),(8,9),(9,7)]
    test_2hub(r_size=2, x_size=3, extra_arcs=extra12)

test_2hub_c3()

# === PART 2: Target 2 — 200 hard (1,2)-dicolorable SF digraphs ===
print("\n=== Target 2: Testing 200 (1,2)-Dicolorable SF Digraphs ===")
rng = random.Random(2026)

def build_random_12_dicolorable(rng, force_H_sf=True, force_no_safe_fb=True, nI=3, nH1=4, nH2=4):
    # V = I U H1 U H2; I independent, H1 acyclic, H2 acyclic -> H = H1 U H2 is 2-dicolorable (hence Two-KP!)
    n = nI + nH1 + nH2
    I = list(range(nI))
    H1 = list(range(nI, nI + nH1))
    H2 = list(range(nI + nH1, n))
    H = H1 + H2
    for _ in range(500):
        arcs = []
        # Acyclic inside H1 and H2
        for grp in (H1, H2):
            for i in range(len(grp)):
                for j in range(i + 1, len(grp)):
                    if rng.random() < 0.45:
                        arcs.append((grp[i], grp[j]))
        # Arbitrary between H1 and H2
        for u in H1:
            for v in H2:
                if rng.random() < 0.35:
                    arcs.append((u, v))
                if rng.random() < 0.35:
                    arcs.append((v, u))
        # Check H SF if required
        if force_H_sf:
            inH = {v: 0 for v in H}
            for u, v in arcs:
                inH[v] += 1
            for v in H:
                if inH[v] == 0:
                    # add an in-arc from the other part of H
                    other = H2 if v in H1 else H1
                    arcs.append((rng.choice(other), v))
        # Arbitrary between I and H (one-way arcs to break Safe-Feedback!)
        for x in I:
            for h in H:
                r = rng.random()
                if r < 0.25:
                    arcs.append((x, h))
                elif r < 0.50:
                    arcs.append((h, x))
                elif r < 0.55:
                    arcs.append((x, h))
                    arcs.append((h, x))
        nD, outD, inD = make_digraph(n, arcs)
        if not is_sf(nD, inD):
            continue
        if not force_H_sf:
            # ensure src(H) != empty
            Hset = set(H)
            if all(any(u in Hset for u in inD[h]) for h in H):
                continue
        if force_no_safe_fb:
            # ensure at least one x in I has an out-neighbor in H that is NOT an in-neighbor
            if not any(outD[x] - inD[x] for x in I):
                continue
        return nD, outD, inD, set(I), set(H)
    return None

for mode_name, f_sf in [("H SF, NO Safe-Feedback", True), ("src(H) != empty", False)]:
    tested = 0
    fsp_pass = 0
    ok_free_cnt = 0
    sp_pass = 0
    ires_only_pass = 0
    for trial in range(100):
        res = build_random_12_dicolorable(rng, force_H_sf=f_sf, force_no_safe_fb=True,
                                          nI=rng.randint(2, 4), nH1=rng.randint(2, 4), nH2=rng.randint(2, 4))
        if res is None:
            continue
        nD, outD, inD, Iset, Hset = res
        tested += 1
        qks = all_qks(nD, outD)
        t, _, _, _ = exact_fsp_lp(nD, outD, qks)
        if t is not None and t >= Fraction(1, 2):
            fsp_pass += 1
        else:
            print(f"  [FSP FAIL?!] mode={mode_name} trial={trial} t={t}")
        ok, _ = has_out_kernel(nD, outD)
        if not ok:
            ok_free_cnt += 1
        # Check Strong-P (exists pair Q1, Q2 with |Q1|+|Q2|<=n and N^+[Q1] U N^+[Q2] = V)
        c1s = [closed_out(nD, outD, q) for q in qks]
        found_sp = False
        for i in range(len(qks)):
            for j in range(i, len(qks)):
                if len(qks[i]) + len(qks[j]) <= nD and len(c1s[i] | c1s[j]) == nD:
                    found_sp = True
                    break
            if found_sp:
                break
        if found_sp:
            sp_pass += 1
    print(f"Mode [{mode_name}]: tested={tested}, FSP_pass={fsp_pass}/{tested}, Strong-P={sp_pass}/{tested}, OK-free={ok_free_cnt}")
