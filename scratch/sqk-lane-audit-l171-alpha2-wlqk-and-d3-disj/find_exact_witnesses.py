import random
from fractions import Fraction
import verify_all as va

def eval_instance(n, out, inn, w):
    W = sum(w)
    iss = va.all_independent_sets(n, out, inn)
    qks = va.all_qks(n, out, inn)
    vqk = 0
    for q in qks:
        vqk |= q
    I_star = max(iss, key=lambda S: (va.weight_mask(w, va.np_closed(out, S)), va.np_closed(out, S).bit_count()))
    allm = (1 << n) - 1
    B_star = allm ^ va.npp_closed(out, I_star)
    max_phi = Fraction(0)
    for v in range(n):
        if not ((vqk >> v) & 1):
            continue
        mqk = 0
        for u in range(n):
            if u != v and not ((out[v] >> u) & 1) and not ((out[u] >> v) & 1):
                if va.is_qk(n, out, (1 << v) | (1 << u)):
                    mqk |= 1 << u
        val = Fraction(va.weight_mask(w, va.np_closed(out, 1 << v)), W) + Fraction(va.weight_mask(w, mqk), 2 * W)
        if val > max_phi:
            max_phi = val
    max_bi = max((Fraction(va.weight_mask(w, va.np_closed(out, q)), W) for q in qks if (q & B_star) == q), default=Fraction(0))
    B2_qks = set()
    B12_qks = set()
    for S in iss:
        if 2 * va.weight_mask(w, va.np_closed(out, S)) > W:
            BS = allm ^ va.npp_closed(out, S)
            for q in qks:
                if (q & BS) == q:
                    B12_qks.add(q)
                    if S.bit_count() == 2:
                        B2_qks.add(q)
    max_b2 = max((Fraction(va.weight_mask(w, va.np_closed(out, q)), W) for q in B2_qks), default=Fraction(0))
    max_b12 = max((Fraction(va.weight_mask(w, va.np_closed(out, q)), W) for q in B12_qks), default=Fraction(0))
    max_qk = max(Fraction(va.weight_mask(w, va.np_closed(out, q)), W) for q in qks)
    return I_star, B_star, max_phi, max_bi, max_b2, max_b12, max_qk

def main():
    arcs_w8 = [
        (0,1),(1,2),(2,0),(0,3),(1,3),(2,3),
        (4,5),(5,6),(6,4),(4,7),(5,7),(6,7),
    ]
    w8 = [0, 0, 0, 1, 0, 0, 0, 1]
    out8, inn8 = va.make_digraph(8, arcs_w8)
    assert va.is_source_free(8, inn8) and va.alpha_digraph(8, out8, inn8) == 2
    res8 = eval_instance(8, out8, inn8, w8)
    print("W8_tight_PB check:", "Phi=", res8[2], "BI*=", res8[3], "B2=", res8[4], "B12=", res8[5], "maxQK=", res8[6])

    rng = random.Random(42)
    found_bi = None
    found_b2 = None
    for trial in range(50000):
        n = 7
        arcs = []
        miss = set(rng.sample([(i, j) for i in range(n) for j in range(i + 1, n)], rng.randint(1, 5)))
        for i in range(n):
            for j in range(i + 1, n):
                if (i, j) in miss:
                    continue
                if rng.random() < 0.5:
                    arcs.append((i, j))
                else:
                    arcs.append((j, i))
        out, inn = va.make_digraph(n, arcs)
        if not va.is_source_free(n, inn) or va.alpha_digraph(n, out, inn) != 2:
            continue
        qks = va.all_qks(n, out, inn)
        vqk = 0
        for q in qks:
            vqk |= q
        if vqk == 127:
            continue
        non_vqk = [v for v in range(n) if not ((vqk >> v) & 1)]
        for _ in range(10):
            w = [rng.choice([1, 2, 3, 5, 8]) for _ in range(n)]
            for v in non_vqk:
                w[v] += rng.choice([5, 10, 15, 20])
            I_star, B_star, max_phi, max_bi, max_b2, max_b12, max_qk = eval_instance(n, out, inn, w)
            if max_phi < Fraction(1, 2):
                if found_bi is None and B_star != 0 and max_bi < Fraction(1, 2):
                    found_bi = (arcs, w, I_star, B_star, max_phi, max_bi, max_b2, max_b12, max_qk)
                    print("FOUND W7_break_BIstar:", w, "Phi=", max_phi, "BI*=", max_bi, "B2=", max_b2, "B12=", max_b12, "maxQK=", max_qk)
                if found_b2 is None and max_b2 < Fraction(1, 2):
                    found_b2 = (arcs, w, I_star, B_star, max_phi, max_bi, max_b2, max_b12, max_qk)
                    print("FOUND W7_break_B2:", w, "Phi=", max_phi, "BI*=", max_bi, "B2=", max_b2, "B12=", max_b12, "maxQK=", max_qk)
        if found_bi and found_b2:
            break
    print("Done n=7:", found_bi is not None, found_b2 is not None)
    if found_bi:
        print("BIstar arcs =", found_bi[0])
        print("BIstar w =", found_bi[1])
    if found_b2:
        print("B2 arcs =", found_b2[0])
        print("B2 w =", found_b2[1])

if __name__ == "__main__":
    main()
