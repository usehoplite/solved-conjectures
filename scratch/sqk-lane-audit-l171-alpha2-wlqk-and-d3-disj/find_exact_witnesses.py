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
    rng = random.Random(42)
    found_bi = None
    found_b2 = None
    for trial in range(80000):
        n = 7
        k = rng.choice([2, 3])
        p_miss = rng.uniform(0.35, 0.95)
        miss = set()
        for i in range(k):
            for j in range(k, n):
                if rng.random() < p_miss:
                    miss.add((i, j))
        arcs = []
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
        for _ in range(15):
            w = [rng.choice([1, 1, 2, 3, 5]) for _ in range(n)]
            for v in non_vqk:
                w[v] += rng.choice([8, 15, 25, 40])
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
