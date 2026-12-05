from fractions import Fraction
import verify_all as va

def inspect(name, n, arcs, w):
    print(f"=== {name} ===")
    out, inn = va.make_digraph(n, arcs)
    W = sum(w)
    allm = (1 << n) - 1
    print("sf:", va.is_source_free(n, inn), "alpha:", va.alpha_digraph(n, out, inn), "W:", W)
    iss = va.all_independent_sets(n, out, inn)
    qks = va.all_qks(n, out, inn)
    vqk = 0
    for q in qks: vqk |= q
    print("V_QK:", [v for v in range(n) if (vqk >> v) & 1])
    print("Non-V_QK:", [v for v in range(n) if not ((vqk >> v) & 1)])
    I_star = max(iss, key=lambda S: (va.weight_mask(w, va.np_closed(out, S)), va.np_closed(out, S).bit_count()))
    B_star = allm ^ va.npp_closed(out, I_star)
    print("I*:", [i for i in range(n) if (I_star >> i) & 1],
          "w(N+[I*]):", Fraction(va.weight_mask(w, va.np_closed(out, I_star)), W),
          "B*:", [i for i in range(n) if (B_star >> i) & 1])
    # Phi_QK over ALL v in V vs v in V_QK
    max_phi_vqk = Fraction(0)
    max_phi_all = Fraction(0)
    for v in range(n):
        mqk = 0
        for u in range(n):
            if u != v and not ((out[v] >> u) & 1) and not ((out[u] >> v) & 1):
                if va.is_qk(n, out, (1 << v) | (1 << u)):
                    mqk |= 1 << u
        val = Fraction(va.weight_mask(w, va.np_closed(out, 1 << v)), W) + Fraction(va.weight_mask(w, mqk), 2 * W)
        if val > max_phi_all: max_phi_all = val
        if ((vqk >> v) & 1) and val > max_phi_vqk: max_phi_vqk = val
    print("max Phi_QK (v in V_QK):", max_phi_vqk, "| (all v):", max_phi_all)
    # Check QKs of D contained in B(S) vs QKs of D intersecting B(S) vs QKs of D[B(S)]!
    for S in iss:
        if 2 * va.weight_mask(w, va.np_closed(out, S)) > W:
            BS = allm ^ va.npp_closed(out, S)
            if BS == 0: continue
            sv = [i for i in range(n) if (S >> i) & 1]
            bv = [i for i in range(n) if (BS >> i) & 1]
            q_in_B = [q for q in qks if (q & BS) == q]
            q_hit_B = [q for q in qks if (q & BS) != 0]
            best_in = max((Fraction(va.weight_mask(w, va.np_closed(out, q)), W) for q in q_in_B), default=Fraction(0))
            best_hit = max((Fraction(va.weight_mask(w, va.np_closed(out, q)), W) for q in q_hit_B), default=Fraction(0))
            print(f"  Heavy non-QK S={sv} w(N+[S])/W={Fraction(va.weight_mask(w, va.np_closed(out, S)), W)} B(S)={bv} | q<=B: {best_in} | q cap B != 0: {best_hit}")
    # Check if ANY QK of D has w(N+[Q]) >= W/2
    best_qk = max((Fraction(va.weight_mask(w, va.np_closed(out, q)), W), [i for i in range(n) if (q>>i)&1]) for q in qks)
    print("Best QK of D:", best_qk)

inspect("FOUND_BISTAR", 7, [(0,5), (0,6), (1,3), (1,5), (2,1), (2,4), (3,0), (3,6), (4,1), (5,2), (5,3), (6,5)], [1, 27, 1, 18, 1, 17, 17])
inspect("FOUND_B2", 7, [(1,0), (2,3), (2,6), (3,4), (3,5), (4,0), (4,1), (5,2), (5,6), (6,0), (6,3), (6,4)], [29, 1, 1, 10, 5, 10, 26])
