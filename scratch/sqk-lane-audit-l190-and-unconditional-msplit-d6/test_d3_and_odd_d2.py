from math import comb

def sperner_max_subsets_ge(M, min_k):
    if min_k > M:
        return 0
    best_k = max(min_k, M // 2)
    return comb(M, best_k)

def min_u_for_ell(ell, d_v, min_d):
    u = 0
    while sperner_max_subsets_ge(d_v + u, min_d) < ell:
        u += 1
    return u

def check_even_d3_full():
    """Check all (S, l1, l2, l3, m2) for even-n oriented Delta^+ <= 6, d^+(v)=3 (delta^+ >= 3)."""
    raw = []
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for l3 in range(l2 + 1):
                for m2 in range(10):
                    max_c = sum(min(m2, 6 - l) for l in (l1, l2, l3))
                    if max_c < 2 * m2:
                        continue
                    S = l1 + l2 + l3 + m2
                    min_u = max(min_u_for_ell(l, 3, 3) for l in (l1, l2, l3))
                    if S < 6 + min_u:
                        continue
                    if S < 11:
                        continue
                    raw.append((S, l1, l2, l3, m2))

    surv = []
    for S, l1, l2, l3, m2 in raw:
        ls = [l1, l2, l3]
        U_max = S - 6 # by Thm 3.B at v
        # For each i with ls[i] > 0, check if there exists a valid (U_i size >= min_u_i)
        # AND enough distinct Sperner-antichain subsets of (N^+[v]\{w_i}) union U_i of size >= 3
        # such that EVERY chosen s in L(w_i) satisfies Theorem 1.1++!
        # Let's check for each possible u_i = |U_i| in [min_u_i .. U_max]:
        ok_tuple = True
        details = []
        for i in range(3):
            li = ls[i]
            if li == 0:
                details.append("l=0")
                continue
            others = [j for j in range(3) if j != i]
            # Try all u_i from 0 to U_max:
            best_ui_ok = False
            valid_uis = []
            for ui in range(0, U_max + 1):
                # For a fixed ui = |U_i|, which out-neighborhood signatures (h_v, H_mask, k_u)
                # satisfy Theorem 1.1++?
                # Here k_u = |N+(s) cap U_i| in [0..ui], and s may also have extra arcs to U(v)\U_i,
                # wait: U_i = N+(L(w_i)) \ N+[v], so ALL out-neighbors of s outside N+[v] ARE in U_i!!
                # OH!! YES!! Because s in L(w_i) => N+(s) \ N+[v] <= U_i!!
                # So k_u = d_s - h_v - |H| <= ui!!
                # AND |U_new(v, s)| >= ui - k_u!!
                # Let's compute the exact lower bound on RHS of Thm 1.1++ for signature (h_v, H, k_u):
                allowed_sigs = []
                for h_v in (0, 1):
                    for mask in range(4):
                        H = [others[b] for b in range(2) if (mask >> b) & 1]
                        for k_u in range(0, ui + 1):
                            d_s = h_v + len(H) + k_u
                            if d_s < 3 or d_s > 6:
                                continue
                            # Contribution of v:
                            c_v = 0 if h_v == 1 else 1
                            # Contribution of w_i:
                            # if h_v == 0: w_i cannot be in S_init(s), so w_i in F (+1)
                            # if h_v == 1: either w_i in F (+1) or w_i in S_init(s) (+(li - 1) to |U(s) cap B2|)
                            c_wi = 1 if h_v == 0 else min(1, li - 1)
                            # Contribution of each w_j (j != i):
                            # if j in H: +ls[j] (to overlap)
                            # if j not in H:
                            #   if h_v == 0: w_j in F (+1)
                            #   if h_v == 1: either w_j in F (+1) or w_j in S_init(s) (+ls[j] to |U(s) cap B2|)
                            c_others = 0
                            for j in others:
                                if j in H:
                                    c_others += ls[j]
                                else:
                                    c_others += 1 if h_v == 0 else min(1, ls[j])
                            # Contribution of U_new(v, s): >= ui - k_u
                            c_unew = ui - k_u
                            rhs = 2 * d_s + 5 + c_v + c_wi + c_others + c_unew
                            if S >= rhs:
                                allowed_sigs.append((h_v, mask, k_u, d_s, rhs))
                if not allowed_sigs:
                    continue
                # Now check if there exists a Sperner antichain of size li in the poset of allowed subsets
                # of the (3 + ui)-element ground set {v, w_{o0}, w_{o1}} union {0..ui-1}!
                # Actually, first upper bound: count total allowed subsets, or check max antichain!
                # Notice: for any fixed (h_v, mask), the allowed k_u form a set K(h_v, mask).
                # Let's compute exact max antichain size or at least sum over (h_v, mask) / exact Dilworth/LYM!
                # Since 3 + ui <= 3 + 12 = 15, even better: check if total number of allowed subsets >= li,
                # and check exact LYM / max antichain!
                # First, notice: if ui > 0, EVERY element of U_i must be hit by at least one s in L(w_i),
                # so sum of k_u over the li vertices must be >= ui (in fact max k_u * li >= ui).
                total_subsets = sum(comb(ui, k_u) for (_, _, k_u, _, _) in allowed_sigs)
                max_ku = max(k_u for (_, _, k_u, _, _) in allowed_sigs)
                if total_subsets < li or max_ku * li < ui:
                    continue
                # Also check Sperner / antichain bound:
                # Group allowed_sigs by (h_v, mask): for each (h_v, mask), the max antichain of subsets
                # with that fixed (h_v, mask) is max_{k_u in K} comb(ui, k_u), wait: across different (h_v, mask)
                # subsets can be incomparable. Let's bound by sum_{(h_v,mask)} max_{k_u} comb(ui, k_u),
                # AND if ui <= 6 we can check exact max antichain if needed!
                by_vm = {}
                for h_v, mask, k_u, d_s, rhs in allowed_sigs:
                    by_vm.setdefault((h_v, mask), []).append(k_u)
                # Wait: if (h_v, mask) is a subset of (h_v', mask') and k_u <= k_u', they can't both be maximal,
                # but sum over (h_v, mask) of max_k comb(ui, k) is a valid UPPER bound (necessary condition):
                ub = sum(max(comb(ui, k) for k in ks) for ks in by_vm.values())
                if ub < li:
                    continue
                best_ui_ok = True
                valid_uis.append((ui, sorted(set((h_v, mask, k_u) for (h_v, mask, k_u, _, _) in allowed_sigs))))
            if not best_ui_ok:
                ok_tuple = False
                break
            details.append(f"w{i+1}(l={li}):ui={[x[0] for x in valid_uis]}")
        if ok_tuple:
            surv.append(((S, l1, l2, l3, m2), details))

    print(f"EVEN d^+=3: {len(raw)} raw -> {len(surv)} surviving FULL Thm 1.1++ (with |U_new| & |U(s) cap B2|)!")
    for tup, det in surv:
        print(f"  {tup}: " + " | ".join(det))

def check_odd_d2_full():
    """Check all (S, l1, l2, m2) for odd-n oriented SF Delta^+ <= 6, d^+(v)=2 (delta^+ >= 2)."""
    raw = []
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for m2 in range(10):
                max_c = sum(min(m2, 6 - l) for l in (l1, l2))
                if max_c < 2 * m2:
                    continue
                S = l1 + l2 + m2
                if S < 7:
                    continue
                raw.append((S, l1, l2, m2))

    surv = []
    for S, l1, l2, m2 in raw:
        ls = [l1, l2]
        U_max = S - 4 # by Thm 3.B at v
        ok_tuple = True
        details = []
        for i in range(2):
            li = ls[i]
            if li == 0:
                details.append("l=0")
                continue
            j = 1 - i
            valid_uis = []
            for ui in range(0, U_max + 1):
                allowed_sigs = []
                for h_v in (0, 1):
                    for h_j in (0, 1):
                        for k_u in range(0, ui + 1):
                            d_s = h_v + h_j + k_u
                            if d_s < 2 or d_s > 6:
                                continue
                            c_v = 0 if h_v == 1 else 1
                            c_wi = 1 if h_v == 0 else min(1, li - 1)
                            if h_j == 1:
                                c_wj = ls[j]
                            else:
                                c_wj = 1 if h_v == 0 else min(1, ls[j])
                            c_unew = ui - k_u
                            rhs = 2 * d_s + 3 + c_v + c_wi + c_wj + c_unew
                            if S >= rhs:
                                allowed_sigs.append((h_v, h_j, k_u, d_s, rhs))
                if not allowed_sigs:
                    continue
                max_ku = max(k_u for (_, _, k_u, _, _) in allowed_sigs)
                if max_ku * li < ui:
                    continue
                valid_uis.append((ui, sorted(set((h_v, h_j, k_u) for (h_v, h_j, k_u, _, _) in allowed_sigs))))
            if not valid_uis:
                ok_tuple = False
                break
            details.append(f"w{i+1}(l={li}):ui={[x[0] for x in valid_uis]}")
        if ok_tuple:
            surv.append(((S, l1, l2, m2), details))

    print(f"\nODD SF d^+=2: {len(raw)} raw -> {len(surv)} surviving FULL Thm 1.1++ (with |U_new| & |U(s) cap B2|)!")
    for tup, det in surv:
        print(f"  {tup}: " + " | ".join(det))

check_even_d3_full()
check_odd_d2_full()
