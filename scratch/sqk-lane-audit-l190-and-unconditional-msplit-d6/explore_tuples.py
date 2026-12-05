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

print("=== EVEN-n ORIENTED Delta^+ <= 6, d^+(v) = 3 (e=1, delta^+ >= 3) ===")
even_raw = []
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
                even_raw.append((S, l1, l2, l3, m2))

print(f"Raw tuples with S >= 11 (and 3.B + Sperner): {len(even_raw)}")

def check_even_tuple(S, l1, l2, l3, m2):
    ls = [l1, l2, l3]
    U_max = S - 6
    valid_types_per_i = []
    for i in range(3):
        if ls[i] == 0:
            valid_types_per_i.append([])
            continue
        others = [j for j in range(3) if j != i]
        vtypes = []
        for d_s in range(3, 7):
            for h_v in (0, 1):
                for mask in range(4):
                    H = [others[b] for b in range(2) if (mask >> b) & 1]
                    u_s = d_s - h_v - len(H)
                    if u_s < 0 or u_s > U_max:
                        continue
                    overlap = sum(ls[j] for j in H)
                    if h_v == 0:
                        df_min = 1 + (3 - len(H))
                    else:
                        df_min = 0
                    if S >= 2 * d_s + 5 + df_min + overlap:
                        vtypes.append((d_s, h_v, tuple(H), u_s, df_min, overlap))
        if not vtypes:
            return False, None
        valid_types_per_i.append(vtypes)
    return True, valid_types_per_i

surv_basic = []
for tup in even_raw:
    ok, vt = check_even_tuple(*tup)
    if ok:
        surv_basic.append((tup, vt))

print(f"Surviving basic Thm 1.1++ + Nuclear Leaf-Cascade: {len(surv_basic)}")
for tup, vt in surv_basic:
    summary = []
    for i in range(3):
        if tup[1 + i] == 0:
            continue
        hv0 = any(t[1] == 0 for t in vt[i])
        hv1 = any(t[1] == 1 for t in vt[i])
        max_h = max(len(t[2]) for t in vt[i])
        ds_set = sorted(set(t[0] for t in vt[i]))
        summary.append(f"w{i+1}(l={tup[1+i]}):ds={ds_set},hv0={hv0},hv1={hv1},maxH={max_h}")
    print(f"  {tup}: " + " | ".join(summary))

print("\n=== ODD-n ORIENTED SF Delta^+ <= 6, d^+(v) = 2 (e=0, delta^+ >= 2) ===")
odd_raw = []
for l1 in range(7):
    for l2 in range(l1 + 1):
        for m2 in range(10):
            max_c = sum(min(m2, 6 - l) for l in (l1, l2))
            if max_c < 2 * m2:
                continue
            S = l1 + l2 + m2
            if S < 7:
                continue
            odd_raw.append((S, l1, l2, m2))

print(f"Odd raw tuples with S >= 7: {len(odd_raw)}")
odd_surv = []
for S, l1, l2, m2 in odd_raw:
    ls = [l1, l2]
    U_max = S - 4
    ok = True
    vts = []
    for i in range(2):
        if ls[i] == 0:
            vts.append([])
            continue
        j = 1 - i
        vt = []
        for d_s in range(2, 7):
            for h_v in (0, 1):
                for h_j in (0, 1):
                    u_s = d_s - h_v - h_j
                    if u_s < 0 or u_s > U_max:
                        continue
                    overlap = ls[j] if h_j else 0
                    if h_v == 0:
                        df_min = 1 + (2 - h_j)
                    else:
                        df_min = 0
                    if S >= 2 * d_s + 3 + df_min + overlap:
                        vt.append((d_s, h_v, h_j, u_s, df_min, overlap))
        if not vt:
            ok = False
            break
        vts.append(vt)
    if ok:
        odd_surv.append(((S, l1, l2, m2), vts))

print(f"Odd surviving basic Thm 1.1++ + Nuclear Leaf-Cascade: {len(odd_surv)}")
for tup, vt in odd_surv:
    summary = []
    for i in range(2):
        if tup[1 + i] == 0: continue
        hv0 = any(t[1] == 0 for t in vt[i])
        hv1 = any(t[1] == 1 for t in vt[i])
        hj1 = any(t[2] == 1 for t in vt[i])
        ds_set = sorted(set(t[0] for t in vt[i]))
        summary.append(f"w{i+1}(l={tup[1+i]}):ds={ds_set},hv0={hv0},hv1={hv1},hj1={hj1}")
    print(f"  {tup}: " + " | ".join(summary))
