from itertools import product

def min_phi_for_config(ls, cs, m2):
    d = len(ls)
    best = -1
    for k in range(d):
        if ls[k] >= 1:
            caseA = 2 + sum(min(1, ls[i]) for i in range(d) if i != k)
            caseB = min(1, ls[k] + cs[k] - 1) + sum(min(1, ls[i]) for i in range(d) if i != k)
            best = max(best, min(caseA, caseB))
    if m2 > 0:
        for i in range(d):
            for j in range(i + 1, d):
                if cs[i] + cs[j] > m2:
                    other = sum(min(1, ls[k]) for k in range(d) if k != i and k != j)
                    caseA = 3 + other
                    b_both_out = 2
                    b_i_in = 1 + ls[i] + (cs[i] - 1)
                    b_j_in = 1 + ls[j] + (cs[j] - 1)
                    b_both_in = ls[i] + ls[j] + max(cs[i], cs[j]) - 1
                    caseB = min(b_both_out, b_i_in, b_j_in, b_both_in) + other
                    best = max(best, min(caseA, caseB))
        best = max(best, sum(min(1, l) for l in ls))
    return best

def min_U_from_packing(ls, cs, m2, e, Delta=6):
    d = len(ls)
    q_lb = []
    for i in range(d):
        if ls[i] + cs[i] == Delta:
            q_lb.append(Delta + 2 + e)
        elif ls[i] + cs[i] == Delta - 1:
            q_lb.append(2 + e)
        else:
            q_lb.append(0)
    best_U = 0
    for mask in range(1, 1 << d):
        J = [i for i in range(d) if (mask >> i) & 1]
        q_sum = sum(q_lb[i] for i in J)
        S_c = sum(cs[i] for i in J)
        if S_c == 0:
            overcount_m = 0
        else:
            min_nz = max((S_c + len(J) - 1) // len(J), max(cs[i] for i in J))
            overcount_m = S_c - min_nz
        best_U = max(best_U, q_sum - Delta * overcount_m)
    return best_U

def analyze_even_d6_d4():
    print("=== TARGET 2: Even-n Oriented Delta+<=6, delta+>=4, d+(v)=4 ===")
    total = 0
    surv_11pp = []
    surv_sharp_ucap = []
    surv_packing = []
    for l1 in range(7):
        for l2 in range(l1+1):
            for l3 in range(l2+1):
                for l4 in range(l3+1):
                    ls = (l1, l2, l3, l4)
                    max_m2 = (4*6 - sum(ls)) // 2
                    for m2 in range(max_m2 + 1):
                        S = sum(ls) + m2
                        if S < 13:
                            continue
                        for c1 in range(min(m2, 6 - l1) + 1):
                            for c2 in range(min(m2, 6 - l2) + 1):
                                if l2 == l1 and c2 > c1: continue
                                for c3 in range(min(m2, 6 - l3) + 1):
                                    if l3 == l2 and c3 > c2: continue
                                    for c4 in range(min(m2, 6 - l4) + 1):
                                        if l4 == l3 and c4 > c3: continue
                                        cs = (c1, c2, c3, c4)
                                        sc = c1 + c2 + c3 + c4
                                        if not (2*m2 <= sc <= 4*m2):
                                            continue
                                        total += 1
                                        phi = min_phi_for_config(ls, cs, m2)
                                        if S < 13 + phi:
                                            continue
                                        surv_11pp.append((S, ls, m2, cs, phi))
                                        U_max = S - 7
                                        has_6 = any(ls[i] + cs[i] == 6 for i in range(4))
                                        if not (has_6 and U_max < 9):
                                            surv_sharp_ucap.append((S, ls, m2, cs, phi))
                                        U_lb = min_U_from_packing(ls, cs, m2, e=1, Delta=6)
                                        if U_lb <= U_max:
                                            surv_packing.append((S, ls, m2, cs, phi, U_lb, U_max))
    print(f"  Total configs with S>=13: {total}")
    print(f"  Surviving refined Thm 1.1++: {len(surv_11pp)}")
    print(f"  Surviving Sharp U-Cap (l+c=6 => U>=9): {len(surv_sharp_ucap)}")
    print(f"  Surviving Disjoint S_init(w_i) Packing: {len(surv_packing)}")
    tuples_pack = sorted(set((S, ls, m2) for (S, ls, m2, cs, phi, ulb, umax) in surv_packing))
    print(f"  Distinct (S, ls, m2) tuples surviving Packing: {len(tuples_pack)}")
    for t in tuples_pack[:20]:
        print("   ", t)
    if len(tuples_pack) > 20:
        print(f"    ... ({len(tuples_pack) - 20} more)")
    m2_0 = [x for x in surv_packing if x[2] == 0]
    print(f"  m2 == 0 survivors: {len(m2_0)} -> {[(x[0], x[1], x[5], x[6]) for x in m2_0]}")

def analyze_odd_d6_d3():
    print("\n=== TARGET 3: Odd-n Oriented SF Delta+<=6, delta+>=3, d+(v)=3 ===")
    total = 0
    surv_11pp = []
    surv_sharp_ucap = []
    surv_packing = []
    for l1 in range(7):
        for l2 in range(l1+1):
            for l3 in range(l2+1):
                ls = (l1, l2, l3)
                max_m2 = (3*6 - sum(ls)) // 2
                for m2 in range(max_m2 + 1):
                    S = sum(ls) + m2
                    if S < 9:
                        continue
                    for c1 in range(min(m2, 6 - l1) + 1):
                        for c2 in range(min(m2, 6 - l2) + 1):
                            if l2 == l1 and c2 > c1: continue
                            for c3 in range(min(m2, 6 - l3) + 1):
                                if l3 == l2 and c3 > c2: continue
                                cs = (c1, c2, c3)
                                sc = c1 + c2 + c3
                                if not (2*m2 <= sc <= 3*m2):
                                    continue
                                total += 1
                                phi = min_phi_for_config(ls, cs, m2)
                                if S < 9 + phi:
                                    continue
                                surv_11pp.append((S, ls, m2, cs, phi))
                                U_max = S - 5
                                has_6 = any(ls[i] + cs[i] == 6 for i in range(3))
                                if not (has_6 and U_max < 8):
                                    surv_sharp_ucap.append((S, ls, m2, cs, phi))
                                U_lb = min_U_from_packing(ls, cs, m2, e=0, Delta=6)
                                if U_lb <= U_max:
                                    surv_packing.append((S, ls, m2, cs, phi, U_lb, U_max))
    print(f"  Total configs with S>=9: {total}")
    print(f"  Surviving refined Thm 1.1++: {len(surv_11pp)}")
    print(f"  Surviving Sharp U-Cap (l+c=6 => U>=8): {len(surv_sharp_ucap)}")
    print(f"  Surviving Disjoint S_init(w_i) Packing: {len(surv_packing)}")
    tuples_pack = sorted(set((S, ls, m2) for (S, ls, m2, cs, phi, ulb, umax) in surv_packing))
    print(f"  Distinct (S, ls, m2) tuples surviving Packing: {len(tuples_pack)}")
    for t in tuples_pack[:20]:
        print("   ", t)
    if len(tuples_pack) > 20:
        print(f"    ... ({len(tuples_pack) - 20} more)")
    m2_0 = [x for x in surv_packing if x[2] == 0]
    print(f"  m2 == 0 survivors: {len(m2_0)} -> {[(x[0], x[1], x[5], x[6]) for x in m2_0]}")

analyze_even_d6_d4()
analyze_odd_d6_d3()
