from itertools import product

def min_phi_for_config(ls, cs):
    d = len(ls)
    best = -1
    for k in range(d):
        if ls[k] >= 1:
            caseA = 2 + sum(min(1, ls[i]) for i in range(d) if i != k)
            caseB = min(1, ls[k] + cs[k] - 1) + sum(min(1, ls[i]) for i in range(d) if i != k)
            best = max(best, min(caseA, caseB))
    if sum(cs) > 0:
        best = max(best, sum(min(1, l) for l in ls))
    return best

def analyze_even_d6_d4():
    print("=== TARGET 2: Even-n Oriented Delta+<=6, delta+>=4, d+(v)=4 ===")
    total = 0
    surv_11pp = []
    surv_l195_ucap = []
    surv_sharp_ucap = []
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
                                        phi = min_phi_for_config(ls, cs)
                                        if S < 13 + phi:
                                            continue
                                        surv_11pp.append((S, ls, m2, cs, phi))
                                        U_max = S - 7
                                        has_6 = any(ls[i] + cs[i] == 6 for i in range(4))
                                        if not (has_6 and U_max < 8):
                                            surv_l195_ucap.append((S, ls, m2, cs, phi))
                                        if not (has_6 and U_max < 9):
                                            surv_sharp_ucap.append((S, ls, m2, cs, phi))
    print(f"  Total configs with S>=13: {total}")
    print(f"  Surviving Thm 1.1++: {len(surv_11pp)}")
    print(f"  Surviving L195 U-Cap (l+c=6 => U>=8): {len(surv_l195_ucap)}")
    print(f"  Surviving Sharp U-Cap (l+c=6 => U>=9): {len(surv_sharp_ucap)}")
    tuples_sharp = sorted(set((S, ls, m2) for (S, ls, m2, cs, phi) in surv_sharp_ucap))
    print(f"  Distinct (S, ls, m2) tuples surviving Sharp U-Cap: {len(tuples_sharp)}")
    for t in tuples_sharp[:30]:
        print("   ", t)
    if len(tuples_sharp) > 30:
        print(f"    ... ({len(tuples_sharp) - 30} more)")

def analyze_odd_d6_d3():
    print("\n=== TARGET 3: Odd-n Oriented SF Delta+<=6, delta+>=3, d+(v)=3 ===")
    total = 0
    surv_11pp = []
    surv_sharp_ucap = []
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
                                phi = min_phi_for_config(ls, cs)
                                if S < 9 + phi:
                                    continue
                                surv_11pp.append((S, ls, m2, cs, phi))
                                U_max = S - 5
                                has_6 = any(ls[i] + cs[i] == 6 for i in range(3))
                                if not (has_6 and U_max < 8):
                                    surv_sharp_ucap.append((S, ls, m2, cs, phi))
    print(f"  Total configs with S>=9: {total}")
    print(f"  Surviving Thm 1.1++: {len(surv_11pp)}")
    print(f"  Surviving Sharp U-Cap (l+c=6 => U>=8): {len(surv_sharp_ucap)}")
    tuples_sharp = sorted(set((S, ls, m2) for (S, ls, m2, cs, phi) in surv_sharp_ucap))
    print(f"  Distinct (S, ls, m2) tuples surviving Sharp U-Cap: {len(tuples_sharp)}")
    for t in tuples_sharp[:30]:
        print("   ", t)
    if len(tuples_sharp) > 30:
        print(f"    ... ({len(tuples_sharp) - 30} more)")

analyze_even_d6_d4()
analyze_odd_d6_d3()
