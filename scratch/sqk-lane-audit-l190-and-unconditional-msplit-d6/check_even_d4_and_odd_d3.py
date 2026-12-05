from math import comb

def verify_even_d3_kill():
    total_configs = 0
    survivors = []
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for l3 in range(l2 + 1):
                for m2 in range(10):
                    ls = [l1, l2, l3]
                    S = l1 + l2 + l3 + m2
                    if S < 11:
                        continue
                    for c1 in range(min(m2, 6 - l1) + 1):
                        for c2 in range(min(m2, 6 - l2) + 1):
                            for c3 in range(min(m2, 6 - l3) + 1):
                                if c1 + c2 + c3 < 2 * m2:
                                    continue
                                cs = [c1, c2, c3]
                                total_configs += 1
                                u_min_wi = 0
                                for i in range(3):
                                    if ls[i] + cs[i] == 6:
                                        u_min_wi = max(u_min_wi, 8)
                                for U in range(u_min_wi, S - 6 + 1):
                                    all_i_ok = True
                                    for i in range(3):
                                        li = ls[i]
                                        if li == 0:
                                            continue
                                        others = [j for j in range(3) if j != i]
                                        i_ok = False
                                        for ui in range(0, U + 1):
                                            by_vm = {}
                                            max_ku = -1
                                            total_sub = 0
                                            for h_v in (0, 1):
                                                for mask in range(4):
                                                    H = [others[b] for b in range(2) if (mask >> b) & 1]
                                                    for k_u in range(0, ui + 1):
                                                        d_s = h_v + len(H) + k_u
                                                        if d_s < 3 or d_s > 6:
                                                            continue
                                                        c_v = 0 if h_v == 1 else 1
                                                        c_wi = 1 if h_v == 0 else min(1, li - 1)
                                                        c_others = 0
                                                        for j in others:
                                                            if j in H:
                                                                c_others += ls[j]
                                                            else:
                                                                c_others += 1 if h_v == 0 else min(1, ls[j])
                                                        if len(H) == 0:
                                                            c_unew = U - k_u
                                                        else:
                                                            c_unew = ui - k_u
                                                        rhs = 2 * d_s + 5 + c_v + c_wi + c_others + c_unew
                                                        if S >= rhs:
                                                            by_vm.setdefault((h_v, mask), []).append(k_u)
                                                            if k_u > max_ku:
                                                                max_ku = k_u
                                                            total_sub += comb(ui, k_u)
                                            if not by_vm:
                                                continue
                                            if total_sub < li or max_ku * li < ui:
                                                continue
                                            ub = sum(max(comb(ui, k) for k in ks) for ks in by_vm.values())
                                            if ub >= li:
                                                i_ok = True
                                                break
                                        if not i_ok:
                                            all_i_ok = False
                                            break
                                    if all_i_ok:
                                        survivors.append((S, l1, l2, l3, m2, c1, c2, c3, U))
                                        break
    print(f"EVEN d^+(v)=3: checked {total_configs} (l1,l2,l3,m2,c1,c2,c3) configs -> {len(survivors)} SURVIVORS!")
    for s in survivors[:20]:
        print("  SURVIVOR:", s)

def verify_odd_d2():
    total_configs = 0
    survivors = []
    for l1 in range(7):
        for l2 in range(l1 + 1):
            for m2 in range(10):
                ls = [l1, l2]
                S = l1 + l2 + m2
                if S < 7:
                    continue
                for c1 in range(min(m2, 6 - l1) + 1):
                    for c2 in range(min(m2, 6 - l2) + 1):
                        if c1 + c2 < 2 * m2:
                            continue
                        cs = [c1, c2]
                        total_configs += 1
                        u_min_wi = 0
                        for i in range(2):
                            if ls[i] + cs[i] == 6:
                                u_min_wi = max(u_min_wi, 7)
                        for U in range(u_min_wi, S - 4 + 1):
                            all_i_ok = True
                            for i in range(2):
                                li = ls[i]
                                if li == 0:
                                    continue
                                j = 1 - i
                                i_ok = False
                                for ui in range(0, U + 1):
                                    max_ku = -1
                                    any_ok = False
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
                                                if h_j == 0:
                                                    c_unew = U - k_u
                                                else:
                                                    c_unew = ui - k_u
                                                rhs = 2 * d_s + 3 + c_v + c_wi + c_wj + c_unew
                                                if S >= rhs:
                                                    any_ok = True
                                                    if k_u > max_ku:
                                                        max_ku = k_u
                                    if any_ok and max_ku * li >= ui:
                                        i_ok = True
                                        break
                                if not i_ok:
                                    all_i_ok = False
                                    break
                            if all_i_ok:
                                survivors.append((S, l1, l2, m2, c1, c2, U))
    print(f"\nODD SF d^+(v)=2: checked {total_configs} configs -> {len(survivors)} SURVIVORS!")
    for s in survivors:
        print("  SURVIVOR:", s)

verify_even_d3_kill()
verify_odd_d2()
