from itertools import product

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

def config_survives_for_s1(S, ls, cs, m2, U_lb, e, delta_min, s1_type, s1_in_set):
    d = len(ls)
    for c_sv in (0, 1):
        choices = []
        for i in range(d):
            st = ['free']
            if i not in s1_in_set:
                st.append('hit')
            if c_sv == 1:
                st.append('in')
            choices.append(st)
        for assign in product(*choices):
            W_free = [i for i in range(d) if assign[i] == 'free']
            W_hit = [i for i in range(d) if assign[i] == 'hit']
            W_in = [i for i in range(d) if assign[i] == 'in']
            K_lb = sum(ls[i] for i in W_hit)
            U_s1_B2_lb = 0
            max_M_contrib = 0
            for i in W_in:
                if s1_type == 'leaf' and i in s1_in_set:
                    U_s1_B2_lb += ls[i] - 1
                    max_M_contrib = max(max_M_contrib, cs[i])
                elif s1_type == 'multi' and i in s1_in_set:
                    U_s1_B2_lb += ls[i]
                    max_M_contrib = max(max_M_contrib, cs[i] - 1)
                else:
                    U_s1_B2_lb += ls[i]
                    max_M_contrib = max(max_M_contrib, cs[i])
            U_s1_B2_lb += max_M_contrib

            Delta_free = len(W_free) + (1 - c_sv)
            rhs_pure = 2 * delta_min + 3 + 2 * e + Delta_free + K_lb + U_s1_B2_lb
            if S < rhs_pure:
                continue
            if len(W_hit) == 0:
                U_max_expl = S - (delta_min + 4 + 2 * e + len(W_free) + U_s1_B2_lb)
                if U_lb > U_max_expl:
                    continue
            if U_lb > S - (d + 2 + e):
                continue
            return True
    return False

def config_survives_all_s1(S, ls, cs, m2, U_lb, e, delta_min):
    d = len(ls)
    for k in range(d):
        if ls[k] >= 1:
            if not config_survives_for_s1(S, ls, cs, m2, U_lb, e, delta_min, 'leaf', {k}):
                return False
    if m2 > 0:
        for i in range(d):
            for j in range(i + 1, d):
                if cs[i] + cs[j] > m2:
                    if not config_survives_for_s1(S, ls, cs, m2, U_lb, e, delta_min, 'multi', {i, j}):
                        return False
    return True

def run_analysis(name, d, e, delta_min, Delta=6):
    print(f"=== {name} (d={d}, e={e}, delta>={delta_min}, Delta<={Delta}) ===")
    total = 0
    surv = []
    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for v in range(max_val + 1):
            yield from gen_ls(idx + 1, v, cur + [v])

    min_S = 2 * delta_min + 3 + 2 * e
    for ls in gen_ls(0, Delta, []):
        max_m2 = (d * Delta - sum(ls)) // 2
        for m2 in range(max_m2 + 1):
            S = sum(ls) + m2
            if S < min_S:
                continue
            def gen_cs(idx, cur):
                if idx == d:
                    sc = sum(cur)
                    if 2 * m2 <= sc <= d * m2:
                        yield tuple(cur)
                    return
                hi = min(m2, Delta - ls[idx])
                if idx > 0 and ls[idx] == ls[idx - 1]:
                    hi = min(hi, cur[-1])
                for v in range(hi + 1):
                    yield from gen_cs(idx + 1, cur + [v])
            for cs in gen_cs(0, []):
                total += 1
                U_lb = min_U_from_packing(ls, cs, m2, e, Delta)
                if U_lb > S - (d + 2 + e):
                    continue
                if config_survives_all_s1(S, ls, cs, m2, U_lb, e, delta_min):
                    surv.append((S, ls, m2, cs, U_lb))
    print(f"  Total configs with S>={min_S}: {total}")
    print(f"  Surviving configs: {len(surv)}")
    tuples = sorted(set((S, ls, m2) for (S, ls, m2, cs, U_lb) in surv))
    print(f"  Distinct (S, ls, m2) tuples: {len(tuples)}")
    for t in tuples[:25]:
        print("   ", t)
    if len(tuples) > 25:
        print(f"    ... ({len(tuples) - 25} more)")
    m2_0 = [x for x in surv if x[2] == 0]
    print(f"  m2 == 0 survivors: {len(m2_0)} -> {[(x[0], x[1], x[4]) for x in m2_0]}")

run_analysis("Even-n Ori Delta+<=6, d+(v)=4", d=4, e=1, delta_min=4)
run_analysis("Odd-n Ori SF Delta+<=6, d+(v)=3", d=3, e=0, delta_min=3)
