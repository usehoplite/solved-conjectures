from itertools import combinations

def min_U_super_packing(d, ls, cs, m2, e, delta_min, g_by_d, DELTA=6, allow_sink_wi=False, allow_all_sink_Swi=False):
    non_sink_base = min(k + g_by_d[k] + e for k in range(delta_min, DELTA + 1))
    qi = []
    for i in range(d):
        if allow_sink_wi and ls[i] == 0 and cs[i] == 0:
            qi.append(0)
            continue
        z_max = DELTA - (ls[i] + cs[i])
        if allow_all_sink_Swi:
            base = min(DELTA + 2 + e, non_sink_base)
        else:
            base = max(DELTA + 1 + e, non_sink_base)
        val = base - DELTA * z_max
        qi.append(val if val > 0 else 0)

    def union_lb(subset):
        if not subset:
            return 0
        s_q = sum(qi[i] for i in subset)
        if s_q == 0:
            return 0
        c_sub = sum(cs[i] for i in subset)
        if c_sub == 0 or len(subset) == 1:
            return s_q
        k = len(subset)
        max_c = max(cs[i] for i in subset)
        min_distinct = max(max_c, (c_sub + k - 1) // k)
        over = DELTA * (c_sub - min_distinct)
        return max(0, s_q - over)

    best_U = 0
    for r in range(1, d + 1):
        for sub in combinations(range(d), r):
            v_lb = union_lb(sub)
            if v_lb > best_U:
                best_U = v_lb
    return qi, best_U, union_lb

def check_level(d, e, delta_min, g_by_d, DELTA=6, allow_sink_wi=False, allow_all_sink_Swi=False, canonical_cs=True):
    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for val in range(max_val, -1, -1):
            cur.append(val)
            yield from gen_ls(idx + 1, val, cur)
            cur.pop()

    min_S_base = max(d + 2 + e, min(k + g_by_d[k] + 1 + e for k in range(delta_min, DELTA + 1)))

    total_configs = 0
    survivors = []

    for ls in gen_ls(0, DELTA, []):
        sum_l = sum(ls)
        max_sum_c = d * DELTA - sum_l
        max_m2 = max_sum_c // 2
        if sum_l + max_m2 < min_S_base:
            continue

        for m2 in range(0, max_m2 + 1):
            S = sum_l + m2
            if S < min_S_base:
                continue

            def gen_cs(idx, cur, rem_min, rem_max):
                if idx == d:
                    if rem_min <= 0 <= rem_max:
                        yield tuple(cur)
                    return
                hi = min(m2, DELTA - ls[idx])
                if canonical_cs and idx > 0 and ls[idx] == ls[idx - 1]:
                    hi = min(hi, cur[idx - 1])
                rem_cap = (d - 1 - idx) * m2
                lo = max(0, rem_min - rem_cap)
                if lo > hi:
                    return
                for val in range(lo, hi + 1):
                    cur.append(val)
                    yield from gen_cs(idx + 1, cur, rem_min - val, rem_max - val)
                    cur.pop()

            for cs in gen_cs(0, [], 2 * m2, d * m2):
                total_configs += 1
                U_max_3B = S - g_by_d[d]
                if U_max_3B < 0:
                    continue

                qi, U_min, union_lb = min_U_super_packing(
                    d, ls, cs, m2, e, delta_min, g_by_d, DELTA=DELTA,
                    allow_sink_wi=allow_sink_wi, allow_all_sink_Swi=allow_all_sink_Swi
                )
                if U_min > U_max_3B:
                    continue

                # Find maximum possible U(v) across ALL feasible assignments of a non-sink s_1
                best_U_upper = -1
                for k in range(delta_min, DELTA + 1):
                    base_k = k + g_by_d[k] + 1 + e
                    if base_k > S:
                        continue
                    for c_sv in (0, 1):
                        max_wh = min(d, k - c_sv)
                        for r_wh in range(0, max_wh + 1):
                            for W_hit in combinations(range(d), r_wh):
                                b_lo = sum(ls[i] for i in W_hit)
                                if base_k + b_lo > S:
                                    continue
                                if r_wh <= 1:
                                    b_hi = b_lo
                                else:
                                    b_hi = b_lo + min(m2, sum(cs[i] for i in W_hit) // 2)

                                W_out = [i for i in range(d) if i not in W_hit]
                                best_Q_out = 0
                                for r_sub in range(1, len(W_out) + 1):
                                    for sub in combinations(W_out, r_sub):
                                        val = union_lb(sub)
                                        if val > best_Q_out:
                                            best_Q_out = val
                                unew_wout = max(0, best_Q_out - (k - c_sv - r_wh))

                                win_choices = [()] if c_sv == 0 else [
                                    W_in for r_win in range(0, len(W_out) + 1)
                                    for W_in in combinations(W_out, r_win)
                                ]
                                for W_in in win_choices:
                                    Delta_free = (1 - c_sv) + d - r_wh - len(W_in)
                                    ub2_min = max(0, sum(ls[j] for j in W_in) - 1) if W_in else 0
                                    fixed_cost = base_k + Delta_free + ub2_min
                                    if fixed_cost + b_lo + unew_wout > S:
                                        continue
                                    # Iterate exact b in [b_lo, min(b_hi, S - fixed_cost - unew_wout)]
                                    for b in range(b_lo, min(b_hi, S - fixed_cost - unew_wout) + 1):
                                        # Upper bound on U_new from Thm 1.1++:
                                        unew_max = S - fixed_cost - b
                                        if unew_max < unew_wout:
                                            continue
                                        # Upper bound on U(v) from Full General U_new Explosion:
                                        # U_new >= U(v) - (k - c_sv - r_wh) - DELTA * b
                                        # => U(v) <= unew_max + (k - c_sv - r_wh) + DELTA * b
                                        u_upper = min(U_max_3B, unew_max + (k - c_sv - r_wh) + DELTA * b)
                                        if u_upper >= U_min:
                                            if u_upper > best_U_upper:
                                                best_U_upper = u_upper

                if best_U_upper >= U_min:
                    survivors.append((S, ls, m2, cs, U_min, best_U_upper, S - best_U_upper))

    return total_configs, survivors

def run_bootstrap(name, e, DELTA=6, allow_sink_wi=False, allow_all_sink_Swi=False):
    print(f"\n=== {name} ===")
    for d in range(1, DELTA + 1):
        g_by_d = {k: k + 2 + e for k in range(d, DELTA + 1)}
        step = 0
        while True:
            tot, surv = check_level(
                d, e=e, delta_min=d, g_by_d=g_by_d, DELTA=DELTA,
                allow_sink_wi=allow_sink_wi, allow_all_sink_Swi=allow_all_sink_Swi
            )
            if not surv:
                print(f"  d={d} (step {step}, g({d})={g_by_d[d]}): total={tot} -> 0 SURVIVORS! CLOSED")
                break
            g_new = min(x[6] for x in surv)
            print(f"  d={d} (step {step}, g({d})={g_by_d[d]}): total={tot} -> {len(surv)} surv, g_new={g_new}")
            if g_new <= g_by_d[d]:
                print(f"  d={d}: STALLED at {len(surv)} survivors (g={g_by_d[d]})")
                for s in surv[:5]:
                    print("    sample:", s)
                break
            g_by_d[d] = g_new
            step += 1

run_bootstrap("AUDIT 1: Even-n Ori Delta^+ <= 6 (Thm 2.E)", e=1, DELTA=6)
run_bootstrap("AUDIT 2: Odd-n Ori SF Delta^+ <= 6 (Thm 3.A + 3.E)", e=0, DELTA=6)
run_bootstrap("TARGET 2A: Odd-n Ori Delta^+ <= 6 WITH sink w_i (non-sink in S_init(w_i))", e=0, DELTA=6, allow_sink_wi=True, allow_all_sink_Swi=False)
run_bootstrap("TARGET 2B: Odd-n Ori Delta^+ <= 6 WITH sink w_i AND all-sink S_init(w_i)", e=0, DELTA=6, allow_sink_wi=True, allow_all_sink_Swi=True)
