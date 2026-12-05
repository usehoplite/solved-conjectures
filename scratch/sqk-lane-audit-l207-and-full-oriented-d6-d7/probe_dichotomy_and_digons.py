import random, time
import sys
sys.path.insert(0, "scratch/sqk-lane-audit-l207-and-full-oriented-d6-d7")
from probe_z_and_d7 import check_level_bounded_sinks

# 1. Test odd-n oriented Delta^+<=6 with arbitrary |Z|, assuming ONLY:
#    - every non-sink x has >= 1 non-sink in S_init(x) (so allow_all_sink_Swi = False)
#    - Sink-Out-Degree Cap: every w_i with l_i+c_i >= 5 has >= 1 non-sink in L_i U C_i
print("=== 1. ODD-n ORIENTED Delta^+ <= 6: NO ALL-SINK S_init(x) DICHOTOMY ===", flush=True)
# We pass max_sinks=4 (since forced_cap uses min(max_sinks, 4)=4) and override allow_all_sink_Swi=False!
# Let's write a small wrapper by setting max_sinks = 4 for d>=3 and checking d=1..6 directly.
def check_no_allsink_Sinit(d, g_by_d, DELTA=6):
    # Same as check_level_bounded_sinks with allow_all_sink_Swi=False and forced_cap = [i : l_i+c_i >= 5]
    e = 0
    delta_min = d
    non_sink_base = min(k + g_by_d[k] + e for k in range(delta_min, DELTA + 1))
    min_S_base = max(d + 2 + e, min(k + g_by_d[k] + 1 + e for k in range(delta_min, DELTA + 1)))
    full_mask = (1 << d) - 1
    masks_by_pop = [[] for _ in range(d + 1)]
    for m in range(1 << d):
        masks_by_pop[m.bit_count()].append(m)

    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for val in range(max_val, -1, -1):
            cur.append(val)
            yield from gen_ls(idx + 1, val, cur)
            cur.pop()

    qi_table = [[0] * (DELTA + 1) for _ in range(DELTA + 1)]
    for l in range(DELTA + 1):
        for c in range(DELTA + 1 - l):
            if l == 0 and c == 0:
                qi_table[l][c] = 0
            else:
                z_max = DELTA - (l + c)
                base = max(DELTA + 1 + e, non_sink_base)
                val = base - DELTA * z_max
                qi_table[l][c] = val if val > 0 else 0

    g_d = g_by_d[d]
    base_k_list = [(k, k + g_by_d[k] + 1 + e) for k in range(delta_min, DELTA + 1)]
    total_configs = 0
    survivors = []

    for ls in gen_ls(0, DELTA, []):
        sum_l = sum(ls)
        max_m2 = (d * DELTA - sum_l) // 2
        if sum_l + max_m2 < min_S_base:
            continue
        for m2 in range(0, max_m2 + 1):
            S = sum_l + m2
            if S < min_S_base:
                continue
            U_max_3B = S - g_d
            if U_max_3B < 0:
                continue
            def gen_cs(idx, cur, rem_min, rem_max):
                if idx == d:
                    if rem_min <= 0 <= rem_max:
                        yield tuple(cur)
                    return
                hi = min(m2, DELTA - ls[idx])
                if idx > 0 and ls[idx] == ls[idx - 1]:
                    hi = min(hi, cur[idx - 1])
                lo = max(0, rem_min - (d - 1 - idx) * m2)
                if lo > hi:
                    return
                for val in range(lo, hi + 1):
                    cur.append(val)
                    yield from gen_cs(idx + 1, cur, rem_min - val, rem_max - val)
                    cur.pop()
            for cs in gen_cs(0, [], 2 * m2, d * m2):
                total_configs += 1
                qi = [qi_table[ls[i]][cs[i]] for i in range(d)]
                if max(qi) > U_max_3B:
                    continue
                sum_q = [0] * (1 << d)
                sum_c = [0] * (1 << d)
                max_c = [0] * (1 << d)
                sum_lm = [0] * (1 << d)
                ulb = [0] * (1 << d)
                for m in range(1, 1 << d):
                    lsb = m & -m
                    bit = lsb.bit_length() - 1
                    pm = m ^ lsb
                    sq = sum_q[pm] + qi[bit]
                    sc = sum_c[pm] + cs[bit]
                    mc = max(max_c[pm], cs[bit])
                    sum_q[m], sum_c[m], max_c[m] = sq, sc, mc
                    sum_lm[m] = sum_lm[pm] + ls[bit]
                    if sq == 0:
                        val = 0
                    elif sc == 0 or pm == 0:
                        val = sq
                    else:
                        pop = m.bit_count()
                        md = max(mc, (sc + pop - 1) // pop)
                        val = max(0, sq - DELTA * (sc - md))
                    ulb[m] = val
                best_sub = ulb[:]
                for i in range(d):
                    bit = 1 << i
                    for m in range(1 << d):
                        if m & bit and best_sub[m ^ bit] > best_sub[m]:
                            best_sub[m] = best_sub[m ^ bit]
                U_min = best_sub[full_mask]
                if U_min > U_max_3B:
                    continue
                best_for_parent = [-1] * d
                active_parents = [i for i in range(d) if ls[i] + cs[i] > 0]
                forced_cap = [i for i in range(d) if ls[i] + cs[i] >= 5]
                active_mask = sum(1 << i for i in active_parents)
                for k, base_k in base_k_list:
                    if base_k > S:
                        continue
                    for c_sv in (0, 1):
                        max_wh = min(d - 1, k - c_sv)
                        for r_wh in range(0, max_wh + 1):
                            for wh_mask in masks_by_pop[r_wh]:
                                wout_mask = full_mask ^ wh_mask
                                if (wout_mask & active_mask) == 0:
                                    continue
                                m2_forced = max(0, m2 - sum_c[wout_mask])
                                b_lo = sum_lm[wh_mask] + m2_forced
                                if base_k + b_lo > S:
                                    continue
                                b_hi = b_lo if r_wh <= 1 else max(b_lo, sum_lm[wh_mask] + min(m2, sum_c[wh_mask] >> 1))
                                rem_out = k - c_sv - r_wh
                                unew_wout = max(0, best_sub[wout_mask] - rem_out)
                                u_up_best_here = -1
                                if c_sv == 0:
                                    fixed_cost = base_k + (1 + d - r_wh)
                                    max_b = S - fixed_cost - unew_wout
                                    if max_b >= b_lo:
                                        b_top = min(b_hi, max_b)
                                        u_up = min(U_max_3B, S - fixed_cost + rem_out + (DELTA - 1) * b_top)
                                        if u_up >= U_min:
                                            u_up_best_here = u_up
                                else:
                                    sub = wout_mask
                                    while True:
                                        r_win = sub.bit_count()
                                        ub2_min = max(0, (sum_lm[sub] + max(max_c[sub], (sum_c[sub] + r_win - 1) // r_win) - 1)) if sub else 0
                                        fixed_cost = base_k + (d - r_wh - r_win) + ub2_min
                                        max_b = S - fixed_cost - unew_wout
                                        if max_b >= b_lo:
                                            b_top = min(b_hi, max_b)
                                            u_up = min(U_max_3B, S - fixed_cost + rem_out + (DELTA - 1) * b_top)
                                            if u_up >= U_min and u_up > u_up_best_here:
                                                u_up_best_here = u_up
                                        if sub == 0:
                                            break
                                        sub = (sub - 1) & wout_mask
                                if u_up_best_here >= U_min:
                                    for i in active_parents:
                                        if (wout_mask & (1 << i)) and u_up_best_here > best_for_parent[i]:
                                            best_for_parent[i] = u_up_best_here
                u_upper = min(best_for_parent[i] for i in forced_cap) if forced_cap else max(best_for_parent[i] for i in active_parents)
                if u_upper >= U_min:
                    survivors.append((S, ls, m2, cs, U_min, u_upper, S - u_upper))
    return total_configs, survivors

for d in range(1, 7):
    g_by_d = {k: k + 2 for k in range(d, 7)}
    step = 0
    while True:
        tot, surv = check_no_allsink_Sinit(d, g_by_d)
        if not surv:
            print(f"  d={d} (step {step}, g={g_by_d[d]}): {tot} -> 0 CLOSED!", flush=True)
            break
        g_new = min(x[6] for x in surv)
        print(f"  d={d} (step {step}, g={g_by_d[d]}): {tot} -> {len(surv)} surv, g_new={g_new}", flush=True)
        if g_new <= g_by_d[d]:
            print(f"  d={d}: STALLED at {len(surv)} surv", flush=True)
            break
        g_by_d[d] = g_new
        step += 1

# 2. Test GENERAL DIGRAPHS WITH DIGONS at even-n Delta^+ <= 6!
print("\n=== 2. GENERAL DIGRAPHS WITH DIGONS AT EVEN-n Delta^+ <= 6 ===", flush=True)
def check_digon_level(d, e, delta_min, g_by_d, DELTA=6):
    non_sink_base = min(k + g_by_d[k] + e for k in range(delta_min, DELTA + 1))
    min_S_base = max(d + 2 + e, min(k + g_by_d[k] + 1 + e for k in range(delta_min, DELTA + 1)))
    full_mask = (1 << d) - 1
    masks_by_pop = [[] for _ in range(d + 1)]
    for m in range(1 << d):
        masks_by_pop[m.bit_count()].append(m)

    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for val in range(max_val, -1, -1):
            cur.append(val)
            yield from gen_ls(idx + 1, val, cur)
            cur.pop()

    qi_table = [[0] * (DELTA + 1) for _ in range(DELTA + 1)]
    for l in range(DELTA + 1):
        for c in range(DELTA + 1 - l):
            z_max = DELTA - (l + c)
            base = max(DELTA + 1 + e, non_sink_base)
            qi_table[l][c] = max(0, base - DELTA * z_max)

    g_d = g_by_d[d]
    base_k_list = [(k, k + g_by_d[k] + 1 + e) for k in range(delta_min, DELTA + 1)]
    total_configs = 0
    survivors = []

    for ls in gen_ls(0, DELTA, []):
        sum_l = sum(ls)
        max_m2 = (d * DELTA - sum_l) // 2
        if sum_l + max_m2 < min_S_base:
            continue
        for m2 in range(0, max_m2 + 1):
            S = sum_l + m2
            if S < min_S_base:
                continue
            U_max_3B = S - g_d
            if U_max_3B < 0:
                continue
            def gen_cs(idx, cur, rem_min, rem_max):
                if idx == d:
                    if rem_min <= 0 <= rem_max:
                        yield tuple(cur)
                    return
                hi = min(m2, DELTA - ls[idx])
                if idx > 0 and ls[idx] == ls[idx - 1]:
                    hi = min(hi, cur[idx - 1])
                lo = max(0, rem_min - (d - 1 - idx) * m2)
                if lo > hi:
                    return
                for val in range(lo, hi + 1):
                    cur.append(val)
                    yield from gen_cs(idx + 1, cur, rem_min - val, rem_max - val)
                    cur.pop()
            for cs in gen_cs(0, [], 2 * m2, d * m2):
                total_configs += 1
                qi = [qi_table[ls[i]][cs[i]] for i in range(d)]
                if max(qi) > U_max_3B:
                    continue
                sum_q = [0] * (1 << d)
                sum_c = [0] * (1 << d)
                max_c = [0] * (1 << d)
                sum_lm = [0] * (1 << d)
                ulb = [0] * (1 << d)
                for m in range(1, 1 << d):
                    lsb = m & -m
                    bit = lsb.bit_length() - 1
                    pm = m ^ lsb
                    sq = sum_q[pm] + qi[bit]
                    sc = sum_c[pm] + cs[bit]
                    mc = max(max_c[pm], cs[bit])
                    sum_q[m], sum_c[m], max_c[m] = sq, sc, mc
                    sum_lm[m] = sum_lm[pm] + ls[bit]
                    if sq == 0:
                        val = 0
                    elif sc == 0 or pm == 0:
                        val = sq
                    else:
                        pop = m.bit_count()
                        md = max(mc, (sc + pop - 1) // pop)
                        val = max(0, sq - DELTA * (sc - md))
                    ulb[m] = val
                best_sub = ulb[:]
                for i in range(d):
                    bit = 1 << i
                    for m in range(1 << d):
                        if m & bit and best_sub[m ^ bit] > best_sub[m]:
                            best_sub[m] = best_sub[m ^ bit]
                U_min = best_sub[full_mask]
                if U_min > U_max_3B:
                    continue

                # WITH DIGONS: s_1 can have digon with its parents, so W_hit can be ANY subset of 0..d-1
                # of size <= min(d, k - c_sv), and b_lo loses at most 1 (if s_1 itself is in L_i for i in W_hit or M_2)!
                best_U_upper = -1
                for k, base_k in base_k_list:
                    if base_k > S:
                        continue
                    for c_sv in (0, 1):
                        max_wh = min(d, k - c_sv)
                        for r_wh in range(0, max_wh + 1):
                            for wh_mask in masks_by_pop[r_wh]:
                                wout_mask = full_mask ^ wh_mask
                                m2_forced = max(0, m2 - sum_c[wout_mask])
                                b_lo = max(0, sum_lm[wh_mask] + m2_forced - 1)
                                if base_k + b_lo > S:
                                    continue
                                b_hi = sum_lm[wh_mask] if r_wh <= 1 else sum_lm[wh_mask] + min(m2, sum_c[wh_mask] >> 1)
                                rem_out = k - c_sv - r_wh
                                unew_wout = max(0, best_sub[wout_mask] - rem_out)
                                if c_sv == 0:
                                    fixed_cost = base_k + (1 + d - r_wh)
                                    max_b = S - fixed_cost - unew_wout
                                    if max_b >= b_lo:
                                        b_top = min(b_hi, max_b)
                                        u_up = min(U_max_3B, S - fixed_cost + rem_out + (DELTA - 1) * b_top)
                                        if u_up >= U_min and u_up > best_U_upper:
                                            best_U_upper = u_up
                                else:
                                    sub = wout_mask
                                    while True:
                                        r_win = sub.bit_count()
                                        ub2_min = max(0, (sum_lm[sub] + max(max_c[sub], (sum_c[sub] + r_win - 1) // r_win) - 1)) if sub else 0
                                        fixed_cost = base_k + (d - r_wh - r_win) + ub2_min
                                        max_b = S - fixed_cost - unew_wout
                                        if max_b >= b_lo:
                                            b_top = min(b_hi, max_b)
                                            u_up = min(U_max_3B, S - fixed_cost + rem_out + (DELTA - 1) * b_top)
                                            if u_up >= U_min and u_up > best_U_upper:
                                                best_U_upper = u_up
                                        if sub == 0:
                                            break
                                        sub = (sub - 1) & wout_mask
                if best_U_upper >= U_min:
                    survivors.append((S, ls, m2, cs, U_min, best_U_upper, S - best_U_upper))
    return total_configs, survivors

for d in range(1, 7):
    g_by_d = {k: k + 3 for k in range(d, 7)}
    step = 0
    while True:
        tot, surv = check_digon_level(d, e=1, delta_min=d, g_by_d=g_by_d, DELTA=6)
        if not surv:
            print(f"  d={d} (step {step}, g={g_by_d[d]}): {tot} -> 0 CLOSED!", flush=True)
            break
        g_new = min(x[6] for x in surv)
        print(f"  d={d} (step {step}, g={g_by_d[d]}): {tot} -> {len(surv)} surv, g_new={g_new}", flush=True)
        if g_new <= g_by_d[d]:
            print(f"  d={d}: STALLED at {len(surv)} surv (sample: {surv[0]})", flush=True)
            break
        g_by_d[d] = g_new
        step += 1
