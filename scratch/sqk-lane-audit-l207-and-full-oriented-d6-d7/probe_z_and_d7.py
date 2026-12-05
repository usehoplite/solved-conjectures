import time
import sys
sys.path.insert(0, "scratch/sqk-lane-audit-l207-and-full-oriented-d6-d7")
from probe_l207 import check_level_exact

def check_level_bounded_sinks(d, e, delta_min, g_by_d, max_sinks, DELTA=6):
    """
    Exact check for odd-order oriented Delta^+ <= 6 with AT MOST max_sinks sinks (|Z| <= max_sinks).
    - If max_sinks < min_{k>=delta_min} (k + 2) = delta_min + 2, then EVERY non-sink x has
      |S_init(x)| >= delta_min + 2 > max_sinks, so S_init(x) ALWAYS contains at least one non-sink!
      Hence allow_all_sink_Swi = False!
    - Furthermore, for any parent i with ls[i] + cs[i] > max_sinks, L_i U C_i MUST contain at least
      one non-sink s_1, so i not in W_hit MUST be feasible for that parent i!
    - For parents i with ls[i] + cs[i] <= max_sinks, L_i U C_i could consist entirely of sinks, so we
      do NOT require feasibility for those parents; we only require:
        (a) feasibility for EVERY parent i with ls[i] + cs[i] > max_sinks, AND
        (b) at least ONE active parent overall is feasible (since S > max_sinks => at least one non-sink in S_init(v)).
    - Also w_i with ls[i] == 0 and cs[i] == 0 may be a sink (qi = 0 anyway).
    """
    allow_all_sink_Swi = (max_sinks >= delta_min + 2)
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
                if allow_all_sink_Swi:
                    base = min(DELTA + 2 + e, non_sink_base)
                else:
                    base = max(DELTA + 1 + e, non_sink_base)
                val = base - DELTA * z_max
                qi_table[l][c] = val if val > 0 else 0

    g_d = g_by_d[d]
    base_k_list = [(k, k + g_by_d[k] + 1 + e) for k in range(delta_min, DELTA + 1)]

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
                    mc = max_c[pm]
                    if cs[bit] > mc:
                        mc = cs[bit]
                    sum_q[m] = sq
                    sum_c[m] = sc
                    max_c[m] = mc
                    sum_lm[m] = sum_lm[pm] + ls[bit]
                    if sq == 0:
                        val = 0
                    elif sc == 0 or pm == 0:
                        val = sq
                    else:
                        pop = m.bit_count()
                        md = (sc + pop - 1) // pop
                        if mc > md:
                            md = mc
                        val = sq - DELTA * (sc - md)
                        if val < 0:
                            val = 0
                    ulb[m] = val

                best_sub = ulb[:]
                for i in range(d):
                    bit = 1 << i
                    for m in range(1 << d):
                        if m & bit:
                            v = best_sub[m ^ bit]
                            if v > best_sub[m]:
                                best_sub[m] = v

                U_min = best_sub[full_mask]
                if U_min > U_max_3B:
                    continue

                best_for_parent = [-1] * d
                active_parents = [i for i in range(d) if ls[i] + cs[i] > 0]
                forced_parents = [i for i in range(d) if ls[i] + cs[i] > max_sinks]
                active_mask = 0
                for i in active_parents:
                    active_mask |= (1 << i)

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
                                m2_forced = m2 - sum_c[wout_mask]
                                if m2_forced < 0:
                                    m2_forced = 0
                                b_lo = sum_lm[wh_mask] + m2_forced
                                if base_k + b_lo > S:
                                    continue
                                if r_wh <= 1:
                                    b_hi = b_lo
                                else:
                                    half_c = sum_c[wh_mask] >> 1
                                    b_hi = sum_lm[wh_mask] + (m2 if m2 < half_c else half_c)
                                    if b_hi < b_lo:
                                        b_hi = b_lo

                                best_Q_out = best_sub[wout_mask]
                                rem_out = k - c_sv - r_wh
                                unew_wout = best_Q_out - rem_out
                                if unew_wout < 0:
                                    unew_wout = 0

                                u_up_best_here = -1
                                if c_sv == 0:
                                    Delta_free = 1 + d - r_wh
                                    fixed_cost = base_k + Delta_free
                                    max_b = S - fixed_cost - unew_wout
                                    if max_b >= b_lo:
                                        b_top = b_hi if b_hi < max_b else max_b
                                        u_up = S - fixed_cost + rem_out + (DELTA - 1) * b_top
                                        if u_up > U_max_3B:
                                            u_up = U_max_3B
                                        if u_up >= U_min:
                                            u_up_best_here = u_up
                                else:
                                    sub = wout_mask
                                    while True:
                                        r_win = sub.bit_count()
                                        Delta_free = d - r_wh - r_win
                                        ub2_min = (sum_lm[sub] + max(max_c[sub], (sum_c[sub] + r_win - 1) // r_win) - 1) if sub else 0
                                        if ub2_min < 0:
                                            ub2_min = 0
                                        fixed_cost = base_k + Delta_free + ub2_min
                                        max_b = S - fixed_cost - unew_wout
                                        if max_b >= b_lo:
                                            b_top = b_hi if b_hi < max_b else max_b
                                            u_up = S - fixed_cost + rem_out + (DELTA - 1) * b_top
                                            if u_up > U_max_3B:
                                                u_up = U_max_3B
                                            if u_up >= U_min and u_up > u_up_best_here:
                                                u_up_best_here = u_up
                                        if sub == 0:
                                            break
                                        sub = (sub - 1) & wout_mask

                                if u_up_best_here >= U_min:
                                    for i in active_parents:
                                        if wout_mask & (1 << i):
                                            if u_up_best_here > best_for_parent[i]:
                                                best_for_parent[i] = u_up_best_here

                # Also: for any parent i with ls[i]+cs[i] > 4, by Sink-Out-Degree Cap (k_i <= 4),
                # L_i U C_i MUST contain a non-sink regardless of max_sinks!
                forced_cap = [i for i in range(d) if ls[i] + cs[i] > min(max_sinks, 4)]
                if forced_cap:
                    u_upper = min(best_for_parent[i] for i in forced_cap)
                else:
                    u_upper = max(best_for_parent[i] for i in active_parents)

                if u_upper >= U_min:
                    survivors.append((S, ls, m2, cs, U_min, u_upper, S - u_upper))

    return total_configs, survivors

print("=== 1. BOUNDED-SINK CLOSURE ON ODD-n ORIENTED Delta^+ <= 6 ===", flush=True)
for max_z in (1, 2, 3, 4):
    print(f"\n--- |Z| <= {max_z} ---", flush=True)
    all_closed = True
    for d in range(1, 7):
        if max_z >= d + 2:
            print(f"  d={d}: SKIP (|Z|={max_z} >= d+2={d+2}, all-sink S_init(v) not excluded)", flush=True)
            all_closed = False
            continue
        g_by_d = {k: k + 2 for k in range(d, 7)}
        step = 0
        while True:
            tot, surv = check_level_bounded_sinks(d, e=0, delta_min=d, g_by_d=g_by_d, max_sinks=max_z, DELTA=6)
            if not surv:
                print(f"  d={d} (step {step}, g={g_by_d[d]}): {tot} -> 0 CLOSED!", flush=True)
                break
            g_new = min(x[6] for x in surv)
            print(f"  d={d} (step {step}, g={g_by_d[d]}): {tot} -> {len(surv)} surv, g_new={g_new}", flush=True)
            if g_new <= g_by_d[d]:
                print(f"  d={d}: STALLED at {len(surv)} surv", flush=True)
                all_closed = False
                break
            g_by_d[d] = g_new
            step += 1
    print(f"  => |Z| <= {max_z} ALL 6 LEVELS CLOSED: {all_closed}", flush=True)

print("\n=== 2. INSPECTING THE 4 SURVIVORS AT d=4 FOR EVEN-n ORIENTED Delta^+ <= 7 ===", flush=True)
g_by_d = {4: 15, 5: 8, 6: 9, 7: 10}
tot, surv = check_level_exact(4, e=1, delta_min=4, g_by_d=g_by_d, DELTA=7, require_all_parents=True)
print(f"d=4, DELTA=7, g(4)=15: {tot} -> {len(surv)} surv")
for s in surv:
    print(" ", s)
