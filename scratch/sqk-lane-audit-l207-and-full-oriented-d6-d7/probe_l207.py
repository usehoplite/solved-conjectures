import time
from itertools import combinations

def check_level_exact(d, e, delta_min, g_by_d, DELTA=6, require_all_parents=True, allow_sink_wi=False, allow_all_sink_Swi=False):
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
            if allow_sink_wi and l == 0 and c == 0:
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

                # Compute best_U_upper[i] = max U_upper over all feasible assignments with i not in W_hit!
                # Note: an assignment with wh_mask is valid for parent i iff (wh_mask & (1<<i)) == 0.
                # Every s_1 has at least one parent i with ls[i]+cs[i] > 0, so r_wh <= d - 1 always!
                best_for_parent = [-1] * d
                active_parents = [i for i in range(d) if ls[i] + cs[i] > 0]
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
                                # Must leave at least one active parent in wout_mask
                                if (wout_mask & active_mask) == 0:
                                    continue
                                # Exact forced b_lo including multi-parent vertices with no parent in wout_mask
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

                if require_all_parents:
                    # Every active parent i has a non-sink s_1 in L_i U C_i => U(v) <= min_i best_for_parent[i]
                    u_upper = min(best_for_parent[i] for i in active_parents)
                else:
                    # At least one active parent has a non-sink s_1
                    u_upper = max(best_for_parent[i] for i in active_parents)

                if u_upper >= U_min:
                    survivors.append((S, ls, m2, cs, U_min, u_upper, S - u_upper))

    return total_configs, survivors

def run_bootstrap(name, e, DELTA=6, require_all_parents=True, allow_sink_wi=False, allow_all_sink_Swi=False):
    print(f"\n=== {name} ===", flush=True)
    for d in range(1, DELTA + 1):
        t0 = time.time()
        g_by_d = {k: k + 2 + e for k in range(d, DELTA + 1)}
        step = 0
        while True:
            tot, surv = check_level_exact(
                d, e=e, delta_min=d, g_by_d=g_by_d, DELTA=DELTA,
                require_all_parents=require_all_parents,
                allow_sink_wi=allow_sink_wi, allow_all_sink_Swi=allow_all_sink_Swi
            )
            dt = time.time() - t0
            if not surv:
                print(f"  d={d} (step {step}, g({d})={g_by_d[d]}): total={tot} -> 0 SURVIVORS! CLOSED ({dt:.2f}s)", flush=True)
                break
            g_new = min(x[6] for x in surv)
            print(f"  d={d} (step {step}, g({d})={g_by_d[d]}): total={tot} -> {len(surv)} surv, g_new={g_new} ({dt:.2f}s)", flush=True)
            if g_new <= g_by_d[d]:
                print(f"  d={d}: STALLED at {len(surv)} survivors (g={g_by_d[d]})", flush=True)
                break
            g_by_d[d] = g_new
            step += 1

# run_bootstrap("AUDIT 2: Odd-n Ori SF Delta^+ <= 6 (Thm 3.A + 3.E)", e=0, DELTA=6, require_all_parents=True)
# run_bootstrap("TARGET 3A: Even-n Ori Delta^+ <= 7", e=1, DELTA=7, require_all_parents=True)
