import time
from itertools import combinations

def check_level(d, e, delta_min, g_by_d, DELTA=6, allow_sink_wi=False, allow_all_sink_Swi=False, canonical_cs=True):
    non_sink_base = min(k + g_by_d[k] + e for k in range(delta_min, DELTA + 1))
    min_S_base = max(d + 2 + e, min(k + g_by_d[k] + 1 + e for k in range(delta_min, DELTA + 1)))

    # Precompute bitmasks for subsets of 0..d-1
    full_mask = (1 << d) - 1
    masks_by_pop = [[] for _ in range(d + 1)]
    for m in range(1 << d):
        masks_by_pop[m.bit_count()].append(m)
    # Precompute submasks for each mask? For d<=7, 2^7 = 128!
    # Even better: DP over masks for max_union_lb[mask] = max_{sub <= mask} union_lb(sub)!
    # That takes O(2^d * d) instead of iterating all submasks!

    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for val in range(max_val, -1, -1):
            cur.append(val)
            yield from gen_ls(idx + 1, val, cur)
            cur.pop()

    # Precompute qi table by (l, c)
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
                qi = [qi_table[ls[i]][cs[i]] for i in range(d)]

                # Quick single-vertex U_min check first!
                max_qi = max(qi)
                if max_qi > U_max_3B:
                    continue

                # Compute sum_qi, sum_c, max_c, sum_l over all masks in O(2^d)
                # Only compute full mask DP if needed (or always: 2^6=64 ops is super fast!)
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

                # SOS DP: best_sub[m] = max_{sub <= m} ulb[sub]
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

                # Now find best_U_upper across all feasible assignments of a non-sink s_1
                best_U_upper = -1
                for k, base_k in base_k_list:
                    if base_k > S:
                        continue
                    for c_sv in (0, 1):
                        max_wh = min(d, k - c_sv)
                        for r_wh in range(0, max_wh + 1):
                            for wh_mask in masks_by_pop[r_wh]:
                                b_lo = sum_lm[wh_mask]
                                if base_k + b_lo > S:
                                    continue
                                if r_wh <= 1:
                                    b_hi = b_lo
                                else:
                                    half_c = sum_c[wh_mask] >> 1
                                    b_hi = b_lo + (m2 if m2 < half_c else half_c)

                                wout_mask = full_mask ^ wh_mask
                                best_Q_out = best_sub[wout_mask]
                                rem_out = k - c_sv - r_wh
                                unew_wout = best_Q_out - rem_out
                                if unew_wout < 0:
                                    unew_wout = 0

                                if c_sv == 0:
                                    Delta_free = 1 + d - r_wh
                                    fixed_cost = base_k + Delta_free
                                    max_b = S - fixed_cost - unew_wout
                                    if max_b < b_lo:
                                        continue
                                    b_top = b_hi if b_hi < max_b else max_b
                                    # u_upper(b) = min(U_max_3B, S - fixed_cost - b + rem_out + DELTA*b)
                                    # = min(U_max_3B, S - fixed_cost + rem_out + (DELTA-1)*b)
                                    # This is INCREASING in b! So maximum is at b = b_top!!
                                    u_up = S - fixed_cost + rem_out + (DELTA - 1) * b_top
                                    if u_up > U_max_3B:
                                        u_up = U_max_3B
                                    if u_up >= U_min and u_up > best_U_upper:
                                        best_U_upper = u_up
                                else:
                                    # c_sv == 1: iterate W_in <= wout_mask
                                    # Iterate submasks of wout_mask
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
                                            if u_up >= U_min and u_up > best_U_upper:
                                                best_U_upper = u_up
                                        if sub == 0:
                                            break
                                        sub = (sub - 1) & wout_mask

                if best_U_upper >= U_min:
                    survivors.append((S, ls, m2, cs, U_min, best_U_upper, S - best_U_upper))

    return total_configs, survivors

def run_bootstrap(name, e, DELTA=6, allow_sink_wi=False, allow_all_sink_Swi=False):
    print(f"\n=== {name} ===", flush=True)
    for d in range(1, DELTA + 1):
        t0 = time.time()
        g_by_d = {k: k + 2 + e for k in range(d, DELTA + 1)}
        step = 0
        while True:
            tot, surv = check_level(
                d, e=e, delta_min=d, g_by_d=g_by_d, DELTA=DELTA,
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
                for s in surv[:5]:
                    print("    sample:", s, flush=True)
                break
            g_by_d[d] = g_new
            step += 1

# run_bootstrap("AUDIT 1: Even-n Ori Delta^+ <= 6 (Thm 2.E)", e=1, DELTA=6)
# run_bootstrap("AUDIT 2: Odd-n Ori SF Delta^+ <= 6 (Thm 3.A + 3.E)", e=0, DELTA=6)
# run_bootstrap("TARGET 2A: Odd-n Ori Delta^+ <= 6 WITH sink w_i (non-sink in S_init(w_i))", e=0, DELTA=6, allow_sink_wi=True, allow_all_sink_Swi=False)
# run_bootstrap("TARGET 2B: Odd-n Ori Delta^+ <= 6 WITH sink w_i AND all-sink S_init(w_i)", e=0, DELTA=6, allow_sink_wi=True, allow_all_sink_Swi=True)
