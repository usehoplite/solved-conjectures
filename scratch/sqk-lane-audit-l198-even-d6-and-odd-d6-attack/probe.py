DELTA = 6


def min_U_super_packing(d, e, delta_min, ls, m2, cs, dmax_m2=DELTA, g_at_delta=None):
    if g_at_delta is None:
        base_S = 2 * delta_min + 3 + 2 * e
    else:
        base_S = min(delta_min + g_at_delta + 1 + e, 2 * (delta_min + 1) + 3 + 2 * e)
    base_Q = base_S - 1

    qs = [max(0, base_Q - (DELTA - (ls[i] + cs[i])) * DELTA) for i in range(d)]
    best = max(qs) if qs else 0

    for mask in range(1, 1 << d):
        k = mask.bit_count()
        if k < 2:
            continue
        sum_q = 0
        sum_c = 0
        max_c = 0
        for i in range(d):
            if (mask >> i) & 1:
                sum_q += qs[i]
                sum_c += cs[i]
                if cs[i] > max_c:
                    max_c = cs[i]
        if sum_q <= best:
            continue
        if k >= d - 1:
            m_I_min = m2
        else:
            m_I_min = max(max_c, (sum_c + k - 1) // k if sum_c > 0 else 0)
        overcount = dmax_m2 * max(0, sum_c - m_I_min)
        val = sum_q - overcount
        if val > best:
            best = val
    return best, qs


def check_s1_feasible(d, e, delta_min, S, ls, m2, cs, U_min, qs, g_at_delta=None):
    best_U_max = -1
    any_feas = False
    forced_ds1 = set()
    forced_csv = set()
    forced_whit_empty = True

    for d_s1 in range(delta_min, DELTA + 1):
        g_s1 = g_at_delta if (d_s1 == delta_min and g_at_delta is not None) else (d_s1 + 2 + e)
        base_11 = d_s1 + g_s1 + 1 + e
        for c_sv in (0, 1):
            if c_sv > d_s1:
                continue
            max_whit = min(d, d_s1 - c_sv)
            for whit_mask in range(1 << d):
                w_hit = whit_mask.bit_count()
                if w_hit > max_whit:
                    continue
                sum_l_hit = 0
                sum_c_hit = 0
                for i in range(d):
                    if (whit_mask >> i) & 1:
                        sum_l_hit += ls[i]
                        sum_c_hit += cs[i]
                b_max = sum_l_hit + min(m2, sum_c_hit // 2)
                b_max = min(b_max, S - 1)

                if c_sv == 0:
                    delta_free = 1 + d - w_hit
                    b_lim = min(b_max, S - base_11 - delta_free)
                    if b_lim >= 0:
                        u_hi = S - base_11 - delta_free + (d_s1 - w_hit) + (DELTA - 1) * b_lim
                        if u_hi >= U_min:
                            any_feas = True
                            if u_hi > best_U_max:
                                best_U_max = u_hi
                            forced_ds1.add(d_s1)
                            forced_csv.add(0)
                            if w_hit > 0:
                                forced_whit_empty = False
                else:
                    rem_mask = ((1 << d) - 1) ^ whit_mask
                    sub = rem_mask
                    while True:
                        w_in = sub.bit_count()
                        delta_free = d - w_hit - w_in
                        if w_in == 0:
                            min_both_plus_us1 = 0
                        else:
                            sl = 0
                            mc = 0
                            for i in range(d):
                                if (sub >> i) & 1:
                                    sl += ls[i]
                                    if cs[i] > mc:
                                        mc = cs[i]
                            min_both_plus_us1 = max(0, sl + mc - 1)
                        for b in range(0, b_max + 1):
                            fixed = base_11 + delta_free + max(b, min_both_plus_us1)
                            if fixed <= S:
                                u_hi = S - fixed + (d_s1 - 1 - w_hit) + DELTA * b
                                if u_hi >= U_min:
                                    any_feas = True
                                    if u_hi > best_U_max:
                                        best_U_max = u_hi
                                    forced_ds1.add(d_s1)
                                    forced_csv.add(1)
                                    if w_hit > 0:
                                        forced_whit_empty = False
                        if sub == 0:
                            break
                        sub = (sub - 1) & rem_mask
    return any_feas, best_U_max, forced_ds1, forced_csv, forced_whit_empty


def enumerate_level(d, e, delta_min, g_at_delta=None, verbose=True):
    min_S = 2 * delta_min + 3 + 2 * e
    if g_at_delta is not None:
        min_S = min(delta_min + g_at_delta + 1 + e, 2 * (delta_min + 1) + 3 + 2 * e)

    total = 0
    survivors = []

    def gen_ls(idx, max_val, cur_ls):
        if idx == d:
            sum_l = sum(cur_ls)
            max_rem = d * DELTA - sum_l
            max_m2 = max_rem // 2
            if sum_l + max_m2 < min_S:
                return
            for m2 in range(max(0, min_S - sum_l), max_m2 + 1):
                S = sum_l + m2
                caps = [min(m2, DELTA - cur_ls[i]) for i in range(d)]
                suf_caps = [0] * (d + 1)
                for i in range(d - 1, -1, -1):
                    suf_caps[i] = suf_caps[i + 1] + caps[i]
                if suf_caps[0] < 2 * m2:
                    continue

                def gen_cs(ci, cur_sum, cur_cs):
                    nonlocal total
                    if ci == d:
                        if cur_sum < 2 * m2:
                            return
                        total += 1
                        U_min, qs = min_U_super_packing(
                            d, e, delta_min, cur_ls, m2, cur_cs, g_at_delta=g_at_delta
                        )
                        if S < d + 2 + e + U_min:
                            return
                        feas, U_max, f_ds1, f_csv, f_whit = check_s1_feasible(
                            d, e, delta_min, S, cur_ls, m2, cur_cs, U_min, qs, g_at_delta=g_at_delta
                        )
                        if feas:
                            survivors.append(
                                (S, tuple(cur_ls), m2, tuple(cur_cs), U_min, U_max, f_ds1, f_csv, f_whit)
                            )
                        return
                    hi = caps[ci]
                    if ci > 0 and cur_ls[ci] == cur_ls[ci - 1]:
                        hi = min(hi, cur_cs[ci - 1])
                    lo = max(0, 2 * m2 - cur_sum - suf_caps[ci + 1])
                    for c in range(lo, hi + 1):
                        cur_cs.append(c)
                        gen_cs(ci + 1, cur_sum + c, cur_cs)
                        cur_cs.pop()

                gen_cs(0, 0, [])
            return
        for val in range(max_val, -1, -1):
            cur_ls.append(val)
            gen_ls(idx + 1, val, cur_ls)
            cur_ls.pop()

    gen_ls(0, DELTA, [])
    if verbose:
        print(f"d={d}, e={e}, delta={delta_min}, g={g_at_delta}: total={total}, survivors={len(survivors)}")
    return total, survivors


if __name__ == "__main__":
    print("--- EVEN-n CHECK (Theorem 2.B & 2.E) ---")
    for d in (3, 4, 5, 6):
        enumerate_level(d, 1, d)

    print("\n--- ODD-n SF CHECK (d=2, 3, 4, 5, 6) ---")
    for d in (2, 3, 4, 5, 6):
        g = d + 2
        for it in range(5):
            tot, surv = enumerate_level(d, 0, d, g_at_delta=g)
            if not surv:
                print(f"  => d={d} CLOSED TO 0 at g={g}!")
                break
            new_g = min(s[0] - s[5] for s in surv)
            print(
                f"  iter {it}: min(S - U_max) = {new_g} (was g={g}), "
                f"sample={[(s[0], s[1], s[2], s[3], s[4], s[5]) for s in surv[:5]]}"
            )
            if new_g <= g:
                break
            g = new_g
