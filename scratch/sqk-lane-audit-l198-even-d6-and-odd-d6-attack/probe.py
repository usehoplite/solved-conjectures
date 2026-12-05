DELTA = 6


def min_union_Q_subset(d, mask_allowed, qs, m2, cs, dmax_m2=DELTA):
    """Lower bound on |union_{i in mask_allowed} (Q_i cap U(v))| via Multi-Parent Packing Overcount."""
    best = 0
    sub = mask_allowed
    while sub:
        k = sub.bit_count()
        if k == 1:
            i = (sub & -sub).bit_length() - 1
            if qs[i] > best:
                best = qs[i]
        else:
            sum_q = 0
            sum_c = 0
            max_c = 0
            t = sub
            while t:
                lsb = t & -t
                i = lsb.bit_length() - 1
                sum_q += qs[i]
                sum_c += cs[i]
                if cs[i] > max_c:
                    max_c = cs[i]
                t ^= lsb
            if sum_q > best:
                if k >= d - 1:
                    m_I_min = m2
                else:
                    m_I_min = max(max_c, (sum_c + k - 1) // k if sum_c > 0 else 0)
                val = sum_q - dmax_m2 * max(0, sum_c - m_I_min)
                if val > best:
                    best = val
        sub = (sub - 1) & mask_allowed
    return best


def min_U_super_packing(d, e, delta_min, ls, m2, cs, dmax_m2=DELTA, g_at_delta=None):
    if g_at_delta is None:
        base_S = 2 * delta_min + 3 + 2 * e
    else:
        base_S = min(delta_min + g_at_delta + 1 + e, 2 * (delta_min + 1) + 3 + 2 * e)
    base_Q = base_S - 1

    qs = [max(0, base_Q - (DELTA - (ls[i] + cs[i])) * DELTA) for i in range(d)]
    best = min_union_Q_subset(d, (1 << d) - 1, qs, m2, cs, dmax_m2=dmax_m2)
    return best, qs


def check_config_feasible(d, e, delta_min, S, ls, m2, cs, U_min, qs, g_at_delta=None):
    """
    For EVERY parent i with ls[i] + cs[i] > 0, there exists s1 in L_i U C_i,
    which MUST have i not in W_hit (since w_i -> s1 and D is oriented).
    For each such s1, we check if there exists ANY feasible (d_s1, c_sv, whit_mask, win_mask)
    satisfying Theorem 1.1++ with W_out U_new explosion!
    Also computes the upper bound U_max on |U(v)| across all feasible assignments when W_hit=empty.
    """
    full_mask = (1 << d) - 1
    # Precompute U_out_min[whit_mask] = min_union_Q_subset(full_mask ^ whit_mask)
    # and feasible_by_parent[i]
    u_out_cache = {}
    parent_ok = [ls[i] + cs[i] == 0 for i in range(d)]
    parent_U_max = [-1] * d
    all_ds1 = set()
    all_csv = set()
    all_whit_empty = True

    # Actually, for each whit_mask, determine if it is feasible for ANY s1 with W_hit = whit_mask.
    # Then it can serve every parent i not in whit_mask!
    for d_s1 in range(delta_min, DELTA + 1):
        g_s1 = g_at_delta if (d_s1 == delta_min and g_at_delta is not None) else (d_s1 + 2 + e)
        base_11 = d_s1 + g_s1 + 1 + e
        for c_sv in (0, 1):
            if c_sv > d_s1:
                continue
            max_whit = min(d, d_s1 - c_sv)
            for whit_mask in range(full_mask):  # whit_mask != full_mask since at least one parent not in W_hit
                w_hit = whit_mask.bit_count()
                if w_hit > max_whit:
                    continue
                w_out_mask = full_mask ^ whit_mask
                if w_out_mask not in u_out_cache:
                    u_out_cache[w_out_mask] = min_union_Q_subset(d, w_out_mask, qs, m2, cs)
                u_out_min = u_out_cache[w_out_mask]
                u_new_min = max(0, u_out_min - (d_s1 - c_sv - w_hit))

                if c_sv == 0:
                    delta_free = 1 + d - w_hit
                    # Theorem 1.1++: S >= base_11 + delta_free + b + U_new
                    # Here b >= 0 and U_new >= u_new_min
                    if base_11 + delta_free + u_new_min <= S:
                        # Also compute upper bound on U(v) if w_hit == 0 (so S_both == 0):
                        # U_new >= U(v) - d_s1 => U(v) <= S - base_11 - delta_free + d_s1
                        if w_hit == 0:
                            u_hi = S - base_11 - delta_free + d_s1
                        else:
                            # With w_hit > 0, S_both can be up to b_max
                            sum_l_hit = sum(ls[i] for i in range(d) if (whit_mask >> i) & 1)
                            sum_c_hit = sum(cs[i] for i in range(d) if (whit_mask >> i) & 1)
                            b_max = min(S - 1, sum_l_hit + min(m2, sum_c_hit // 2))
                            b_lim = min(b_max, S - base_11 - delta_free)
                            u_hi = S - base_11 - delta_free + (d_s1 - w_hit) + (DELTA - 1) * b_lim
                        if u_hi >= U_min:
                            for i in range(d):
                                if (w_out_mask >> i) & 1:
                                    parent_ok[i] = True
                                    if u_hi > parent_U_max[i]:
                                        parent_U_max[i] = u_hi
                            all_ds1.add(d_s1)
                            all_csv.add(0)
                            if w_hit > 0:
                                all_whit_empty = False
                else:
                    rem_mask = w_out_mask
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
                        if base_11 + delta_free + min_both_plus_us1 + u_new_min <= S:
                            if w_hit == 0:
                                u_hi = S - base_11 - delta_free - min_both_plus_us1 + (d_s1 - 1)
                            else:
                                sum_l_hit = sum(ls[i] for i in range(d) if (whit_mask >> i) & 1)
                                sum_c_hit = sum(cs[i] for i in range(d) if (whit_mask >> i) & 1)
                                b_max = min(S - 1, sum_l_hit + min(m2, sum_c_hit // 2))
                                u_hi = -1
                                for b in range(0, b_max + 1):
                                    fixed = base_11 + delta_free + max(b, min_both_plus_us1)
                                    if fixed + u_new_min <= S:
                                        cand = S - fixed + (d_s1 - 1 - w_hit) + DELTA * b
                                        if cand > u_hi:
                                            u_hi = cand
                            if u_hi >= U_min:
                                for i in range(d):
                                    if (w_out_mask >> i) & 1:
                                        parent_ok[i] = True
                                        if u_hi > parent_U_max[i]:
                                            parent_U_max[i] = u_hi
                                all_ds1.add(d_s1)
                                all_csv.add(1)
                                if w_hit > 0:
                                    all_whit_empty = False
                        if sub == 0:
                            break
                        sub = (sub - 1) & rem_mask

    if not all(parent_ok):
        return False, -1, all_ds1, all_csv, all_whit_empty
    # Every active parent i gives an upper bound parent_U_max[i] on |U(v)|,
    # so |U(v)| <= min over all active parents i of parent_U_max[i]!
    active_U_max = [parent_U_max[i] for i in range(d) if ls[i] + cs[i] > 0]
    U_max = min(active_U_max) if active_U_max else -1
    if U_max < U_min:
        return False, -1, all_ds1, all_csv, all_whit_empty
    return True, U_max, all_ds1, all_csv, all_whit_empty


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
                        feas, U_max, f_ds1, f_csv, f_whit = check_config_feasible(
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
