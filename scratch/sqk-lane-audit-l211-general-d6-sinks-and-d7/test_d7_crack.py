import sys
sys.path.insert(0, "scratch/sqk-lane-audit-l211-general-d6-sinks-and-d7")

def super_u_lb_multi(lc, d_v, d_min, e, g_table, delta):
    S_min_11pp = min(k + 1 + e + g_table[k] for k in range(d_min, delta + 1))
    S_min_v = d_v + 1 + e + g_table[d_v]
    best = None
    for r in range(0, delta - lc + 1):
        dw = lc + r
        if dw < d_min or dw not in g_table:
            continue
        gdw = g_table[dw]
        val_no_v = max(gdw, S_min_11pp) - delta * r
        a_max = min(r, d_v - 1)
        val_with_v = max(gdw + (d_v - 1 - a_max), S_min_v, S_min_11pp) - 1 - delta * r
        val = max(0, min(val_no_v, val_with_v))
        if best is None or val < best:
            best = val
    return 0 if best is None else best

def adaptive_cross_bucket_g(d_v, d_min, e, delta, g_table, ls, m2, cs, U_lb, U_hi, is_general=False):
    S = sum(ls) + m2
    sum_c = sum(cs)
    full_mask = (1 << d_v) - 1
    qs = [super_u_lb_multi(ls[i] + cs[i], d_v, d_min, e, g_table, delta) for i in range(d_v)]
    pos_mask = 0
    for i in range(d_v):
        if qs[i] > 0: pos_mask |= (1 << i)

    sum_l_m = [0] * (1 << d_v)
    sum_c_m = [0] * (1 << d_v)
    max_c_m = [0] * (1 << d_v)
    sum_q_m = [0] * (1 << d_v)
    for m in range(1, 1 << d_v):
        lb = m & -m
        i = lb.bit_length() - 1
        prev = m ^ lb
        sum_l_m[m] = sum_l_m[prev] + ls[i]
        sum_c_m[m] = sum_c_m[prev] + cs[i]
        sum_q_m[m] = sum_q_m[prev] + qs[i]
        max_c_m[m] = max(max_c_m[prev], cs[i])

    pack_val = {0: 0}
    s = pos_mask
    while s:
        sc = sum_c_m[s]
        mc = max_c_m[s]
        comp = full_mask ^ s
        sc_c = sum_c_m[comp]
        mc_c = max_c_m[comp]
        m0_max = min(sc_c >> 1, sc_c - mc_c)
        t_min = max(mc, m2 - m0_max)
        ov = max(0, sc - t_min)
        pack_val[s] = max(0, sum_q_m[s] - delta * ov)
        s = (s - 1) & pos_mask

    def best_pack(m):
        m &= pos_mask
        bp = 0
        sub = m
        while sub:
            if pack_val[sub] > bp: bp = pack_val[sub]
            sub = (sub - 1) & m
        return bp

    all_b = [p for p in range(d_v) if ls[p] > 0]
    if m2 > 0: all_b.append(-1)

    k_list = [(k, k + 1 + e + g_table[k]) for k in range(d_min, delta + 1)]
    b_states = {}  # bucket -> dict[h_mask -> (max_nb, max_U_single)]
    for bucket in all_b:
        hm_map = {}
        for k, base_k in k_list:
            if S < base_k: continue
            rem_k = S - base_k
            for c_sv in (0, 1):
                h_max = min(d_v if is_general else (d_v - 2 if bucket == -1 else d_v - 1), k - c_sv)
                for h_mask in range(1 << d_v):
                    h = h_mask.bit_count()
                    if h > h_max: continue
                    if not is_general and bucket >= 0 and ((h_mask >> bucket) & 1): continue
                    comp_mask = full_mask ^ h_mask
                    sl_hit = sum_l_m[h_mask]
                    sc_not_hit = sum_c_m[comp_mask]
                    forced_m2 = max(0, m2 - sc_not_hit)
                    b_lo = sl_hit + forced_m2
                    if is_general:
                        if bucket >= 0 and ((h_mask >> bucket) & 1): b_lo -= 1
                        elif bucket == -1 and forced_m2 > 0: b_lo -= 1
                    if b_lo > rem_k: continue
                    u_new_wout = max(0, best_pack(comp_mask) - (k - h - c_sv))
                    if b_lo + u_new_wout > rem_k: continue
                    sc_hit = sum_c - sc_not_hit
                    b_hi_s = sl_hit + min(m2, sc_hit >> 1)
                    if bucket >= 0 and ((h_mask >> bucket) & 1): b_hi_s -= 1
                    win_list = [0]
                    if c_sv == 1:
                        sub = comp_mask
                        while sub:
                            win_list.append(sub)
                            sub = (sub - 1) & comp_mask
                    for win_mask in win_list:
                        r = win_mask.bit_count()
                        if r == 0:
                            ub2_lo = 0
                        else:
                            ub2_lo = sum_l_m[win_mask] + max_c_m[win_mask]
                            if bucket >= 0 and ((win_mask >> bucket) & 1): ub2_lo -= 1
                            elif bucket == -1 and max_c_m[win_mask] > 0: ub2_lo -= 1
                            ub2_lo = max(0, ub2_lo)
                        dfree = (1 - c_sv) + (d_v - h - r)
                        rem = rem_k - dfree - ub2_lo
                        if b_lo + u_new_wout > rem: continue
                        b_hi = min(b_hi_s, S - 1 - ub2_lo, rem - u_new_wout)
                        if b_hi < b_lo: continue
                        U_all = rem + (k - h - c_sv) + (delta - 1) * b_hi
                        if U_all < U_lb: continue
                        nb = (k - h - c_sv) + (rem - b_lo)
                        u_s = min(U_hi, U_all)
                        if h_mask not in hm_map:
                            hm_map[h_mask] = (nb, u_s)
                        else:
                            old_nb, old_us = hm_map[h_mask]
                            hm_map[h_mask] = (max(old_nb, nb), max(old_us, u_s))
        if not hm_map:
            return None
        b_states[bucket] = hm_map

    # Adaptive Cross-Bucket Bound:
    # For each starting bucket b1, adversary picks hm1 in b_states[b1];
    # THEN we pick the best partner bucket b2 != b1, and adversary picks hm2 in b_states[b2]!
    overall_U_cap = U_hi
    for b1 in all_b:
        best_for_b1 = -1
        for hm1, (nb1, us1) in b_states[b1].items():
            # We can minimize over all b2 != b1 (and also single-bucket us1):
            cap_given_hm1 = us1
            for b2 in all_b:
                if b2 == b1: continue
                best_for_b2 = -1
                for hm2, (nb2, us2) in b_states[b2].items():
                    inter = hm1 & hm2
                    both_hi = sum_l_m[inter] + min(m2, sum_c_m[inter] >> 1)
                    val = min(us1, us2, nb1 + nb2 + delta * both_hi)
                    if val > best_for_b2:
                        best_for_b2 = val
                if best_for_b2 < cap_given_hm1:
                    cap_given_hm1 = best_for_b2
            if cap_given_hm1 > best_for_b1:
                best_for_b1 = cap_given_hm1
        if best_for_b1 < overall_U_cap:
            overall_U_cap = best_for_b1
    if overall_U_cap < U_lb:
        return None
    return overall_U_cap

# Re-run d_v=5 low-g survivors with Adaptive Cross-Bucket!
from test_d7_multig import check_level_multi
g_tbl = {4: 15, 5: 8, 6: 9, 7: 10}
tot5, ns5, g5, s5, dt5 = check_level_multi(5, 4, 1, 7, g_tbl, is_general=False, collect_survivors=True)
min_g5 = 999
low_after = []
for S, ls, m2, cs, U_lb, U_hi, old_g in s5:
    if old_g >= 14:
        if old_g < min_g5: min_g5 = old_g
        continue
    new_u = adaptive_cross_bucket_g(5, 4, 1, 7, g_tbl, ls, m2, cs, U_lb, U_hi, is_general=False)
    if new_u is not None:
        ng = S - new_u
        if ng < min_g5: min_g5 = ng
        if ng < 14:
            low_after.append((S, ls, m2, cs, U_lb, new_u, ng))
print(f"\n=== AFTER ADAPTIVE CROSS-BUCKET AT d_v=5 (d_min=4, g[4]=15) ===")
print(f"NEW g(5) LOWER BOUND = {min_g5}!! (was 8!)")
print(f"Survivors with g < 14: {len(low_after)}")
for x in low_after[:10]:
    print(" ", x)

# Now re-run d_v=4 with the new g(5)!
if min_g5 > 8:
    g_tbl2 = {4: 15, 5: min_g5, 6: 9, 7: 10}
    tot4, ns4, g4, s4, dt4 = check_level_multi(4, 4, 1, 7, g_tbl2, is_general=False, collect_survivors=True)
    print(f"\n=== d_v=4 WITH g(5)={min_g5}: total={tot4}, surv={ns4}, g4_next={g4}, t={dt4:.2f}s ===")
    for x in s4[:10]:
        print(" ", x)
