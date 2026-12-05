import sys, time
sys.path.insert(0, "scratch/sqk-lane-audit-l211-general-d6-sinks-and-d7")

def super_u_lb(lc, d, e, g_table, delta):
    S_min_11pp = min(k + 1 + e + g_table[k] for k in range(d, delta + 1))
    S_min_v = d + 1 + e + g_table[d]
    best = None
    for r in range(0, delta - lc + 1):
        dw = lc + r
        if dw not in g_table:
            continue
        gdw = g_table[dw]
        val_no_v = max(gdw, S_min_11pp) - delta * r
        a_max = min(r, d - 1)
        val_with_v = max(gdw + (d - 1 - a_max), S_min_v, S_min_11pp) - 1 - delta * r
        val = max(0, min(val_no_v, val_with_v))
        if best is None or val < best:
            best = val
    return 0 if best is None else best

def feasible_states_for_bucket(d, e, delta, g_table, ls, m2, cs, U_lb, U_hi, bucket, is_general=True):
    """
    Return list of all feasible (h_mask, max_slack_k_h_csv_plus_unew, max_U_single) for a given bucket.
    Here for a fixed (k, c_sv, h_mask, win_mask), we have:
      b + u_new <= rem = S - base_k - dfree - ub2_lo
      => u_new <= rem - b_lo
      => (k - h - c_sv) + u_new <= (k - h - c_sv) + rem - b_lo!
    """
    S = sum(ls) + m2
    sum_c = sum(cs)
    q_lb = [super_u_lb(ls[i] + cs[i], d, e, g_table, delta) for i in range(d)]
    full_mask = (1 << d) - 1
    states = []  # (h_mask, max_cover_non_both, max_U_single)

    # Precompute pack for all submasks of pos_mask
    pos_mask = 0
    for i in range(d):
        if q_lb[i] > 0:
            pos_mask |= (1 << i)
    pack_val = {0: 0}
    s = pos_mask
    while s:
        sq = sc = mc = 0
        for i in range(d):
            if (s >> i) & 1:
                sq += q_lb[i]
                sc += cs[i]
                if cs[i] > mc: mc = cs[i]
        pack_val[s] = max(0, sq - delta * (sc - mc))
        s = (s - 1) & pos_mask

    def best_pack(m):
        m &= pos_mask
        bp = 0
        sub = m
        while sub:
            if pack_val[sub] > bp: bp = pack_val[sub]
            sub = (sub - 1) & m
        return bp

    for k in range(d, delta + 1):
        base_k = k + 1 + e + g_table[k]
        if S < base_k: continue
        rem_k = S - base_k
        for c_sv in (0, 1):
            h_max = min(d if is_general else (d - 2 if bucket == -1 else d - 1), k - c_sv)
            for h_mask in range(1 << d):
                h = h_mask.bit_count()
                if h > h_max: continue
                if not is_general and bucket >= 0 and ((h_mask >> bucket) & 1): continue
                comp_mask = full_mask ^ h_mask
                sl_hit = sum(ls[i] for i in range(d) if (h_mask >> i) & 1)
                sc_not = sum(cs[i] for i in range(d) if (comp_mask >> i) & 1)
                forced_m2 = max(0, m2 - sc_not)
                b_lo = sl_hit + forced_m2
                if is_general:
                    if bucket >= 0 and ((h_mask >> bucket) & 1): b_lo -= 1
                    elif bucket == -1 and forced_m2 > 0: b_lo -= 1
                if b_lo > rem_k: continue
                u_new_wout = max(0, best_pack(comp_mask) - (k - h - c_sv))
                if b_lo + u_new_wout > rem_k: continue
                sc_hit = sum_c - sc_not
                b_hi_s = sl_hit + min(m2, sc_hit // 2)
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
                        sl_in = sum(ls[j] for j in range(d) if (win_mask >> j) & 1)
                        mc_in = max(cs[j] for j in range(d) if (win_mask >> j) & 1)
                        ub2_lo = sl_in + mc_in
                        if bucket >= 0 and ((win_mask >> bucket) & 1): ub2_lo -= 1
                        elif bucket == -1 and mc_in > 0: ub2_lo -= 1
                        ub2_lo = max(0, ub2_lo)
                    dfree = (1 - c_sv) + (d - h - r)
                    rem = rem_k - dfree - ub2_lo
                    if b_lo + u_new_wout > rem: continue
                    b_hi = min(b_hi_s, S - 1 - ub2_lo, rem - u_new_wout)
                    if b_hi < b_lo: continue
                    U_all = rem + (k - h - c_sv) + (delta - 1) * b_hi
                    if U_all < U_lb: continue
                    # Max value of (k - h - c_sv) + u_new = (k - h - c_sv) + (rem - b_lo)
                    max_non_both = (k - h - c_sv) + (rem - b_lo)
                    states.append((h_mask, max_non_both, min(U_hi, U_all)))
    return states

def cross_bucket_U_cap(d, delta, ls, m2, cs, U_lb, U_hi, states_by_bucket):
    """
    For ANY pair of buckets (B1, B2) (in fact, we take min over all pairs of buckets of
    max_{st1 in B1, st2 in B2} (st1.non_both + st2.non_both + delta * |S_both1 cap S_both2|_hi))!
    Wait: what if a config has TWO DISTINCT buckets? We can pick s1 in B1, s2 in B2!
    Even better: what if a bucket L_p has l_p >= 2? We could even pick s1 != s2 in L_p,
    but here we use distinct buckets B1 != B2 (e.g., L_0 and L_1, which ALWAYS have l_0 >= 1, l_1 >= 1!).
    """
    cap = U_hi
    for b_id, sts in states_by_bucket.items():
        m_single = max(st[2] for st in sts)
        if m_single < cap:
            cap = m_single
    b_ids = list(states_by_bucket.keys())
    for i in range(len(b_ids)):
        for j in range(i + 1, len(b_ids)):
            b1, b2 = b_ids[i], b_ids[j]
            best_pair = -1
            for hm1, nb1, u1 in states_by_bucket[b1]:
                for hm2, nb2, u2 in states_by_bucket[b2]:
                    inter = hm1 & hm2
                    sl_inter = sum(ls[p] for p in range(d) if (inter >> p) & 1)
                    sc_inter = sum(cs[p] for p in range(d) if (inter >> p) & 1)
                    both_inter_hi = sl_inter + min(m2, sc_inter // 2)
                    val = min(u1, u2, nb1 + nb2 + delta * both_inter_hi)
                    if val > best_pair:
                        best_pair = val
            if best_pair < cap:
                cap = best_pair
    return cap

# Test the 4 low-g configs at d=5, e=0, general Delta<=6!
low4 = [
    (22, (4, 4, 4, 4, 2), 4, (1, 1, 1, 1, 4), 12, 15, 7),
    (21, (4, 4, 4, 4, 1), 4, (1, 1, 1, 1, 4), 6, 12, 9),
    (21, (4, 4, 4, 3, 1), 5, (1, 1, 1, 2, 5), 12, 12, 9),
    (20, (4, 4, 4, 4, 4), 0, (0, 0, 0, 0, 0), 0, 13, 7),
]
g_tbl = {5: 7, 6: 8}
print("=== Cross-Bucket Lemma B on the 4 low-g configs at d=5, e=0, general Delta<=6 ===")
for S, ls, m2, cs, U_lb, U_hi, old_g in low4:
    # Include ALL distinct non-empty buckets (NOT deduplicating identical (l,c) pairs! Because L_0 and L_1 are DISTINCT buckets!)
    buckets = [p for p in range(5) if ls[p] > 0]
    if m2 > 0: buckets.append(-1)
    st_by_b = {}
    for b in buckets:
        st_by_b[b] = feasible_states_for_bucket(5, 0, 6, g_tbl, ls, m2, cs, U_lb, S - 7, b, True)
    new_U_cap = cross_bucket_U_cap(5, 6, ls, m2, cs, U_lb, S - 7, st_by_b)
    alive = new_U_cap >= U_lb
    new_g = (S - new_U_cap) if alive else None
    print(f"  S={S}, ls={ls}, m2={m2}, cs={cs}, U_lb={U_lb}: old_U_hi={U_hi} (g={old_g}) -> new_U_cap={new_U_cap} (alive={alive}, new_g={new_g})")

# Now test step 2 with g[5] = 13!
from probe_v3 import check_level
print("\n=== Step 2 of d=5, e=0, general Delta<=6 with g[5]=13 ===")
tot, nsurv, gnext, surv, dt = check_level(5, e=0, delta=6, g_table={5: 13, 6: 8}, is_general=True, use_bucket=True, collect_survivors=True)
print(f"  d=5 step 2 (g[5]=13): total={tot}, surv={nsurv}, g_next={gnext}, t={dt:.2f}s")
