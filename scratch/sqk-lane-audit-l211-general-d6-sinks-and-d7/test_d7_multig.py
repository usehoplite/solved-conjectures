import time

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

def check_level_multi(d_v, d_min, e, delta, g_table, is_general=False, collect_survivors=False):
    """
    Exact integer enumeration of all configs at vertex v of out-degree d_v,
    assuming delta^+(D) >= d_min (so k = d^+(s1) ranges over [d_min, delta]!)
    and |S_init(x)| - |U(x)| >= g_table[d^+(x)] for all x with d^+(x) in [d_min, delta].
    """
    t0 = time.time()
    q_lb = [super_u_lb_multi(lc, d_v, d_min, e, g_table, delta) for lc in range(delta + 1)]
    g_dv = g_table[d_v]
    min_base_k = min(k + 1 + e + g_table[k] for k in range(d_min, delta + 1))
    S_min_cfg = max(g_dv, min_base_k)

    full_mask = (1 << d_v) - 1
    masks_by_pop = [[] for _ in range(d_v + 1)]
    submasks = [[] for _ in range(1 << d_v)]
    bits_of = [[] for _ in range(1 << d_v)]
    for m in range(1 << d_v):
        b = [i for i in range(d_v) if (m >> i) & 1]
        bits_of[m] = b
        masks_by_pop[len(b)].append(m)
    for m in range(1 << d_v):
        s = m
        subs = []
        while s:
            subs.append(s)
            s = (s - 1) & m
        subs.append(0)
        submasks[m] = subs

    pairs = []
    for l in range(delta, -1, -1):
        for c in range(delta - l, -1, -1):
            pairs.append((l, c))

    total_configs = 0
    survivors = []
    g_next = None
    k_list = [(k, k + 1 + e + g_table[k]) for k in range(d_min, delta + 1)]

    def gen_tuples(idx, start_p, cur_ls, cur_cs, sum_l, sum_c, max_c):
        nonlocal total_configs, g_next
        if idx == d_v:
            m2_lo = max_c
            m2_hi = sum_c // 2
            if m2_lo > m2_hi:
                return
            qs = [q_lb[cur_ls[i] + cur_cs[i]] for i in range(d_v)]
            pos_mask = 0
            for i in range(d_v):
                if qs[i] > 0:
                    pos_mask |= (1 << i)
            sum_l_m = sum_c_m = max_c_m = sum_q_m = None

            for m2 in range(m2_lo, m2_hi + 1):
                S = sum_l + m2
                if S < S_min_cfg:
                    continue
                total_configs += 1
                if sum_l_m is None:
                    sum_l_m = [0] * (1 << d_v)
                    sum_c_m = [0] * (1 << d_v)
                    max_c_m = [0] * (1 << d_v)
                    sum_q_m = [0] * (1 << d_v)
                    for m in range(1, 1 << d_v):
                        lb = m & -m
                        i = lb.bit_length() - 1
                        prev = m ^ lb
                        sum_l_m[m] = sum_l_m[prev] + cur_ls[i]
                        sum_c_m[m] = sum_c_m[prev] + cur_cs[i]
                        sum_q_m[m] = sum_q_m[prev] + qs[i]
                        ci = cur_cs[i]
                        mp = max_c_m[prev]
                        max_c_m[m] = ci if ci > mp else mp

                pack_val = {0: 0}
                U_lb = 0
                if pos_mask:
                    for s in submasks[pos_mask]:
                        if s == 0: continue
                        sc = sum_c_m[s]
                        mc = max_c_m[s]
                        comp = full_mask ^ s
                        sc_c = sum_c_m[comp]
                        mc_c = max_c_m[comp]
                        m0_max = min(sc_c >> 1, sc_c - mc_c)
                        t_min = max(mc, m2 - m0_max)
                        ov = sc - t_min
                        if ov < 0: ov = 0
                        v = sum_q_m[s] - delta * ov
                        if v < 0: v = 0
                        pack_val[s] = v
                        if v > U_lb: U_lb = v

                if S < U_lb + g_dv:
                    continue
                U_hi = S - g_dv

                best_pack = {}
                if pos_mask:
                    for m in submasks[pos_mask]:
                        bp = 0
                        for s in submasks[m]:
                            v = pack_val[s]
                            if v > bp: bp = v
                        best_pack[m] = bp
                else:
                    best_pack[0] = 0

                buckets = []
                seen_lc = set()
                for p in range(d_v - 1, -1, -1):
                    if cur_ls[p] > 0:
                        key = (cur_ls[p], cur_cs[p])
                        if key not in seen_lc:
                            seen_lc.add(key)
                            buckets.append(p)
                if m2 > 0:
                    buckets.append(-1)

                cfg_U_hi = U_hi
                cfg_alive = True

                for bucket in buckets:
                    best_U_bucket = -1
                    for k, base_k in k_list:
                        if S < base_k: continue
                        rem_k = S - base_k
                        for c_sv in (0, 1):
                            if is_general:
                                h_max = min(d_v, k - c_sv)
                            else:
                                h_max = min((d_v - 2 if bucket == -1 else d_v - 1), k - c_sv)
                            if h_max < 0: continue
                            for h in range(0, h_max + 1):
                                for h_mask in masks_by_pop[h]:
                                    if not is_general and bucket >= 0 and ((h_mask >> bucket) & 1): continue
                                    comp_mask = full_mask ^ h_mask
                                    sl_hit = sum_l_m[h_mask]
                                    sc_not_hit = sum_c_m[comp_mask]
                                    forced_m2 = m2 - sc_not_hit
                                    if forced_m2 < 0: forced_m2 = 0
                                    b_lo = sl_hit + forced_m2
                                    if is_general:
                                        if bucket >= 0 and ((h_mask >> bucket) & 1): b_lo -= 1
                                        elif bucket == -1 and forced_m2 > 0: b_lo -= 1
                                    if b_lo > rem_k: continue

                                    wout_u = best_pack[comp_mask & pos_mask]
                                    u_new_wout = wout_u - (k - h - c_sv)
                                    if u_new_wout < 0: u_new_wout = 0
                                    if b_lo + u_new_wout > rem_k: continue

                                    sc_hit = sum_c - sc_not_hit
                                    b_hi_struct = sl_hit + min(m2, sc_hit >> 1)
                                    if bucket >= 0 and ((h_mask >> bucket) & 1): b_hi_struct -= 1

                                    win_masks = (0,) if c_sv == 0 else submasks[comp_mask]
                                    for win_mask in win_masks:
                                        if win_mask == 0:
                                            r = 0
                                            ub2_lo = 0
                                        else:
                                            r = len(bits_of[win_mask])
                                            ub2_lo = sum_l_m[win_mask] + max_c_m[win_mask]
                                            if bucket >= 0 and ((win_mask >> bucket) & 1): ub2_lo -= 1
                                            elif bucket == -1 and max_c_m[win_mask] > 0: ub2_lo -= 1
                                            if ub2_lo < 0: ub2_lo = 0
                                        dfree = (1 - c_sv) + (d_v - h - r)
                                        rem = rem_k - dfree - ub2_lo
                                        if b_lo + u_new_wout > rem: continue
                                        b_hi = b_hi_struct
                                        b_cap = S - 1 - ub2_lo
                                        if b_cap < b_hi: b_hi = b_cap
                                        b_rem = rem - u_new_wout
                                        if b_rem < b_hi: b_hi = b_rem
                                        if b_hi < b_lo: continue
                                        U_allowed = rem + (k - h - c_sv) + (delta - 1) * b_hi
                                        if U_allowed < U_lb: continue
                                        u_cap = cfg_U_hi if cfg_U_hi < U_allowed else U_allowed
                                        if u_cap > best_U_bucket:
                                            best_U_bucket = u_cap
                    if best_U_bucket < U_lb:
                        cfg_alive = False
                        break
                    if best_U_bucket < cfg_U_hi:
                        cfg_U_hi = best_U_bucket

                if cfg_alive:
                    g_val = S - cfg_U_hi
                    if g_next is None or g_val < g_next:
                        g_next = g_val
                    if collect_survivors:
                        survivors.append((S, tuple(cur_ls), m2, tuple(cur_cs), U_lb, cfg_U_hi, g_val))
            return

        for p_idx in range(start_p, len(pairs)):
            l, c = pairs[p_idx]
            cur_ls.append(l)
            cur_cs.append(c)
            gen_tuples(idx + 1, p_idx, cur_ls, cur_cs, sum_l + l, sum_c + c, c if c > max_c else max_c)
            cur_ls.pop()
            cur_cs.pop()

    gen_tuples(0, 0, [], [], 0, 0, 0)
    dt = time.time() - t0
    return total_configs, len(survivors) if collect_survivors else (0 if g_next is None else -1), g_next, survivors, dt

# Simultaneous Multi-Degree g-Bootstrap for Even-Order Oriented Delta^+ <= 7 at d_min = 4!
g_tbl = {4: 7, 5: 8, 6: 9, 7: 10}
print("=== Simultaneous Multi-Degree g-Bootstrap for Even-Order Oriented Delta^+ <= 7 (d_min = 4) ===", flush=True)
# Step 1: update g[4]
tot4, ns4, g4, s4, dt4 = check_level_multi(4, 4, 1, 7, g_tbl, is_general=False, collect_survivors=True)
print(f"  d_v=4 (g={g_tbl}): total={tot4}, surv={ns4}, g4_next={g4}, t={dt4:.2f}s", flush=True)
g_tbl[4] = g4
tot4, ns4, g4, s4, dt4 = check_level_multi(4, 4, 1, 7, g_tbl, is_general=False, collect_survivors=True)
print(f"  d_v=4 (g={g_tbl}): total={tot4}, surv={ns4}, g4_next={g4}, t={dt4:.2f}s", flush=True)
g_tbl[4] = g4
# Now update g[5] under d_min = 4!
tot5, ns5, g5, s5, dt5 = check_level_multi(5, 4, 1, 7, g_tbl, is_general=False, collect_survivors=True)
print(f"  d_v=5 (g={g_tbl}): total={tot5}, surv={ns5}, g5_next={g5}, t={dt5:.2f}s", flush=True)
if g5 is not None and g5 > g_tbl[5]:
    g_tbl[5] = g5
    tot4, ns4, g4, s4, dt4 = check_level_multi(4, 4, 1, 7, g_tbl, is_general=False, collect_survivors=True)
    print(f"  d_v=4 AFTER g5={g5} (g={g_tbl}): total={tot4}, surv={ns4}, g4_next={g4}, t={dt4:.2f}s", flush=True)
    for s in s4[:10]:
        print("   ", s, flush=True)
