import time

def super_u_lb(lc, d, e, g_table, delta):
    """
    Exact digon-safe Super-U(v)-Cap lower bound on |Q_i cap U(v)| where
    Q_i = {z in S_init(w_i) : N^-(z) <= L_i U C_i}, l_i + c_i = lc.
    Uses BOTH Theorem 3.B at w_i AND Parametric Theorem 1.1++ at w_i!
    """
    S_min_11pp = min(k + 1 + e + g_table[k] for k in range(d, delta + 1))
    # Also if v in Q_i, then v in S_init(w_i), so picking y = v in Thm 1.1++ at w_i gives:
    # |S_init(w_i)| >= d + 1 + e + g_table[d]
    S_min_v = d + 1 + e + g_table[d]

    best = None
    for r in range(0, delta - lc + 1):
        dw = lc + r
        if dw not in g_table:
            continue
        gdw = g_table[dw]
        # Case v not in Q_i:
        s_lo_no_v = max(gdw, S_min_11pp)
        val_no_v = s_lo_no_v - delta * r
        # Case v in Q_i (then b_i = 0, |U(w_i)| >= d - 1 - min(r, d - 1), AND y=v in S_init(w_i)):
        a_max = min(r, d - 1)
        s_lo_with_v = max(gdw + (d - 1 - a_max), S_min_v, S_min_11pp)
        val_with_v = s_lo_with_v - 1 - delta * r
        val = val_no_v if val_no_v < val_with_v else val_with_v
        if val < 0:
            val = 0
        if best is None or val < best:
            best = val
    return 0 if best is None else best

def check_level(d, e, delta, g_table, is_general=False, use_bucket=True, collect_survivors=False):
    t0 = time.time()
    q_lb = [super_u_lb(lc, d, e, g_table, delta) for lc in range(delta + 1)]
    g_d = g_table[d]
    min_base_k = min(k + 1 + e + g_table[k] for k in range(d, delta + 1))
    S_min_cfg = max(g_d, min_base_k)

    full_mask = (1 << d) - 1
    masks_by_pop = [[] for _ in range(d + 1)]
    submasks = [[] for _ in range(1 << d)]
    bits_of = [[] for _ in range(1 << d)]
    for m in range(1 << d):
        b = [i for i in range(d) if (m >> i) & 1]
        bits_of[m] = b
        masks_by_pop[len(b)].append(m)
    for m in range(1 << d):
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
    k_list = [(k, k + 1 + e + g_table[k]) for k in range(d, delta + 1)]

    def gen_tuples(idx, start_p, cur_ls, cur_cs, sum_l, sum_c, max_c):
        nonlocal total_configs, g_next
        if idx == d:
            m2_lo = max_c
            m2_hi = sum_c // 2
            if m2_lo > m2_hi:
                return
            qs = [q_lb[cur_ls[i] + cur_cs[i]] for i in range(d)]
            pos_mask = 0
            for i in range(d):
                if qs[i] > 0:
                    pos_mask |= (1 << i)
            U_lb = 0
            pack_val = {0: 0}
            if pos_mask:
                for s in submasks[pos_mask]:
                    if s == 0:
                        continue
                    sq = 0
                    sc = 0
                    mc = 0
                    for i in bits_of[s]:
                        sq += qs[i]
                        ci = cur_cs[i]
                        sc += ci
                        if ci > mc:
                            mc = ci
                    v = sq - delta * (sc - mc)
                    if v < 0:
                        v = 0
                    pack_val[s] = v
                    if v > U_lb:
                        U_lb = v

            best_pack = None
            sum_l_m = None
            sum_c_m = None
            max_c_m = None

            for m2 in range(m2_lo, m2_hi + 1):
                S = sum_l + m2
                if S < S_min_cfg:
                    continue
                total_configs += 1
                if S < U_lb + g_d:
                    continue
                U_hi = S - g_d

                if sum_l_m is None:
                    sum_l_m = [0] * (1 << d)
                    sum_c_m = [0] * (1 << d)
                    max_c_m = [0] * (1 << d)
                    for m in range(1, 1 << d):
                        lb = m & -m
                        i = lb.bit_length() - 1
                        prev = m ^ lb
                        sum_l_m[m] = sum_l_m[prev] + cur_ls[i]
                        sum_c_m[m] = sum_c_m[prev] + cur_cs[i]
                        ci = cur_cs[i]
                        mp = max_c_m[prev]
                        max_c_m[m] = ci if ci > mp else mp
                    best_pack = {}
                    if pos_mask:
                        for m in submasks[pos_mask]:
                            bp = 0
                            for s in submasks[m]:
                                v = pack_val[s]
                                if v > bp:
                                    bp = v
                            best_pack[m] = bp
                    else:
                        best_pack[0] = 0

                if use_bucket:
                    buckets = []
                    seen_lc = set()
                    for p in range(d - 1, -1, -1):
                        if cur_ls[p] > 0:
                            key = (cur_ls[p], cur_cs[p])
                            if key not in seen_lc:
                                seen_lc.add(key)
                                buckets.append(p)
                    if m2 > 0:
                        buckets.append(-1)
                else:
                    buckets = [-2]  # generic non-bucketed check

                cfg_U_hi = U_hi
                cfg_alive = True

                for bucket in buckets:
                    best_U_bucket = -1
                    for k, base_k in k_list:
                        if S < base_k:
                            continue
                        rem_k = S - base_k
                        for c_sv in (0, 1):
                            if is_general:
                                h_max = min(d, k - c_sv)
                            else:
                                h_max = min((d - 2 if bucket == -1 else d - 1), k - c_sv)
                            if h_max < 0:
                                continue
                            for h in range(0, h_max + 1):
                                for h_mask in masks_by_pop[h]:
                                    if not is_general and bucket >= 0 and ((h_mask >> bucket) & 1):
                                        continue
                                    comp_mask = full_mask ^ h_mask
                                    sl_hit = sum_l_m[h_mask]
                                    sc_not_hit = sum_c_m[comp_mask]
                                    forced_m2 = m2 - sc_not_hit
                                    if forced_m2 < 0:
                                        forced_m2 = 0
                                    b_lo = sl_hit + forced_m2
                                    if is_general:
                                        if bucket == -2:
                                            if b_lo > 0:
                                                b_lo -= 1
                                        elif bucket >= 0:
                                            if (h_mask >> bucket) & 1:
                                                b_lo -= 1
                                        else:
                                            if forced_m2 > 0:
                                                b_lo -= 1
                                    if b_lo > rem_k:
                                        continue

                                    wout_u = best_pack[comp_mask & pos_mask]
                                    u_new_wout = wout_u - (k - h - c_sv)
                                    if u_new_wout < 0:
                                        u_new_wout = 0
                                    if b_lo + u_new_wout > rem_k:
                                        continue

                                    sc_hit = sum_c - sc_not_hit
                                    b_hi_struct = sl_hit + min(m2, sc_hit >> 1)
                                    if bucket >= 0 and ((h_mask >> bucket) & 1):
                                        b_hi_struct -= 1

                                    win_masks = (0,) if c_sv == 0 else submasks[comp_mask]
                                    for win_mask in win_masks:
                                        if win_mask == 0:
                                            r = 0
                                            ub2_lo = 0
                                        else:
                                            r = len(bits_of[win_mask])
                                            ub2_lo = sum_l_m[win_mask] + max_c_m[win_mask]
                                            if bucket == -2:
                                                ub2_lo -= 1
                                            elif bucket >= 0:
                                                if (win_mask >> bucket) & 1:
                                                    ub2_lo -= 1
                                            else:
                                                if max_c_m[win_mask] > 0:
                                                    ub2_lo -= 1
                                            if ub2_lo < 0:
                                                ub2_lo = 0
                                        dfree = (1 - c_sv) + (d - h - r)
                                        rem = rem_k - dfree - ub2_lo
                                        if b_lo + u_new_wout > rem:
                                            continue
                                        b_hi = b_hi_struct
                                        b_cap = S - 1 - ub2_lo
                                        if b_cap < b_hi:
                                            b_hi = b_cap
                                        b_rem = rem - u_new_wout
                                        if b_rem < b_hi:
                                            b_hi = b_rem
                                        if b_hi < b_lo:
                                            continue
                                        U_allowed = rem + (k - h - c_sv) + (delta - 1) * b_hi
                                        if U_allowed < U_lb:
                                            continue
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

print("=== 1. EVEN-ORDER GENERAL Delta^+ <= 6 (Thm 3.G, e=1, non-bucketed matching L211) ===", flush=True)
for d in range(1, 7):
    g_tbl = {k: k + 3 for k in range(d, 7)}
    tot, nsurv, gnext, surv, dt = check_level(d, e=1, delta=6, g_table=g_tbl, is_general=True, use_bucket=False, collect_survivors=True)
    print(f"  d={d}: total={tot}, surv={nsurv}, g_next={gnext}, t={dt:.2f}s", flush=True)

print("\n=== 2. ODD-ORDER SINK-FREE GENERAL Delta^+ <= 6 (Thm 3.H, d=1..6, e=0, non-bucketed) ===", flush=True)
for d in range(1, 7):
    g_tbl = {k: k + 2 for k in range(d, 7)}
    step = 0
    while True:
        step += 1
        tot, nsurv, gnext, surv, dt = check_level(d, e=0, delta=6, g_table=g_tbl, is_general=True, use_bucket=False, collect_survivors=True)
        print(f"  d={d} step {step} (g[{d}]={g_tbl[d]}): total={tot}, surv={nsurv}, g_next={gnext}, t={dt:.2f}s", flush=True)
        if nsurv == 0:
            break
        if gnext is None or gnext <= g_tbl[d]:
            print(f"    STALLED (non-bucketed) at d={d}! First 5: {surv[:5]}", flush=True)
            break
        g_tbl[d] = gnext

print("\n=== 2B. ODD-ORDER SINK-FREE GENERAL Delta^+ <= 6 (Thm 3.H, d=4..6, e=0, PER-BUCKET!) ===", flush=True)
for d in range(4, 7):
    g_tbl = {k: k + 2 for k in range(d, 7)}
    step = 0
    while True:
        step += 1
        tot, nsurv, gnext, surv, dt = check_level(d, e=0, delta=6, g_table=g_tbl, is_general=True, use_bucket=True, collect_survivors=True)
        print(f"  d={d} step {step} (g[{d}]={g_tbl[d]}): total={tot}, surv={nsurv}, g_next={gnext}, t={dt:.2f}s", flush=True)
        if nsurv == 0:
            break
        if gnext is None or gnext <= g_tbl[d]:
            print(f"    STALLED (bucketed) at d={d}! First 5: {surv[:5]}", flush=True)
            break
        g_tbl[d] = gnext

print("\n=== 3. EVEN-ORDER ORIENTED Delta^+ <= 7 (Thm 3.1, d=1..4, e=1) ===", flush=True)
for d in range(1, 5):
    g_tbl = {k: k + 3 for k in range(d, 8)}
    step = 0
    while True:
        step += 1
        tot, nsurv, gnext, surv, dt = check_level(d, e=1, delta=7, g_table=g_tbl, is_general=False, use_bucket=True, collect_survivors=True)
        print(f"  d={d} step {step} (g[{d}]={g_tbl[d]}): total={tot}, surv={nsurv}, g_next={gnext}, t={dt:.2f}s", flush=True)
        if nsurv == 0:
            break
        if gnext is None or gnext <= g_tbl[d]:
            print(f"    WALL at d={d}! All {len(surv)} survivors:", flush=True)
            for s in surv:
                print("     ", s, flush=True)
            break
        g_tbl[d] = gnext
