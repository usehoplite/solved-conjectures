import time
import sys
sys.path.insert(0, "scratch/sqk-lane-audit-l211-general-d6-sinks-and-d7")

def super_u_lb(lc, d_v, d_min, e, g_table, delta):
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

def check_single_s1(d, e, delta, g_table, is_general=False):
    """
    Single-non-sink-s1 check (valid when ONLY ONE s1 in S_init(v) is guaranteed non-sink,
    and every non-sink w_i has at least one non-sink in S_init(w_i)).
    Uses Exact M_2^(I) Multi-Parent Packing, but NO per-bucket / cross-bucket assumption!
    """
    t0 = time.time()
    q_lb = [super_u_lb(lc, d, d, e, g_table, delta) for lc in range(delta + 1)]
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
    nsurv = 0
    g_next = None
    k_list = [(k, k + 1 + e + g_table[k]) for k in range(d, delta + 1)]

    def gen_tuples(idx, start_p, cur_ls, cur_cs, sum_l, sum_c, max_c):
        nonlocal total_configs, nsurv, g_next
        if idx == d:
            m2_lo = max_c
            m2_hi = sum_c // 2
            if m2_lo > m2_hi: return
            qs = [q_lb[cur_ls[i] + cur_cs[i]] for i in range(d)]
            pos_mask = 0
            for i in range(d):
                if qs[i] > 0: pos_mask |= (1 << i)
            sum_l_m = sum_c_m = max_c_m = sum_q_m = None

            for m2 in range(m2_lo, m2_hi + 1):
                S = sum_l + m2
                if S < S_min_cfg: continue
                total_configs += 1
                if sum_l_m is None:
                    sum_l_m = [0] * (1 << d)
                    sum_c_m = [0] * (1 << d)
                    max_c_m = [0] * (1 << d)
                    sum_q_m = [0] * (1 << d)
                    for m in range(1, 1 << d):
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
                        ov = max(0, sc - t_min)
                        v = max(0, sum_q_m[s] - delta * ov)
                        pack_val[s] = v
                        if v > U_lb: U_lb = v
                if S < U_lb + g_d: continue
                U_hi = S - g_d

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

                best_U = -1
                for k, base_k in k_list:
                    if S < base_k: continue
                    rem_k = S - base_k
                    for c_sv in (0, 1):
                        h_max = min(d if is_general else d - 1, k - c_sv)
                        if h_max < 0: continue
                        for h in range(0, h_max + 1):
                            for h_mask in masks_by_pop[h]:
                                comp_mask = full_mask ^ h_mask
                                sl_hit = sum_l_m[h_mask]
                                sc_not_hit = sum_c_m[comp_mask]
                                forced_m2 = max(0, m2 - sc_not_hit)
                                b_lo = sl_hit + forced_m2
                                if is_general and b_lo > 0:
                                    b_lo -= 1
                                if b_lo > rem_k: continue
                                u_new_wout = max(0, best_pack[comp_mask & pos_mask] - (k - h - c_sv))
                                if b_lo + u_new_wout > rem_k: continue
                                sc_hit = sum_c - sc_not_hit
                                b_hi_s = sl_hit + min(m2, sc_hit >> 1)
                                win_masks = (0,) if c_sv == 0 else submasks[comp_mask]
                                for win_mask in win_masks:
                                    if win_mask == 0:
                                        r = 0
                                        ub2_lo = 0
                                    else:
                                        r = len(bits_of[win_mask])
                                        ub2_lo = max(0, sum_l_m[win_mask] + max_c_m[win_mask] - 1)
                                    dfree = (1 - c_sv) + (d - h - r)
                                    rem = rem_k - dfree - ub2_lo
                                    if b_lo + u_new_wout > rem: continue
                                    b_hi = min(b_hi_s, S - 1 - ub2_lo, rem - u_new_wout)
                                    if b_hi < b_lo: continue
                                    U_all = rem + (k - h - c_sv) + (delta - 1) * b_hi
                                    if U_all < U_lb: continue
                                    u_cap = min(U_hi, U_all)
                                    if u_cap > best_U:
                                        best_U = u_cap
                if best_U >= U_lb:
                    nsurv += 1
                    g_val = S - best_U
                    if g_next is None or g_val < g_next:
                        g_next = g_val
            return

        for p_idx in range(start_p, len(pairs)):
            l, c = pairs[p_idx]
            cur_ls.append(l)
            cur_cs.append(c)
            gen_tuples(idx + 1, p_idx, cur_ls, cur_cs, sum_l + l, sum_c + c, c if c > max_c else max_c)
            cur_ls.pop()
            cur_cs.pop()

    gen_tuples(0, 0, [], [], 0, 0, 0)
    return total_configs, nsurv, g_next, time.time() - t0

print("=== 1. AUDIT THM 2.1(iii): ODD-n ORIENTED Delta^+ <= 6 WITH SINGLE NON-SINK s1 (d_min=1..6) ===", flush=True)
for d in range(1, 7):
    g_tbl = {k: k + 2 for k in range(d, 7)}
    step = 0
    while True:
        step += 1
        tot, ns, gn, dt = check_single_s1(d, e=0, delta=6, g_table=g_tbl, is_general=False)
        print(f"  ori d_min={d} step {step} (g[{d}]={g_tbl[d]}): total={tot}, surv={ns}, g_next={gn}, t={dt:.2f}s", flush=True)
        if ns == 0: break
        if gn is None or gn <= g_tbl[d]: break
        g_tbl[d] = gn

print("\n=== 2. GENERAL Delta^+ <= 6 WITH SINGLE NON-SINK s1 (d_min=1..6) ===", flush=True)
for d in range(1, 7):
    g_tbl = {k: k + 2 for k in range(d, 7)}
    step = 0
    while True:
        step += 1
        tot, ns, gn, dt = check_single_s1(d, e=0, delta=6, g_table=g_tbl, is_general=True)
        print(f"  gen d_min={d} step {step} (g[{d}]={g_tbl[d]}): total={tot}, surv={ns}, g_next={gn}, t={dt:.2f}s", flush=True)
        if ns == 0: break
        if gn is None or gn <= g_tbl[d]: break
        g_tbl[d] = gn

print("\n=== 3. EVEN-ORDER ORIENTED Delta^+ <= 7 AT d=5 (under proved delta^+ >= 5!) ===", flush=True)
from probe_v4_breakthrough import check_level_full
g_tbl = {5: 8, 6: 9, 7: 10}
for step in range(1, 4):
    tot, ns, gn, surv, dt = check_level_full(5, e=1, delta=7, g_table=g_tbl, is_general=False, use_cross_bucket=True, collect_survivors=True)
    print(f"  Delta<=7 d=5 step {step} (g[5]={g_tbl[5]}): total={tot}, surv={ns}, g_next={gn}, t={dt:.2f}s", flush=True)
    if ns == 0 or gn is None or gn <= g_tbl[5]:
        break
    g_tbl[5] = gn
