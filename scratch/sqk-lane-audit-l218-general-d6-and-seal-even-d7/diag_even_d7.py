from test_diag import min_M2_I

def inspect_even_d7_d4():
    Delta = 7; e = 1; d = 4; delta_min = 4; oriented = True
    g_vec = {k: k + 3 for k in range(1, 8)}
    g_d = g_vec[d]
    S_min = 2 * d + 3 + 2 * e  # 13
    pairs = [(l, c) for l in range(Delta + 1) for c in range(Delta + 1 - l)]
    pairs.sort(reverse=True)
    full_mask = (1 << d) - 1
    surv = []

    def check_s1(l, c, m2, S, U_max, qmin, r, pack_lb, max_pack_all, j0):
        excl = full_mask ^ (1 << j0) if j0 >= 0 else 0
        max_pack_excl = 0
        if j0 >= 0:
            m = excl
            while m > 0:
                if pack_lb[m] > max_pack_excl: max_pack_excl = pack_lb[m]
                m = (m - 1) & excl
        max_unew = (U_max - max_pack_excl) if j0 >= 0 else U_max
        if max_unew < 0: return (10**9, None)
        best = (10**9, None)
        for d1 in range(delta_min, Delta + 1):
            g1 = g_vec[d1]
            for c_sv in (0, 1):
                if c_sv > d1: continue
                allowed_hit = full_mask ^ (1 << j0) if (oriented and j0 >= 0) else full_mask
                hmask = allowed_hit
                while True:
                    h = bin(hmask).count("1")
                    if c_sv + h <= d1:
                        u_new = d1 - c_sv - h
                        if u_new <= max_unew:
                            s_both_lb = 0; sum_c_hit = 0; max_c_hit = 0; sum_c_not = 0; sum_r_hit = 0; u_s1_out_lb = 0
                            for i in range(d):
                                if hmask & (1 << i):
                                    s_both_lb += l[i] - (1 if i == j0 else 0)
                                    sum_c_hit += c[i]
                                    if c[i] > max_c_hit: max_c_hit = c[i]
                                    sum_r_hit += r[i]
                                    if j0 >= 0:
                                        pen = Delta * c[i] + (u_new if i == j0 else 0)
                                        if qmin[i] > pen: u_s1_out_lb += qmin[i] - pen
                                else:
                                    sum_c_not += c[i]
                            m2_forced = max(0, m2 - sum_c_not - (1 if j0 == -1 else 0))
                            s_both_lb_tot = s_both_lb + m2_forced
                            s_both_ub = s_both_lb + min(m2, min(sum_c_hit // 2, sum_c_hit - max_c_hit))
                            allowed_in = (full_mask ^ hmask) if c_sv == 1 else 0
                            inmask = allowed_in
                            while True:
                                w_in = bin(inmask).count("1")
                                u_b2_lb = 0
                                if inmask != 0:
                                    for j in range(d):
                                        if inmask & (1 << j): u_b2_lb += l[j]
                                    u_b2_lb += min_M2_I(d, c, m2, inmask)
                                    if j0 >= 0 and (inmask & (1 << j0)): u_b2_lb -= 1
                                    elif j0 == -1 and m2 > 0 and u_b2_lb > 0: u_b2_lb -= 1
                                    if u_b2_lb < 0: u_b2_lb = 0
                                b_cap_11 = S - (d + u_new + g1 + 2 + e - w_in + u_b2_lb)
                                b_max = min(s_both_ub, b_cap_11)
                                if b_max >= s_both_lb_tot:
                                    lhs_cb = w_in + b_max + sum_r_hit + Delta * u_new
                                    rhs_cb = g1 + u_b2_lb + u_s1_out_lb
                                    if lhs_cb >= rhs_cb:
                                        g_sub1 = d + 2 + e + g1 - w_in - b_max + u_b2_lb + u_s1_out_lb
                                        g_cand = max(g_d, g_sub1)
                                        U_min_here = max(max_pack_all, (max_pack_excl + u_new) if j0 >= 0 else u_new)
                                        if S - U_min_here >= g_cand and g_cand < best[0]:
                                            best = (g_cand, (d1, c_sv, hmask, inmask, u_new, b_max, u_b2_lb, u_s1_out_lb))
                                if inmask == 0: break
                                inmask = (inmask - 1) & allowed_in
                    if hmask == 0: break
                    hmask = (hmask - 1) & allowed_hit
        return best

    def dfs(idx, start, l, c, sl, sc, mc):
        if idx == d:
            if mc > sc // 2: return
            for m2 in range(mc, sc // 2 + 1):
                S = sl + m2
                if S < S_min: continue
                U_max = S - g_d
                r = [Delta - l[i] - c[i] for i in range(d)]
                qmin = [max(0, g_vec[Delta] - Delta * r[i] - (1 if r[i] >= d - 1 else 0)) for i in range(d)]
                pack_lb = [0] * (full_mask + 1)
                max_pack_all = 0; ok = True
                for mask in range(1, full_mask + 1):
                    sq = sum(qmin[i] for i in range(d) if mask & (1 << i))
                    sci = sum(c[i] for i in range(d) if mask & (1 << i))
                    m2i = min_M2_I(d, c, m2, mask)
                    lb = max(0, sq - Delta * max(0, sci - m2i))
                    pack_lb[mask] = lb
                    if lb > max_pack_all: max_pack_all = lb
                    if lb > U_max: ok = False; break
                if not ok: continue
                all_ok = True; has_leaf = False; tg = g_d; wbest = None
                for j0 in range(d):
                    if l[j0] >= 1:
                        has_leaf = True
                        gl, w = check_s1(l, c, m2, S, U_max, qmin, r, pack_lb, max_pack_all, j0)
                        if gl >= 10**9: all_ok = False; break
                        if gl > tg: tg = gl; wbest = (j0, w)
                        elif wbest is None: wbest = (j0, w)
                if all_ok and not has_leaf and m2 >= 1:
                    gl, w = check_s1(l, c, m2, S, U_max, qmin, r, pack_lb, max_pack_all, -1)
                    if gl >= 10**9: all_ok = False
                    else: tg = max(tg, gl); wbest = (-1, w)
                if all_ok:
                    surv.append((tg, S, tuple(l), m2, tuple(c), max_pack_all, wbest))
            return
        for bi in range(start, len(pairs)):
            li, ci = pairs[bi]
            l.append(li); c.append(ci)
            dfs(idx+1, bi, l, c, sl+li, sc+ci, max(mc, ci))
            l.pop(); c.pop()
    dfs(0, 0, [], [], 0, 0, 0)
    surv.sort()
    print(f"surv={len(surv)}, min_g={surv[0][0]}")
    for x in surv[:10]:
        print(" ", x)

inspect_even_d7_d4()
