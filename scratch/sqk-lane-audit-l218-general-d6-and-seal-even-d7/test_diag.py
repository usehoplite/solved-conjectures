def min_M2_I(d, c, m2, mask):
    max_in = 0
    sum_out = 0
    max_out = 0
    for i in range(d):
        if mask & (1 << i):
            if c[i] > max_in:
                max_in = c[i]
        else:
            sum_out += c[i]
            if c[i] > max_out:
                max_out = c[i]
    return max(max_in, m2 - min(sum_out // 2, sum_out - max_out))


def run_test(Delta, e, oriented, d, g_vec, delta_min):
    g_d = g_vec[d]
    S_min = 2 * d + 3 + 2 * e if g_d == d + 2 + e else g_d
    pairs = [(l, c) for l in range(Delta + 1) for c in range(Delta + 1 - l)]
    pairs.sort(reverse=True)
    raw = 0
    surv = []
    full_mask = (1 << d) - 1

    def check_s1_min_g(l, c, m2, S, U_max, qmin, r, pack_lb, j0):
        excl = full_mask ^ (1 << j0) if j0 >= 0 else 0
        max_pack_excl = 0
        if j0 >= 0:
            m = excl
            while m > 0:
                if pack_lb[m] > max_pack_excl:
                    max_pack_excl = pack_lb[m]
                m = (m - 1) & excl
        max_unew = (U_max - max_pack_excl) if j0 >= 0 else U_max
        if max_unew < 0:
            return 10**9

        best_g_lb = 10**9
        for d1 in range(delta_min, Delta + 1):
            g1 = g_vec[d1]
            for c_sv in (0, 1):
                if c_sv > d1:
                    continue
                allowed_hit = full_mask ^ (1 << j0) if (oriented and j0 >= 0) else full_mask
                hmask = allowed_hit
                while True:
                    h = bin(hmask).count("1")
                    if c_sv + h <= d1:
                        u_new = d1 - c_sv - h
                        if u_new <= max_unew:
                            s_both_lb = 0
                            sum_c_hit = 0
                            max_c_hit = 0
                            sum_r_hit = 0
                            u_s1_out_lb = 0
                            for i in range(d):
                                if hmask & (1 << i):
                                    s_both_lb += l[i] - (1 if i == j0 else 0)
                                    sum_c_hit += c[i]
                                    if c[i] > max_c_hit:
                                        max_c_hit = c[i]
                                    sum_r_hit += r[i]
                                    if j0 >= 0:
                                        pen = Delta * c[i] + (u_new if i == j0 else 0)
                                        if qmin[i] > pen:
                                            u_s1_out_lb += qmin[i] - pen
                            s_both_ub = s_both_lb + min(m2, min(sum_c_hit // 2, sum_c_hit - max_c_hit))
                            allowed_in = (full_mask ^ hmask) if c_sv == 1 else 0
                            inmask = allowed_in
                            while True:
                                w_in = bin(inmask).count("1")
                                u_b2_lb = 0
                                if inmask != 0:
                                    for j in range(d):
                                        if inmask & (1 << j):
                                            u_b2_lb += l[j]
                                    u_b2_lb += min_M2_I(d, c, m2, inmask)
                                    if j0 >= 0 and (inmask & (1 << j0)):
                                        u_b2_lb -= 1
                                    elif j0 == -1 and m2 > 0 and u_b2_lb > 0:
                                        u_b2_lb -= 1
                                    if u_b2_lb < 0:
                                        u_b2_lb = 0
                                rhs_11 = d + u_new + g1 + 2 + e - w_in + s_both_lb + u_b2_lb
                                if S >= rhs_11:
                                    lhs_cb = w_in + s_both_ub + sum_r_hit + Delta * u_new
                                    rhs_cb = g1 + u_b2_lb + u_s1_out_lb
                                    if lhs_cb >= rhs_cb:
                                        g_sub1 = d + 2 + e + g1 - w_in - s_both_ub + u_b2_lb + u_s1_out_lb
                                        g_cand = max(g_d, g_sub1)
                                        if c_sv == 0 and s_both_ub >= g_d + d + e + 2 * u_new - 2 + g1 + u_b2_lb + u_s1_out_lb:
                                            g_sub2 = d + e + g1 - s_both_ub + u_b2_lb + u_s1_out_lb
                                            g_cand = max(g_d, min(g_sub1, g_sub2))
                                        U_min_here = max(pack_lb[full_mask], (max_pack_excl + u_new) if j0 >= 0 else u_new)
                                        if S - U_min_here >= g_cand:
                                            if g_cand < best_g_lb:
                                                best_g_lb = g_cand
                                if inmask == 0:
                                    break
                                inmask = (inmask - 1) & allowed_in
                    if hmask == 0:
                        break
                    hmask = (hmask - 1) & allowed_hit
        return best_g_lb

    def dfs(idx, start, l, c, sl, sc, mc):
        nonlocal raw
        if idx == d:
            if mc > sc // 2:
                return
            for m2 in range(mc, sc // 2 + 1):
                S = sl + m2
                if S < S_min:
                    continue
                raw += 1
                U_max = S - g_d
                r = [Delta - l[i] - c[i] for i in range(d)]
                qmin = [max(0, g_vec[Delta] - Delta * r[i] - (1 if r[i] >= d - 1 else 0)) for i in range(d)]
                pack_lb = [0] * (full_mask + 1)
                ok = True
                for mask in range(1, full_mask + 1):
                    sq = sum(qmin[i] for i in range(d) if mask & (1 << i))
                    sci = sum(c[i] for i in range(d) if mask & (1 << i))
                    m2i = min_M2_I(d, c, m2, mask)
                    lb = max(0, sq - Delta * max(0, sci - m2i))
                    pack_lb[mask] = lb
                    if lb > U_max:
                        ok = False
                        break
                if not ok:
                    continue
                all_ok = True
                has_leaf = False
                tuple_g_lb = g_d
                for j0 in range(d):
                    if l[j0] >= 1:
                        has_leaf = True
                        gl = check_s1_min_g(l, c, m2, S, U_max, qmin, r, pack_lb, j0)
                        if gl >= 10**9:
                            all_ok = False
                            break
                        if gl > tuple_g_lb:
                            tuple_g_lb = gl
                if not has_leaf and m2 >= 1:
                    gl = check_s1_min_g(l, c, m2, S, U_max, qmin, r, pack_lb, -1)
                    if gl >= 10**9:
                        all_ok = False
                    elif gl > tuple_g_lb:
                        tuple_g_lb = gl
                if all_ok:
                    surv.append((S, tuple(l), m2, tuple(c), pack_lb[full_mask], S - tuple_g_lb, tuple_g_lb))
            return
        for bi in range(start, len(pairs)):
            li, ci = pairs[bi]
            l.append(li)
            c.append(ci)
            dfs(idx + 1, bi, l, c, sl + li, sc + ci, max(mc, ci))
            l.pop()
            c.pop()

    dfs(0, 0, [], [], 0, 0, 0)
    min_g = min((x[6] for x in surv), default=10**9)
    print(f"Delta={Delta} e={e} ori={oriented} d={d}: raw={raw}, surv={len(surv)}, new_g={min_g}")
    for x in surv[:8]:
        print("  ", x)


if __name__ == "__main__":
    g_even = {d: d + 3 for d in range(1, 7)}
    g_odd = {d: d + 2 for d in range(1, 7)}
    run_test(6, 1, True, 2, g_even, 2)
    run_test(6, 1, True, 3, g_even, 3)
    run_test(6, 1, False, 3, g_even, 3)
    run_test(6, 0, True, 2, g_odd, 2)
    run_test(6, 0, False, 2, g_odd, 2)
    run_test(6, 0, True, 3, g_odd, 3)
    run_test(6, 0, False, 3, g_odd, 3)
