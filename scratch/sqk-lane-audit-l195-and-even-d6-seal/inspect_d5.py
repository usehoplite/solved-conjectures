from explore_v3 import min_U_packing_subset, config_survives_for_s1, check_no_exact_twins_even

d, e, delta_min, Delta = 5, 1, 5, 6
def gen_ls(idx, max_val, cur):
    if idx == d:
        yield tuple(cur)
        return
    for v in range(max_val + 1):
        yield from gen_ls(idx + 1, v, cur + [v])

min_S = 2 * delta_min + 3 + 2 * e
idx = 0
for ls in gen_ls(0, Delta, []):
    max_m2 = (d * Delta - sum(ls)) // 2
    for m2 in range(max_m2 + 1):
        S = sum(ls) + m2
        if S < min_S: continue
        def gen_cs(i, cur):
            if i == d:
                if 2*m2 <= sum(cur) <= d*m2: yield tuple(cur)
                return
            hi = min(m2, Delta - ls[i])
            if i > 0 and ls[i] == ls[i-1]: hi = min(hi, cur[-1])
            for v in range(hi + 1): yield from gen_cs(i+1, cur+[v])
        for cs in gen_cs(0, []):
            U_lb = min_U_packing_subset(ls, cs, m2, e, range(d), Delta)
            if U_lb > S - (d + 2 + e): continue
            ok = True
            leaf_assigns = {}
            U_max_global = S - (d + 2 + e)
            for k in range(d):
                if ls[k] >= 1:
                    a = config_survives_for_s1(S, ls, cs, m2, U_lb, e, delta_min, 'leaf', {k}, Delta)
                    if not a: ok = False; break
                    leaf_assigns[k] = a
                    U_max_global = min(U_max_global, max(x[4] for x in a))
            if not ok or U_lb > U_max_global: continue
            if m2 > 0:
                for i in range(d):
                    for j in range(i+1, d):
                        if cs[i] + cs[j] > m2:
                            a = config_survives_for_s1(S, ls, cs, m2, U_lb, e, delta_min, 'multi', {i, j}, Delta)
                            if not a: ok = False; break
                            U_max_global = min(U_max_global, max(x[4] for x in a))
                    if not ok: break
            if not ok or U_lb > U_max_global: continue
            twins_ok = True
            for k, a in leaf_assigns.items():
                if not check_no_exact_twins_even(ls, k, a, U_max_global, delta_min):
                    twins_ok = False; break
            if not twins_ok: continue
            idx += 1
            has_hit_any = any(any(len(x[1]) > 0 for x in a) for a in leaf_assigns.values())
            sample0 = leaf_assigns[0][:3]
            print(f"#{idx:2d}: S={S}, ls={ls}, m2={m2}, cs={cs}, l+c={[ls[i]+cs[i] for i in range(d)]}, U in [{U_lb},{U_max_global}], hit={has_hit_any}, L0={sample0}")
