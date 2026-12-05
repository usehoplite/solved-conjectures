from itertools import product
from math import comb
from explore_v3 import min_U_packing_subset

def run_starvation_test(name, d, e, delta_min, min_lc_at_delta, Delta=6):
    """
    Same as explore_v3, EXCEPT:
    For each assignment (c_sv, W_hit, W_in, W_free) and each d_s1 in [delta_min, Delta]:
      - Check pure Thm 1.1++ at d_s1
      - Check general U_new Explosion at d_s1
      - RECURSIVE v-STARVATION:
        If c_sv == 1 and d_s1 == delta_min:
          Since s1 has d^+(s1) == delta_min (same as d!) and v in N^+(s1),
          every surviving config at d^+(u) == delta_min has min_i (l_i(u) + c_i(u)) >= min_lc_at_delta!
          Therefore |N^+(v) cap S_init(s1)| = |W_in| MUST be >= min_lc_at_delta!
          If len(W_in) < min_lc_at_delta, this (c_sv=1, d_s1=delta_min) is FORBIDDEN!
    """
    print(f"=== {name} (d={d}, e={e}, delta>={delta_min}, min_lc={min_lc_at_delta}) ===")
    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for v in range(max_val + 1):
            yield from gen_ls(idx + 1, v, cur + [v])

    def get_valid_d_assigns(S, ls, cs, m2, U_lb, s1_type, s1_in_set):
        res = []
        for c_sv in (0, 1):
            choices = []
            for i in range(d):
                st = ['free']
                if i not in s1_in_set:
                    st.append('hit')
                if c_sv == 1:
                    st.append('in')
                choices.append(st)
            for assign in product(*choices):
                W_free = [i for i in range(d) if assign[i] == 'free']
                W_hit = [i for i in range(d) if assign[i] == 'hit']
                W_in = [i for i in range(d) if assign[i] == 'in']
                K_lb = sum(ls[i] for i in W_hit)
                U_s1_B2_lb = 0
                max_M_contrib = 0
                for i in W_in:
                    if s1_type == 'leaf' and i in s1_in_set:
                        U_s1_B2_lb += ls[i] - 1
                        max_M_contrib = max(max_M_contrib, cs[i])
                    elif s1_type == 'multi' and i in s1_in_set:
                        U_s1_B2_lb += ls[i]
                        max_M_contrib = max(max_M_contrib, cs[i] - 1)
                    else:
                        U_s1_B2_lb += ls[i]
                        max_M_contrib = max(max_M_contrib, cs[i])
                U_s1_B2_lb += max_M_contrib
                Delta_free = len(W_free) + (1 - c_sv)
                rhs_pure_min = 2 * delta_min + 3 + 2 * e + Delta_free + K_lb + U_s1_B2_lb
                if S < rhs_pure_min:
                    continue
                non_hit = [i for i in range(d) if i not in W_hit]
                U_pack_nonhit = min_U_packing_subset(ls, cs, m2, e, non_hit, Delta)
                for d_s1 in range(delta_min, Delta + 1):
                    if c_sv == 1 and d_s1 == delta_min and len(W_in) < min_lc_at_delta:
                        continue
                    rhs_pure = 2 * d_s1 + 3 + 2 * e + Delta_free + K_lb + U_s1_B2_lb
                    if S < rhs_pure:
                        break
                    rhs_unew = d_s1 + 4 + 2 * e + len(W_free) + len(W_hit) + K_lb + U_s1_B2_lb + U_pack_nonhit
                    if S < rhs_unew:
                        break
                    U_max = S - (d + 2 + e)
                    if len(W_hit) == 0:
                        U_max = min(U_max, S - (d_s1 + 4 + 2 * e + len(W_free) + U_s1_B2_lb))
                    if U_lb > U_max:
                        continue
                    # Also d_s1 <= c_sv + len(W_hit) + U_max (cannot have more out-neighbors than {v} + W_hit + U(v)!)
                    if d_s1 > c_sv + len(W_hit) + U_max:
                        continue
                    res.append((d_s1, c_sv, tuple(W_hit), tuple(W_in), tuple(W_free), U_max))
        return res

    min_S = 2 * delta_min + 3 + 2 * e
    surv = []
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
                        a = get_valid_d_assigns(S, ls, cs, m2, U_lb, 'leaf', {k})
                        if not a: ok = False; break
                        leaf_assigns[k] = a
                        U_max_global = min(U_max_global, max(x[5] for x in a))
                if not ok or U_lb > U_max_global: continue
                if m2 > 0:
                    for i in range(d):
                        for j in range(i+1, d):
                            if cs[i] + cs[j] > m2:
                                a = get_valid_d_assigns(S, ls, cs, m2, U_lb, 'multi', {i, j})
                                if not a: ok = False; break
                                U_max_global = min(U_max_global, max(x[5] for x in a))
                        if not ok: break
                if not ok or U_lb > U_max_global: continue
                # Filter assigns by U_max_global and check No Exact Twins (for even n):
                if e == 1:
                    twins_ok = True
                    for k, a in leaf_assigns.items():
                        # Check if there exists SOME U in [U_lb, U_max_global] where
                        # total distinct N^+(x) for valid assigns at U is >= ls[k]
                        found_U = False
                        for U in range(U_lb, U_max_global + 1):
                            keys = set((d_s1, c_sv, W_hit) for (d_s1, c_sv, W_hit, _, _, umax) in a if U <= umax)
                            cnt = 0
                            for d_s1, c_sv, W_hit in keys:
                                r = d_s1 - c_sv - len(W_hit)
                                if 0 <= r <= U:
                                    cnt += comb(U, r)
                            if cnt >= ls[k]:
                                found_U = True; break
                        if not found_U:
                            twins_ok = False; break
                    if not twins_ok:
                        continue
                surv.append((S, ls, m2, cs, U_lb, U_max_global))
    print(f"  SURVIVORS: {len(surv)}")
    for x in surv[:25]:
        print("   ", x)
    if len(surv) > 25:
        print(f"    ... ({len(surv) - 25} more)")

# First verify min_lc at even-n d=5 is indeed 4 (from our previous run of 30 survivors)
# and at odd-n SF d=3 is indeed 3 (from our previous run of 18 survivors).
run_starvation_test("Even-n Ori Delta+<=6, d+(v)=5 (delta>=5)", d=5, e=1, delta_min=5, min_lc_at_delta=4)
run_starvation_test("Odd-n Ori SF Delta+<=6, d+(v)=3 (delta>=3)", d=3, e=0, delta_min=3, min_lc_at_delta=3)
