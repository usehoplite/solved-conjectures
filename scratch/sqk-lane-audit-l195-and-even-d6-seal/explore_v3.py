from itertools import product
from math import comb

def min_U_packing_subset(ls, cs, m2, e, allowed_indices, Delta=6):
    """
    Guaranteed lower bound on |union_{i in J} (Q_i cap U(v))| over J subset allowed_indices.
    """
    d = len(ls)
    q_lb = []
    for i in range(d):
        if ls[i] + cs[i] == Delta:
            q_lb.append(Delta + 2 + e)
        elif ls[i] + cs[i] == Delta - 1:
            q_lb.append(2 + e)
        else:
            q_lb.append(0)
    allowed = list(allowed_indices)
    k_all = len(allowed)
    best_U = 0
    # Also note: if sum(cs) == 2*m2 and cs[i] == 1 for all i and m2 >= 2, then
    # the sets M(w_i) of size 1 partition into m2 disjoint pairs, so among any 3 indices
    # there are 2 with disjoint M(w_i)! More generally, for any J:
    for mask in range(1, 1 << k_all):
        J = [allowed[b] for b in range(k_all) if (mask >> b) & 1]
        q_sum = sum(q_lb[i] for i in J)
        S_c = sum(cs[i] for i in J)
        if S_c == 0:
            overcount_m = 0
        else:
            min_nz = max((S_c + len(J) - 1) // len(J), max(cs[i] for i in J))
            # Every m in S_{>=2} with r_J(m) == 0 receives >= 2 arcs from outside J,
            # so at most floor((sum(cs) - S_c) / 2) vertices of S_{>=2} have r_J(m) == 0!
            rem_c = sum(cs) - S_c
            min_nz = max(min_nz, m2 - rem_c // 2)
            # If sum(cs) == 2*m2, every m has d^-(m) == 2, so r_J(m) <= 2 => min_nz >= ceil(S_c / 2)!
            if sum(cs) == 2 * m2:
                min_nz = max(min_nz, (S_c + 1) // 2)
            overcount_m = S_c - min_nz
        best_U = max(best_U, q_sum - Delta * overcount_m)
    # Special exact disjoint-pair check: if sum(cs) == 2*m2 and all c_i <= 1 and m2 >= 2,
    # among indices in allowed with c_i == 1 (count >= 3), there exist two with disjoint M!
    # Even better: if there are >= 3 indices in allowed with c_i == 1 and q_lb[i] >= q_min,
    # at least two of them hit DIFFERENT m's (since each m has d^-(m) == 2!), so their Q_i are disjoint!
    if sum(cs) == 2 * m2 and m2 >= 2:
        c1_allowed = sorted([q_lb[i] for i in allowed if cs[i] == 1], reverse=True)
        if len(c1_allowed) >= 3:
            # The top 3 indices cannot all hit the same m (since d^-(m)=2), so at least
            # one pair among the top 3 is disjoint; worst case is c1_allowed[1] + c1_allowed[2]
            # (actually top 1 + one of #2,#3, so >= c1_allowed[0] + c1_allowed[2]!)
            best_U = max(best_U, c1_allowed[0] + c1_allowed[2])
    return best_U

def config_survives_for_s1(S, ls, cs, m2, U_lb_all, e, delta_min, s1_type, s1_in_set, Delta=6):
    d = len(ls)
    # Check if there exists a valid (c_sv, W_hit, W_in, W_free)
    surv_assigns = []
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
            # Pure Thm 1.1++:
            rhs_pure = 2 * delta_min + 3 + 2 * e + Delta_free + K_lb + U_s1_B2_lb
            if S < rhs_pure:
                continue
            # General U_new Explosion for ANY W_hit:
            # For J subset {0..d-1} \ W_hit, |U_new| >= U_pack(J) - (d+(s1) - c_sv - |W_hit|)
            non_hit = [i for i in range(d) if i not in W_hit]
            U_pack_nonhit = min_U_packing_subset(ls, cs, m2, e, non_hit, Delta)
            rhs_unew = delta_min + 4 + 2 * e + len(W_free) + len(W_hit) + K_lb + U_s1_B2_lb + U_pack_nonhit
            if S < rhs_unew:
                continue
            # When W_hit == empty, we also get U(v) <= S - (delta_min + 4 + 2e + |W_free| + U_s1_B2_lb)
            U_max = S - (d + 2 + e)
            if len(W_hit) == 0:
                U_max = min(U_max, S - (delta_min + 4 + 2 * e + len(W_free) + U_s1_B2_lb))
            if U_lb_all > U_max:
                continue
            # Also max possible d+(s1) for this assignment:
            # S >= 2*d+(s1) + 3 + 2e + Delta_free + K_lb + U_s1_B2_lb
            d_s1_max = min(Delta, (S - (3 + 2 * e + Delta_free + K_lb + U_s1_B2_lb)) // 2)
            if d_s1_max < delta_min:
                continue
            surv_assigns.append((c_sv, tuple(W_hit), tuple(W_in), tuple(W_free), U_max, d_s1_max))
    return surv_assigns

def check_no_exact_twins_even(ls, k, assigns_k, U_max_global, delta_min):
    """
    For even n (e=1), No Exact Twins holds: all l_k vertices in L(w_k) have the same N^-(x)={w_k},
    so they MUST have l_k PAIRWISE DISTINCT out-neighborhoods N^+(x)!
    For each surviving assignment of s1 in L(w_k), count how many distinct N^+(s1) are possible
    given |U(v)| <= U_max_global!
    Actually, for a given |U(v)| = U in [U_lb, U_max_global]:
    Any s1 in L(w_k) with assignment (c_sv, W_hit, W_in, W_free, umax, dmax) has:
      N^+(s1) = ({v} if c_sv else empty) union W_hit union T,
      where T subset U(v) has size r = d+(s1) - c_sv - |W_hit|, with delta_min <= d+(s1) <= dmax.
    Sum over all surviving (c_sv, W_hit) pairs!
    """
    # Group by (c_sv, W_hit), taking max d_s1_max
    by_key = {}
    for c_sv, W_hit, W_in, W_free, umax, dmax in assigns_k:
        key = (c_sv, W_hit)
        by_key[key] = max(by_key.get(key, -1), dmax)
    total_distinct = 0
    for (c_sv, W_hit), dmax in by_key.items():
        for d_s1 in range(delta_min, dmax + 1):
            r = d_s1 - c_sv - len(W_hit)
            if 0 <= r <= U_max_global:
                total_distinct += comb(U_max_global, r)
    return total_distinct >= ls[k]

def run_test(name, d, e, delta_min, Delta=6):
    print(f"=== {name} (d={d}, e={e}, delta>={delta_min}, Delta<={Delta}) ===")
    total = 0
    surv_before_twins = 0
    surv_after_twins = []
    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for v in range(max_val + 1):
            yield from gen_ls(idx + 1, v, cur + [v])
    min_S = 2 * delta_min + 3 + 2 * e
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
                total += 1
                U_lb = min_U_packing_subset(ls, cs, m2, e, range(d), Delta)
                if U_lb > S - (d + 2 + e):
                    continue
                ok = True
                leaf_assigns = {}
                U_max_global = S - (d + 2 + e)
                for k in range(d):
                    if ls[k] >= 1:
                        a = config_survives_for_s1(S, ls, cs, m2, U_lb, e, delta_min, 'leaf', {k}, Delta)
                        if not a:
                            ok = False; break
                        leaf_assigns[k] = a
                        U_max_global = min(U_max_global, max(x[4] for x in a))
                if not ok or U_lb > U_max_global:
                    continue
                if m2 > 0:
                    for i in range(d):
                        for j in range(i+1, d):
                            if cs[i] + cs[j] > m2:
                                a = config_survives_for_s1(S, ls, cs, m2, U_lb, e, delta_min, 'multi', {i, j}, Delta)
                                if not a:
                                    ok = False; break
                                U_max_global = min(U_max_global, max(x[4] for x in a))
                        if not ok: break
                if not ok or U_lb > U_max_global:
                    continue
                surv_before_twins += 1
                # For even n (e == 1), check No Exact Twins!
                if e == 1:
                    twins_ok = True
                    for k, a in leaf_assigns.items():
                        if not check_no_exact_twins_even(ls, k, a, U_max_global, delta_min):
                            twins_ok = False; break
                    if not twins_ok:
                        continue
                surv_after_twins.append((S, ls, m2, cs, U_lb, U_max_global))
    print(f"  Total configs (S>={min_S}): {total}")
    print(f"  Surviving general U_new Explosion + Packing: {surv_before_twins}")
    if e == 1:
        print(f"  Surviving + No Exact Twins (even n): {len(surv_after_twins)}")
    for x in surv_after_twins[:20]:
        print("   ", x)
    if len(surv_after_twins) > 20:
        print(f"    ... ({len(surv_after_twins) - 20} more)")

if __name__ == "__main__":
    run_test("Even-n Ori Delta+<=6, d+(v)=4 (delta>=4)", d=4, e=1, delta_min=4)
    run_test("Even-n Ori Delta+<=6, d+(v)=5 (delta>=5)", d=5, e=1, delta_min=5)
    run_test("Even-n Ori Delta+<=6, d+(v)=6 (delta>=6)", d=6, e=1, delta_min=6)
    run_test("Odd-n Ori SF Delta+<=6, d+(v)=3 (delta>=3)", d=3, e=0, delta_min=3)
