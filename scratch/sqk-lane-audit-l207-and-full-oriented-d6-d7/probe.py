import math
from itertools import combinations

def min_U_super_packing(d, ls, cs, m2, e, delta_min, g_by_d, DELTA=6, allow_sink_wi=False, allow_all_sink_Swi=False):
    """
    Compute exact lower bound on |U(v)| using Super-U(v)-Cap + Multi-Parent Packing Overcount.
    For each i in 0..d-1:
      - If allow_sink_wi and ls[i] == 0 and cs[i] == 0: w_i could be a sink (d^+(w_i)=0), giving |Q_i| >= 0.
      - Otherwise w_i is a non-sink with d^+(w_i) >= max(delta_min, ls[i]+cs[i]).
        Wait: if d^+(w_i) = ls[i]+cs[i]+z_i (where z_i = a_i + e_i >= 0):
        We want the WORST-CASE (minimum) |Q_i| over all valid d^+(w_i) in [max(delta_min, ls[i]+cs[i]), DELTA]!
        For a fixed z_i = d^+(w_i) - (ls[i]+cs[i]):
          - If allow_all_sink_Swi (when e==0 and sinks allowed): S_init(w_i) might consist ONLY of sinks,
            in which case Theorem 3.B at w_i still gives |S_init(w_i)| >= d^+(w_i) + 2 (and v not in S_init(w_i) since v is non-sink).
            If S_init(w_i) has a non-sink t (d^+(t) >= delta_min):
              |S_init(w_i) \ {v}| >= min_{k>=delta_min} (k + g_by_d[k] + e)  (the -1 for {v} cancels the +1 in k+g(k)+1+e!).
            So if allow_all_sink_Swi, the worst-case base is min(d^+(w_i) + 2 + e, non_sink_base) = d^+(w_i) + 2 + e!
          - If NOT allow_all_sink_Swi (sink-free or even-n):
            Every t in S_init(w_i) has d^+(t) >= delta_min, so
            |S_init(w_i) \ {v}| >= max(d^+(w_i) + 1 + e, min_{k>=delta_min}(k + g_by_d[k] + e)).
            (Note: +1+e in case v in S_init(w_i) and a_i = d-1; actually min_{k>=delta_min}(k+g_by_d[k]+e) >= 2*delta_min+2+2*e.)
        Then |Q_i| >= max(0, base(w_i) - DELTA * z_i).
        Since decreasing z_i only INCREASES base - DELTA*z_i (as DELTA >= 2), the minimum over z_i is at z_i = max(0, delta_min - (ls[i]+cs[i]))?
        WAIT: increasing z_i by 1 increases d^+(w_i) by 1 and subtracts DELTA, so LARGER z_i gives SMALLER |Q_i|!
        Therefore the WORST CASE is at the LARGEST possible z_i, i.e., d^+(w_i) = DELTA, z_i = DELTA - (ls[i]+cs[i])!!
        CHECK THAT: d^+(w_i) can ALWAYS be up to DELTA (by adding external arcs e_i)!
        So z_i can ALWAYS be as large as DELTA - (ls[i]+cs[i])!
    """
    non_sink_base = min(k + g_by_d[k] + e for k in range(delta_min, DELTA + 1))
    qi = []
    for i in range(d):
        if allow_sink_wi and ls[i] == 0 and cs[i] == 0:
            qi.append(0)
            continue
        # Worst case z_i = DELTA - (ls[i] + cs[i]) (at d^+(w_i) = DELTA)
        z_max = DELTA - (ls[i] + cs[i])
        if allow_all_sink_Swi:
            base = min(DELTA + 2 + e, non_sink_base)
        else:
            base = max(DELTA + 1 + e, non_sink_base)
        val = base - DELTA * z_max
        qi.append(val if val > 0 else 0)

    # Also compute exact subset lower bound on |bigcup_{i in I} Q_i| for any I
    def union_lb(subset):
        if not subset:
            return 0
        s_q = sum(qi[i] for i in subset)
        if s_q == 0:
            return 0
        c_sub = sum(cs[i] for i in subset)
        if c_sub == 0 or len(subset) == 1:
            return s_q
        k = len(subset)
        max_c = max(cs[i] for i in subset)
        min_distinct = max(max_c, (c_sub + k - 1) // k)
        over = DELTA * (c_sub - min_distinct)
        return max(0, s_q - over)

    # Best lower bound on |U(v)| over all subsets I of 0..d-1
    best_U = 0
    for r in range(1, d + 1):
        for sub in combinations(range(d), r):
            v_lb = union_lb(sub)
            if v_lb > best_U:
                best_U = v_lb
    return qi, best_U, union_lb

def check_level(d, e, delta_min, g_by_d, DELTA=6, allow_sink_wi=False, allow_all_sink_Swi=False, canonical_cs=True):
    """
    Enumerate all tuples (ls, m2, cs) at out-degree d, parity e, min positive out-degree delta_min.
    Returns (total_configs, survivors) where each survivor is (S, ls, m2, cs, U_min, U_max, min_S_minus_U).
    """
    # Max possible S: S = sum(ls) + m2 <= sum(ls) + sum(cs)/2 <= d*DELTA
    # Also by Thm 3.B at v: S - U >= d + 2 + e => S >= d + 2 + e.
    # For each i, 0 <= ls[i] <= DELTA, 0 <= cs[i] <= DELTA - ls[i].
    # Symmetry: ls[0] >= ls[1] >= ... >= ls[d-1].
    # If canonical_cs: when ls[i] == ls[i-1], require cs[i] <= cs[i-1].
    # Also if NOT allow_sink_wi: each w_i has d^+(w_i) >= delta_min, which is automatically satisfied by adding a_i+e_i,
    # so ls[i]+cs[i] can be 0..DELTA.

    # Wait: what is the minimum possible S from Parametric Thm 1.1++?
    # For a fixed non-sink s_1 in S_init(v) with d^+(s_1) = k in [delta_min, DELTA]:
    # S >= k + g_by_d[k] + 1 + e + Delta_free + b + U_new + |U(s1) & B2|
    # Note: Delta_free = 1 + d - c_sv - w_hit - w_in >= 0 (in fact >= 1 - c_sv).
    # For a given tuple (ls, m2, cs), there must exist AT LEAST ONE valid assignment (k, c_sv, W_hit, W_in)
    # for s_1 (and in fact EVERY non-sink s_1 in S_init(v) must have a valid assignment!).
    # Here we test existence of at least one valid assignment for a non-sink s_1.

    # Generate all non-increasing ls of length d in 0..DELTA
    def gen_ls(idx, max_val, cur):
        if idx == d:
            yield tuple(cur)
            return
        for val in range(max_val, -1, -1):
            cur.append(val)
            yield from gen_ls(idx + 1, val, cur)
            cur.pop()

    # Precompute minimum possible RHS baseline for quick pruning:
    # S >= d + 2 + e (from Thm 3.B at v)
    # Actually, from Parametric Thm 1.1++ at s_1 with d^+(s_1) = k >= delta_min:
    # Even ignoring Delta_free, b, U_new, S >= min_{k>=delta_min} (k + g_by_d[k] + 1 + e).
    min_S_base = max(d + 2 + e, min(k + g_by_d[k] + 1 + e for k in range(delta_min, DELTA + 1)))

    total_configs = 0
    survivors = []

    for ls in gen_ls(0, DELTA, []):
        sum_l = sum(ls)
        # Max possible m2: sum(cs) <= sum(DELTA - ls[i]) = d*DELTA - sum_l, and 2*m2 <= sum(cs)
        max_sum_c = d * DELTA - sum_l
        max_m2 = max_sum_c // 2
        if sum_l + max_m2 < min_S_base:
            continue

        # Generate cs with 0 <= cs[i] <= min(m2, DELTA - ls[i]) and 2*m2 <= sum(cs) <= d*m2
        for m2 in range(0, max_m2 + 1):
            S = sum_l + m2
            if S < min_S_base:
                continue
            # Generate cs tuples
            def gen_cs(idx, cur, rem_min, rem_max):
                if idx == d:
                    if rem_min <= 0 <= rem_max:
                        yield tuple(cur)
                    return
                hi = min(m2, DELTA - ls[idx])
                if canonical_cs and idx > 0 and ls[idx] == ls[idx - 1]:
                    hi = min(hi, cur[idx - 1])
                # Remaining max sum from idx+1..d-1
                # Simple bound: (d - 1 - idx) * m2
                rem_cap = (d - 1 - idx) * m2
                lo = max(0, rem_min - rem_cap)
                if lo > hi:
                    return
                for val in range(lo, hi + 1):
                    cur.append(val)
                    yield from gen_cs(idx + 1, cur, rem_min - val, rem_max - val)
                    cur.pop()

            for cs in gen_cs(0, [], 2 * m2, d * m2):
                total_configs += 1
                # U_max from Thm 3.B at v: S - U >= d + 2 + e => U <= S - (d + 2 + e)
                # Actually, we can also use g_by_d[d] if v has d^+(v) = d!
                # Wait: during bootstrap, U_max = S - g_by_d[d] (since v has d^+(v) = d, S - U >= g_by_d[d])!
                U_max = S - g_by_d[d]
                if U_max < 0:
                    continue

                qi, U_min, union_lb = min_U_super_packing(
                    d, ls, cs, m2, e, delta_min, g_by_d, DELTA=DELTA,
                    allow_sink_wi=allow_sink_wi, allow_all_sink_Swi=allow_all_sink_Swi
                )
                if U_min > U_max:
                    continue

                # Now check if there exists ANY valid assignment for a non-sink s_1 in S_init(v):
                # Choose k = d^+(s_1) in [delta_min, DELTA]
                # Choose c_sv in {0, 1}
                # Choose W_hit subset of {0..d-1} with |W_hit| + c_sv <= k
                # Choose W_in subset of {0..d-1} \ W_hit
                #   (Note: if c_sv == 1, s_1 -> v, so v in N^+(s_1); then ANY w_j in N^+(v) \ W_hit
                #    could potentially be in W_in = N^+(v) & S_init(s_1) since v in N^+(s_1)!
                #    Wait: if c_sv == 0, s_1 not-> v, then v not in N^+(s_1), and v -> w_j for ALL j,
                #    so w_j CANNOT have N^-(w_j) <= N^+(s_1)!! THUS c_sv == 0 => W_in = EMPTY!!)
                feasible = False
                for k in range(delta_min, DELTA + 1):
                    base_k = k + g_by_d[k] + 1 + e
                    if base_k > S:
                        continue
                    for c_sv in (0, 1):
                        max_wh = min(d, k - c_sv)
                        for r_wh in range(0, max_wh + 1):
                            for W_hit in combinations(range(d), r_wh):
                                b_forced = sum(ls[i] for i in W_hit)
                                # Quick prune before W_in
                                if base_k + b_forced > S:
                                    continue
                                W_out = [i for i in range(d) if i not in W_hit]
                                # Zero-loss W_out U_new bound:
                                # Best subset of W_out for union_lb
                                best_Q_out = 0
                                for r_sub in range(1, len(W_out) + 1):
                                    for sub in combinations(W_out, r_sub):
                                        val = union_lb(sub)
                                        if val > best_Q_out:
                                            best_Q_out = val
                                unew_wout = max(0, best_Q_out - (k - c_sv - r_wh))
                                # Also full U_new bound if b_forced == 0? Wait: b could be > b_forced,
                                # so U_new + b >= min_{b >= b_forced} (b + max(unew_wout, U_min - (k - c_sv - r_wh) - DELTA*b))
                                # Since DELTA >= 1, b - DELTA*b decreases with b, so the full bound is only useful if b is small;
                                # actually min_{b >= b_forced} (b + max(unew_wout, U_min - (k-c_sv-r_wh) - DELTA*b))
                                # is achieved either at b = b_forced or where U_min - (k-c_sv-r_wh) - DELTA*b <= unew_wout!
                                # Compute exact min over b >= b_forced of (b + max(unew_wout, U_min - (k-c_sv-r_wh) - DELTA*b)):
                                rem_U = U_min - (k - c_sv - r_wh)
                                if rem_U <= unew_wout:
                                    min_b_plus_unew = b_forced + unew_wout
                                else:
                                    # Need b* where rem_U - DELTA*b <= unew_wout => b >= ceil((rem_U - unew_wout)/DELTA)
                                    b_cross = (rem_U - unew_wout + DELTA - 1) // DELTA
                                    if b_cross <= b_forced:
                                        min_b_plus_unew = b_forced + unew_wout
                                    else:
                                        # Compare b = b_forced vs b = b_cross (and b_cross - 1)
                                        cand1 = b_forced + max(unew_wout, rem_U - DELTA * b_forced)
                                        cand2 = b_cross + unew_wout
                                        cand3 = (b_cross - 1) + max(unew_wout, rem_U - DELTA * (b_cross - 1))
                                        min_b_plus_unew = min(cand1, cand2, cand3)

                                # Now W_in choices:
                                if c_sv == 0:
                                    # W_in MUST be empty!
                                    Delta_free = 1 + d - r_wh
                                    rhs = base_k + Delta_free + min_b_plus_unew
                                    if rhs <= S:
                                        feasible = True
                                        break
                                else:
                                    # c_sv == 1: W_in can be any subset of W_out
                                    # For a given W_in:
                                    #   Delta_free = d - r_wh - |W_in|
                                    #   b + |U(s1) & B2| >= b_forced + max(0, sum_{j in W_in} ls[j] - 1)
                                    # Wait: be careful NOT to double count b in min_b_plus_unew and b + |U(s1) & B2|!
                                    # Let ub2_extra = max(0, sum_{j in W_in} ls[j] - 1) (disjoint from L_i for i in W_hit!).
                                    # Actually, elements of L_j (j in W_in) \ {s_1} are in S_both U (U(s1)&B2).
                                    # Wait: if they are in S_both, they increase b; if in U(s1)&B2, they increase |U(s1)&B2|.
                                    # In EITHER case, b + |U(s1)&B2| + unew_wout >= b_forced + ub2_extra + unew_wout!
                                    # (Because unew_wout does NOT depend on b at all!)
                                    for r_win in range(0, len(W_out) + 1):
                                        for W_in in combinations(W_out, r_win):
                                            Delta_free = d - r_wh - r_win
                                            win_extra = max(0, sum(ls[j] for j in W_in) - 1)
                                            # Conservative exact lower bound: max of (min_b_plus_unew) and (b_forced + win_extra + unew_wout)
                                            rhs = base_k + Delta_free + max(min_b_plus_unew, b_forced + win_extra + unew_wout)
                                            if rhs <= S:
                                                feasible = True
                                                break
                                        if feasible:
                                            break
                                if feasible:
                                    break
                            if feasible:
                                break
                        if feasible:
                            break
                    if feasible:
                        break

                if feasible:
                    survivors.append((S, ls, m2, cs, U_min, U_max, S - U_max))

    return total_configs, survivors

print("=== 1. AUDIT OF LANE 207 (Odd-n Ori SF Delta^+ <= 6) ===")
for d in range(1, 7):
    g_by_d = {k: k + 2 for k in range(d, 7)}
    tot, surv = check_level(d, e=0, delta_min=d, g_by_d=g_by_d, DELTA=6)
    if surv:
        g_new = min(x[0] - x[5] for x in surv) # Wait: S - U_max is ALREADY >= g_by_d[d]; true min is min(S - U_max)?
        # NO! U(v) <= U_max, so S - U(v) >= S - U_max! Wait: U_max was S - g_by_d[d], so S - U_max == g_by_d[d]!!
        # OH!! What is the UPPER BOUND on U(v)? U(v) <= S - (d+2), NOT tighter unless U(v) has another upper bound!
        # WAIT A SECOND! Why did Lane 207 get g_new = 8, 10, 12, 13, 16?!
        pass
    print(f"  d={d}: total={tot}, base_surv={len(surv)}")
    if surv and len(surv) <= 5:
        for s in surv:
            print("   ", s)
