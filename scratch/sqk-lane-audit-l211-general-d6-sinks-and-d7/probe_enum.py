import time
from itertools import combinations

def super_u_lb(lc, d, g_table, delta, is_general=False):
    """
    Lower bound on |Q_i cap U(v)| for w_i with l_i + c_i = lc,
    where Q_i = {z in S_init(w_i) : N^-(z) <= L_i U C_i}.
    d^+(w_i) = lc + r_i, with r_i = a_i + b_i + e_i in [0, delta - lc].
    (Note: in oriented digraphs b_i = 0; in general digraphs b_i in {0, 1}.)
    For each r_i in [0, delta - lc]:
      dw = lc + r_i
      if dw < min_deg: skip (handled by caller via g_table[dw] = None or large? No, caller passes d_min)
      |S_init(w_i) \ Q_i| <= delta * r_i  (in fact if r_i=1 and b_i=1, <= d-1 <= delta-1; delta*r_i is safe!)
      If v not in Q_i: |Q_i cap U(v)| >= g(dw) - delta * r_i
      If v in Q_i: then b_i = 0, |U(w_i)| >= d - 1 - a_i >= d - 1 - r_i,
                   so |Q_i cap U(v)| >= g(dw) + (d - 1 - r_i) - 1 - delta * r_i
                                      = g(dw) + d - 2 - (delta + 1) * r_i
    Take min over all valid r_i in [0, delta - lc] with dw = lc + r_i >= d_min!
    """
    best = None
    for r in range(0, delta - lc + 1):
        dw = lc + r
        if dw not in g_table:
            continue
        gdw = g_table[dw]
        # Case v not in Q_i:
        val_no_v = gdw - delta * r
        # Case v in Q_i (only possible if b_i=0; a_i <= min(r, d-1)):
        a_max = min(r, d - 1)
        val_with_v = gdw + (d - 1 - a_max) - 1 - delta * r
        val = min(val_no_v, val_with_v)
        if val < 0:
            val = 0
        if best is None or val < best:
            best = val
    return 0 if best is None else best

def check_level(d, e, delta, g_table, is_general=False, collect_survivors=False):
    """
    Exact integer enumeration of all canonical configs (ls, m2, cs) at out-degree d,
    assuming delta^+(D) >= d (so every vertex has d^+ in [d, delta]),
    and |S_init(x)| - |U(x)| >= g_table[d^+(x)] for all x.
    """
    t0 = time.time()
    # Precompute super_u_lb(lc) for lc = 0..delta
    q_lb = [super_u_lb(lc, d, g_table, delta, is_general) for lc in range(delta + 1)]
    g_d = g_table[d]

    # Precompute all subsets of range(d)
    all_subsets = []
    for sz in range(1, d + 1):
        for sub in combinations(range(d), sz):
            all_subsets.append(sub)
    # Also precompute subset masks
    full_mask = (1 << d) - 1

    # Generate all canonical (ls, m2, cs):
    # Canonical ordering: pairs (l_i, c_i) sorted descending!
    # Wait: let's check if (l_i, c_i) descending matches Lane 198/207/211 exact counts!
    # l_i + c_i <= delta, l_i >= 0, c_i >= 0, c_i <= m2, sum(c_i) >= 2*m2,
    # S = sum(l_i) + m2.
    # Also S >= g_d (since |U(v)| >= 0 and |S| - |U(v)| >= g_d).
    # What is max possible m2? sum(c_i) <= d * delta, so 2*m2 <= sum(c_i) and c_i <= delta,
    # in fact l_i + c_i <= delta => S = sum(l_i) + m2 <= sum(l_i + c_i/2) <= d * delta.
    # Wait: max m2 <= (d * delta) // 2.

    # Recursive generator for descending pairs (l_i, c_i) with l_i + c_i <= delta
    pairs = []
    for l in range(delta, -1, -1):
        for c in range(delta - l, -1, -1):
            pairs.append((l, c))

    total_configs = 0
    survivors = []
    g_next = None

    # Precompute for each possible (k, c_sv) in feasible range?
    # Better: iterate configs and test if there exists ANY feasible s1 (k in [d, delta], c_sv in {0,1}, W_hit, W_in)
    # WAIT: in a valid counterexample, EVERY s1 in S_init(v) must satisfy Thm 1.1++!
    # We test if AT LEAST ONE choice of (k, c_sv, W_hit, W_in) is feasible (necessary condition for survival;
    # actually since S_init(v) != empty, SOME s1 exists, and we can even pick s1 in L_i or M_2 if needed —
    # wait: for general digraphs, ANY s1 in S_init(v) has some k in [d, delta], c_sv in {0,1}, W_hit, W_in).

    def gen_tuples(idx, start_p, cur_ls, cur_cs, sum_l, sum_c, max_c):
        nonlocal total_configs, g_next
        if idx == d:
            # Valid m2: max_c <= m2 <= sum_c // 2
            m2_lo = max_c
            m2_hi = sum_c // 2
            if m2_lo > m2_hi:
                return
            for m2 in range(m2_lo, m2_hi + 1):
                S = sum_l + m2
                if S < g_d:
                    continue
                total_configs += 1
                # Compute U_lb from Multi-Parent Packing over all subsets I
                # First compute q_i for i in 0..d-1
                qs = [q_lb[cur_ls[i] + cur_cs[i]] for i in range(d)]
                # Best U_lb over all subsets I (also store union_lb[mask] for W_out!)
                # Wait: we only need union_lb[mask] for masks with non-zero qs!
                U_lb = 0
                # Quick check: max over singletons first
                for q in qs:
                    if q > U_lb:
                        U_lb = q
                if S - U_lb < g_d:
                    continue
                # Full Multi-Parent Packing for all subsets I of size >= 2
                # Only subsets where every i has qs[i] > 0 can improve U_lb!
                pos_idx = [i for i in range(d) if qs[i] > 0]
                if len(pos_idx) >= 2:
                    for sz in range(2, len(pos_idx) + 1):
                        for sub in combinations(pos_idx, sz):
                            sq = 0
                            sc = 0
                            mc = 0
                            for i in sub:
                                sq += qs[i]
                                ci = cur_cs[i]
                                sc += ci
                                if ci > mc:
                                    mc = ci
                            val = sq - delta * (sc - mc)
                            if val > U_lb:
                                U_lb = val
                if S - U_lb < g_d:
                    continue
                U_hi = S - g_d  # since |S| - |U(v)| >= g_d => |U(v)| <= S - g_d

                # Now check if there exists a feasible s1!
                # Precompute best W_out packing lower bound for any subset I <= {0..d-1}:
                # Wait: for a given W_hit (mask h_mask), I can be ANY subset of complement of W_hit!
                # Let's check quickly: can we compute best_union(mask) on the fly?
                # Even faster: for fixed (ls, cs, m2), only check W_hit!
                # First, check if ANY k in [d, delta] can even satisfy the coarsest bound!
                # Coarsest bound: S >= k + 1 + e + g(k) + (1 - c_sv) + (d - h - r) + b + u_new + u_b2
                # Note h + r <= d, and h <= k - c_sv.
                # Quick lower bound on RHS:
                # min_{k} (k + 1 + e + g(k)) <= S!
                # Wait: even without W_hit, let's check if ANY (k, c_sv, W_hit, W_in) works!
                best_U_hi_for_cfg = -1  # track max possible U(v) across all feasible s1 -> gives g_next = S - best_U_hi!
                cfg_survives = False

                # Precompute best packing lb over all subsets of complement of h_mask ONLY when needed
                # Since d <= 6, 2^d <= 64! Let's compute dp_pack[mask] = max_{sub <= mask} (sum q - delta*(sum c - max c))
                # Only if we pass the quick check min_k (k + 1 + e + g(k)) <= S!
                min_base_k = min(k + 1 + e + g_table[k] for k in range(d, delta + 1))
                if S < min_base_k:
                    continue

                # Compute pack_lb[mask] for subsets of pos_idx only (at most 2^|pos_idx| <= 64)
                # Actually let's compute exact pack_val for every subset of pos_idx
                pos_mask = 0
                for i in pos_idx:
                    pos_mask |= (1 << i)

                pack_cache = {}
                def get_wout_pack(avail_mask):
                    m = avail_mask & pos_mask
                    if m == 0:
                        return 0
                    if m in pack_cache:
                        return pack_cache[m]
                    # list bits in m
                    bits = [i for i in pos_idx if (m >> i) & 1]
                    best_p = 0
                    for sz in range(1, len(bits) + 1):
                        for sub in combinations(bits, sz):
                            sq = 0
                            sc = 0
                            mc = 0
                            for i in sub:
                                sq += qs[i]
                                ci = cur_cs[i]
                                sc += ci
                                if ci > mc:
                                    mc = ci
                            val = sq - delta * (sc - mc)
                            if val > best_p:
                                best_p = val
                    pack_cache[m] = best_p
                    return best_p

                # Try all k in [d, delta]
                for k in range(d, delta + 1):
                    base_k = k + 1 + e + g_table[k]
                    if S < base_k:
                        continue
                    for c_sv in (0, 1):
                        # In oriented: |W_hit| <= min(d - 1, k - c_sv)
                        # In general:  |W_hit| <= min(d, k - c_sv)
                        h_max = min(d if is_general else d - 1, k - c_sv)
                        if h_max < 0:
                            continue
                        for h in range(0, h_max + 1):
                            for w_hit in combinations(range(d), h):
                                h_mask = 0
                                sum_l_hit = 0
                                for i in w_hit:
                                    h_mask |= (1 << i)
                                    sum_l_hit += cur_ls[i]
                                comp_mask = full_mask ^ h_mask
                                sum_c_not_hit = sum_c - sum(cur_cs[i] for i in w_hit)
                                forced_m2 = m2 - sum_c_not_hit
                                if forced_m2 < 0:
                                    forced_m2 = 0
                                b_lo = sum_l_hit + forced_m2
                                if is_general and b_lo > 0:
                                    b_lo -= 1
                                # Wait: what is b_hi? b <= S - 1 (and actually b <= S - 1 - u_b2)
                                # Check if even with W_in = empty (or best W_in) it can pass!
                                # W_out packing lower bound on |U_new|:
                                wout_union_lb = get_wout_pack(comp_mask)
                                u_new_wout = wout_union_lb - (k - h - c_sv)
                                if u_new_wout < 0:
                                    u_new_wout = 0

                                # Now iterate W_in (empty if c_sv == 0!)
                                comp_list = [i for i in range(d) if not ((h_mask >> i) & 1)]
                                if c_sv == 0:
                                    win_iter = [()]
                                else:
                                    win_iter = []
                                    for r in range(0, len(comp_list) + 1):
                                        for w_in in combinations(comp_list, r):
                                            win_iter.append(w_in)

                                for w_in in win_iter:
                                    r = len(w_in)
                                    dfree = (1 - c_sv) + (d - h - r)
                                    if r == 0:
                                        ub2_lo = 0
                                    else:
                                        sl_in = 0
                                        mc_in = 0
                                        for j in w_in:
                                            sl_in += cur_ls[j]
                                            if cur_cs[j] > mc_in:
                                                mc_in = cur_cs[j]
                                        ub2_lo = sl_in + mc_in - 1
                                        if ub2_lo < 0:
                                            ub2_lo = 0
                                    # Check Thm 1.1++:
                                    # S >= base_k + dfree + b + u_new + ub2_lo
                                    # where u_new >= max(u_new_wout, U - (k - h - c_sv) - delta * b)
                                    # Since b >= b_lo, let's check max possible U allowed by this (k, c_sv, w_hit, w_in):
                                    # Condition 1 (using u_new_wout):
                                    #   rem = S - (base_k + dfree + ub2_lo)
                                    #   We need b + u_new_wout <= rem, so b_lo + u_new_wout <= rem!
                                    rem = S - (base_k + dfree + ub2_lo)
                                    if b_lo + u_new_wout > rem:
                                        continue
                                    # Condition 2 (using full U_new explosion: u_new >= U - (k-h-c_sv) - delta*b):
                                    #   b + (U - (k - h - c_sv) - delta * b) <= rem
                                    #   => U <= rem + (k - h - c_sv) + (delta - 1) * b
                                    # WAIT: what is max possible b?
                                    # b = |S_both| <= |S_init(v)| - 1 - ub2_lo (since S_both and (L_j U C_j)\{s1} are disjoint!
                                    # Wait: check! For j in W_in, (L_j U C_j)\{s1} <= U(s1) & B2, which is disjoint from S_init(s1) >= S_both!
                                    # AND if h == 0 (W_hit == empty), can ANY s in S_init(v) be in S_both?!
                                    # NO!! If s in S_both, then N^-(s) <= N^+(v) cap N^+(s1) = W_hit!
                                    # So if W_hit == empty, b MUST BE 0!!
                                    # More generally, any s in S_both has N^-(s) <= W_hit, so:
                                    #   s in (union_{i in W_hit} L_i) U (M2 vertices with all parents in W_hit)!
                                    # Wait: EVERY s in S_both has ALL its parents in W_hit, so:
                                    #   - if s in L_i, then i in W_hit (at most sum_{i in W_hit} l_i)
                                    #   - if s in M2, then s has >= 2 parents in W_hit! So at most min(m2, sum_{i in W_hit} c_i // 2)!
                                    # WHOA!! CHECK THAT UPPER BOUND ON b:
                                    sum_c_hit = sum_c - sum_c_not_hit
                                    b_hi_struct = sum_l_hit + min(m2, sum_c_hit // 2)
                                    b_hi_cap = S - 1 - ub2_lo
                                    b_hi = min(b_hi_struct, b_hi_cap)
                                    # Also b <= rem - u_new_wout
                                    if rem - u_new_wout < b_hi:
                                        b_hi = rem - u_new_wout
                                    if b_hi < b_lo:
                                        continue
                                    # With b in [b_lo, b_hi], max allowed U is at b = b_hi:
                                    U_allowed = rem + (k - h - c_sv) + (delta - 1) * b_hi
                                    if U_allowed < U_lb:
                                        continue
                                    # Feasible!
                                    cfg_survives = True
                                    u_cap = min(U_hi, U_allowed)
                                    if u_cap > best_U_hi_for_cfg:
                                        best_U_hi_for_cfg = u_cap

                if cfg_survives:
                    g_val = S - best_U_hi_for_cfg
                    if g_next is None or g_val < g_next:
                        g_next = g_val
                    if collect_survivors:
                        survivors.append((S, tuple(cur_ls), m2, tuple(cur_cs), U_lb, best_U_hi_for_cfg, g_val))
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

print("=== 1. EVEN-ORDER GENERAL Delta^+ <= 6 (Thm 3.G, e=1) ===")
for d in range(1, 7):
    g_tbl = {k: k + 3 for k in range(d, 7)}
    tot, nsurv, gnext, surv, dt = check_level(d, e=1, delta=6, g_table=g_tbl, is_general=True, collect_survivors=True)
    print(f"  d={d}: total={tot}, surv={nsurv}, g_next={gnext}, t={dt:.2f}s")

print("\n=== 2. ODD-ORDER SINK-FREE GENERAL Delta^+ <= 6 (Thm 3.H, d=1..6, e=0) ===")
for d in range(1, 7):
    g_tbl = {k: k + 2 for k in range(d, 7)}
    step = 0
    while True:
        step += 1
        tot, nsurv, gnext, surv, dt = check_level(d, e=0, delta=6, g_table=g_tbl, is_general=True, collect_survivors=(step <= 5))
        print(f"  d={d} step {step} (g[{d}]={g_tbl[d]}): total={tot}, surv={nsurv}, g_next={gnext}, t={dt:.2f}s")
        if nsurv == 0:
            break
        if gnext is None or gnext <= g_tbl[d]:
            print(f"    STALLED at d={d}! First 5 survivors: {surv[:5]}")
            break
        g_tbl[d] = gnext

print("\n=== 3. EVEN-ORDER ORIENTED Delta^+ <= 7 (Thm 3.1, d=1..4, e=1) ===")
for d in range(1, 5):
    g_tbl = {k: k + 3 for k in range(d, 8)}
    step = 0
    while True:
        step += 1
        tot, nsurv, gnext, surv, dt = check_level(d, e=1, delta=7, g_table=g_tbl, is_general=False, collect_survivors=True)
        print(f"  d={d} step {step} (g[{d}]={g_tbl[d]}): total={tot}, surv={nsurv}, g_next={gnext}, t={dt:.2f}s")
        if nsurv == 0:
            break
        if gnext is None or gnext <= g_tbl[d]:
            print(f"    WALL at d={d}! All survivors:")
            for s in surv:
                print("     ", s)
            break
        g_tbl[d] = gnext
