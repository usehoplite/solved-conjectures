from fractions import Fraction
import sys

try:
    from scipy.optimize import linprog
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False
print("HAS_SCIPY =", HAS_SCIPY)

def solve_lp_even(D_max, use_vtype_rates=False, forbid_w1_v0_d3=False, use_b4_all=False):
    # Variables:
    # If not use_vtype_rates: R_1 .. R_{D_max} (monotone non-increasing? No, let LP choose freely,
    #   and define M_k = max_{j >= k} R_j! So M_1 >= M_2 >= ... >= M_{D_max} >= 0, and M_k >= R_k for all k!)
    # Plus variable t = max c1*(v) over all valid states v!
    # We minimize t! If t < 0 (or t <= 0 with strict-negative witness), WE SEAL Delta^- <= D_max!!
    #
    # State of v: (d_in, k_min, alpha, vtype, d_out)
    # Constraints on valid states:
    # - d_in in 1..D_max
    # - k_min in 1..D_max (min d_in of v's in-neighbors)
    # - if d_in == 1: alpha == k_min; else: 0 <= alpha <= k_min
    # - vtype in {'V0', 'V1'}
    # - if vtype == 'V0': d_out_min = 3 (Lemma B2); if forbid_w1_v0_d3 and d_in == 1: d_out_min = 4
    # - if vtype == 'V1': d_out_min = 1
    # - Since R >= 0, increasing d_out can only decrease c1* (except db drops at d_out=1->2->3),
    #   so we only need to check d_out in {1, 2, 3} (for V1) and {d_out_min} (for V0)!
    #   Wait: if R < 0 is disallowed (R >= 0), checking d_out in {1,2,3} for V1 and {d_out_min} for V0 is EXACT!
    #   Wait: what if R is ALLOWED to be negative?! (i.e. pull charge from out-neighbors!)
    #   No, if R < 0 then large d_out makes -d_out * R arbitrarily positive! So R >= 0 is NECESSARY!
    
    if not HAS_SCIPY:
        return
    
    # Variables: R[1..D_max] (indices 0..D_max-1), M[1..D_max] (indices D_max..2*D_max-1), t (index 2*D_max)
    # Wait: if use_vtype_rates: R[k, V0] and R[k, V1], and M[k] >= R[k, V0], R[k, V1], M[k+1]!
    if not use_vtype_rates:
        nvars = 2 * D_max + 1
        def idx_R(k, vt=None): return k - 1
        def idx_M(k): return D_max + k - 1
        idx_t = 2 * D_max
    else:
        nvars = 3 * D_max + 1
        def idx_R(k, vt): return (k - 1) if vt == 'V0' else (D_max + k - 1)
        def idx_M(k): return 2 * D_max + k - 1
        idx_t = 3 * D_max

    A_ub = []
    b_ub = []
    # Constraints: R_k <= M_k, M_{k+1} <= M_k
    for k in range(1, D_max + 1):
        if not use_vtype_rates:
            row = [0.0] * nvars
            row[idx_R(k)] = 1.0
            row[idx_M(k)] = -1.0
            A_ub.append(row); b_ub.append(0.0)
        else:
            for vt in ['V0', 'V1']:
                row = [0.0] * nvars
                row[idx_R(k, vt)] = 1.0
                row[idx_M(k)] = -1.0
                A_ub.append(row); b_ub.append(0.0)
        if k < D_max:
            row = [0.0] * nvars
            row[idx_M(k + 1)] = 1.0
            row[idx_M(k)] = -1.0
            A_ub.append(row); b_ub.append(0.0)

    # State constraints: c0* + d_in * M[k_min] - d_out * R[d_in, vt] - t <= 0
    states = []
    for d_in in range(1, D_max + 1):
        for k_min in range(1, D_max + 1):
            a_max = k_min
            # Worst alpha is a_max! (Wait: since alpha only adds +alpha, alpha = k_min is always worst!)
            alpha = a_max
            for vt in ['V0', 'V1']:
                if vt == 'V0':
                    d_outs = [4 if (forbid_w1_v0_d3 and d_in == 1) else 3]
                else:
                    d_outs = [1, 2, 3]
                for d_out in d_outs:
                    c0 = alpha - d_in - (3 if vt == 'V0' else 4)
                    db = 3 if d_out == 1 else (1 if (d_out == 2 and (use_b4_all or d_in <= 4)) else 0)
                    c0s = c0 - db
                    row = [0.0] * nvars
                    row[idx_M(k_min)] = float(d_in)
                    row[idx_R(d_in, vt)] = -float(d_out)
                    row[idx_t] = -1.0
                    A_ub.append(row)
                    b_ub.append(float(-c0s))
                    states.append((d_in, k_min, alpha, vt, d_out, c0s))

    c = [0.0] * nvars
    c[idx_t] = 1.0
    bounds = [(0.0, None)] * (nvars - 1) + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
    print(f"EVEN D_max={D_max} (vt_rates={use_vtype_rates}, no_w1v0d3={forbid_w1_v0_d3}): status={res.status}, min_t={res.fun:.6f}")
    if res.success:
        if not use_vtype_rates:
            R_vals = [round(res.x[idx_R(k)], 4) for k in range(1, D_max + 1)]
            print("  R =", R_vals)
        else:
            R0 = [round(res.x[idx_R(k, 'V0')], 4) for k in range(1, D_max + 1)]
            R1 = [round(res.x[idx_R(k, 'V1')], 4) for k in range(1, D_max + 1)]
            print("  R_V0 =", R0)
            print("  R_V1 =", R1)

def solve_lp_odd(D_max, use_vtype_rates=False):
    # Odd SF (e = 0):
    # - d_in in 1..D_max
    # - V0: d_out_min = 2 if alpha > 1 else 1! (Wait: on odd SF, if v in V0 and d_out == 1, N^+(v)={w},
    #   every s in S_v has N^-(s)={w} and N^+(s)={v} -> exact out-twins! IMPOSSIBLE!
    #   WAIT A SECOND!! On odd SF, can v in V0 have d_out == 1?!
    #   NO!! Even on ODD n, if v in V0 and d_out == 1, then |S_v| >= 3, and EVERY s in S_v has
    #   N^-(s) = {w} and N^+(s) = {v} (since oriented, sink-free, and v in V0 => N^+(s) <= {v, w} \ {w} = {v})!
    #   So ALL >= 3 vertices of S_v are EXACT TWINS (same N^- AND same N^+)!!
    #   And by Lane 146 Thm 2.1 (or simple odd-n twin exclusion? Wait: does odd-n forbid 3 exact twins? YES!
    #   In fact, 2 exact twins s1, s2 with N^-(s1)=N^-(s2) & N^+(s1)=N^+(s2) — wait, check odd n!
    #   On odd n, 2 exact twins are NOT forbidden by D-{s1}, wait: on odd n, N^-(s)={w} & N^+(s)={v} means
    #   s1 -> v -> w -> s1, and if v in V0, s1..s3 are in S_rem(v), so they CANNOT hit v by... wait,
    #   if s1 -> v, then in D - {s1, s2} (even order n-2!), wait: we'll check odd-n V0 d_out=1 carefully!)
    # Let's test BOTH d_out_min(V0)=1 (with alpha<=1) and d_out_min(V0)=2!
    if not HAS_SCIPY:
        return
    if not use_vtype_rates:
        nvars = 2 * D_max + 1
        def idx_R(k, vt=None): return k - 1
        def idx_M(k): return D_max + k - 1
        idx_t = 2 * D_max
    else:
        nvars = 3 * D_max + 1
        def idx_R(k, vt): return (k - 1) if vt == 'V0' else (D_max + k - 1)
        def idx_M(k): return 2 * D_max + k - 1
        idx_t = 3 * D_max

    A_ub = []
    b_ub = []
    for k in range(1, D_max + 1):
        if not use_vtype_rates:
            row = [0.0] * nvars
            row[idx_R(k)] = 1.0; row[idx_M(k)] = -1.0
            A_ub.append(row); b_ub.append(0.0)
        else:
            for vt in ['V0', 'V1']:
                row = [0.0] * nvars
                row[idx_R(k, vt)] = 1.0; row[idx_M(k)] = -1.0
                A_ub.append(row); b_ub.append(0.0)
        if k < D_max:
            row = [0.0] * nvars
            row[idx_M(k + 1)] = 1.0; row[idx_M(k)] = -1.0
            A_ub.append(row); b_ub.append(0.0)

    for d_in in range(1, D_max + 1):
        for k_min in range(1, D_max + 1):
            alpha = k_min
            for vt in ['V0', 'V1']:
                if vt == 'V0':
                    d_outs = [2] if alpha > 1 else [1, 2]
                else:
                    d_outs = [1, 2]
                for d_out in d_outs:
                    c0 = alpha - d_in - (2 if vt == 'V0' else 3)
                    db = 0
                    # On odd SF, L1* kill shot gives db >= 1 for d_in=1, V1, d_out=1? Let's test without first!
                    c0s = c0 - db
                    row = [0.0] * nvars
                    row[idx_M(k_min)] = float(d_in)
                    row[idx_R(d_in, vt)] = -float(d_out)
                    row[idx_t] = -1.0
                    A_ub.append(row); b_ub.append(float(-c0s))
    c = [0.0] * nvars
    c[idx_t] = 1.0
    bounds = [(0.0, None)] * (nvars - 1) + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
    print(f"ODD SF D_max={D_max} (vt_rates={use_vtype_rates}): status={res.status}, min_t={res.fun:.6f}")
    if res.success and not use_vtype_rates:
        print("  R =", [round(res.x[idx_R(k)], 4) for k in range(1, D_max + 1)])

for D in [8, 9, 10, 11, 12]:
    solve_lp_even(D, use_vtype_rates=False, forbid_w1_v0_d3=False)
    solve_lp_even(D, use_vtype_rates=True, forbid_w1_v0_d3=False)
    solve_lp_even(D, use_vtype_rates=True, forbid_w1_v0_d3=True)

print()
for D in [6, 7]:
    solve_lp_odd(D, use_vtype_rates=False)
    solve_lp_odd(D, use_vtype_rates=True)
