def simplex_min(c, A_ub, b_ub):
    m = len(A_ub)
    n = len(c)
    SHIFT = 20.0
    T = []
    rhs = []
    for i in range(m):
        row = list(A_ub[i])
        r = b_ub[i] + SHIFT * row[-1]
        T.append(row)
        rhs.append(r)
    art_rows = [i for i in range(m) if rhs[i] < -1e-12]
    k = len(art_rows)
    total_cols = n + m + k
    tab = [[0.0] * (total_cols + 1) for _ in range(m + 1)]
    basis = [0] * m
    art_idx = 0
    for i in range(m):
        if rhs[i] < -1e-12:
            for j in range(n): tab[i][j] = -T[i][j]
            tab[i][n + i] = -1.0
            col_a = n + m + art_idx
            tab[i][col_a] = 1.0
            tab[i][total_cols] = -rhs[i]
            basis[i] = col_a
            art_idx += 1
        else:
            for j in range(n): tab[i][j] = T[i][j]
            tab[i][n + i] = 1.0
            tab[i][total_cols] = rhs[i]
            basis[i] = n + i

    def pivot(r, col):
        piv = tab[r][col]
        inv = 1.0 / piv
        row_r = tab[r]
        for j in range(total_cols + 1):
            row_r[j] *= inv
        for i in range(m + 1):
            if i != r and abs(tab[i][col]) > 1e-13:
                f = tab[i][col]
                row_i = tab[i]
                for j in range(total_cols + 1):
                    row_i[j] -= f * row_r[j]
        basis[r] = col

    def run_simplex(max_col):
        for _ in range(10000):
            col = -1
            best_rc = -1e-9
            for j in range(max_col):
                if tab[m][j] < best_rc:
                    best_rc = tab[m][j]
                    col = j
            if col == -1:
                return True
            row = -1
            best_ratio = 1e30
            for i in range(m):
                if tab[i][col] > 1e-9:
                    ratio = tab[i][total_cols] / tab[i][col]
                    if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and (row == -1 or basis[i] < basis[row])):
                        best_ratio = ratio
                        row = i
            if row == -1:
                return False
            pivot(row, col)
        return False

    for j in range(k):
        tab[m][n + m + j] = 1.0
    for i in range(m):
        if basis[i] >= n + m:
            for j in range(total_cols + 1):
                tab[m][j] -= tab[i][j]
    run_simplex(total_cols)
    if abs(tab[m][total_cols]) > 1e-5:
        return None, None
    tab[m] = [0.0] * (total_cols + 1)
    for j in range(n):
        tab[m][j] = c[j]
    for i in range(m):
        if basis[i] < n and abs(c[basis[i]]) > 1e-12:
            f = c[basis[i]]
            for j in range(total_cols + 1):
                tab[m][j] -= f * tab[i][j]
    ok = run_simplex(n + m)
    if not ok:
        return None, None
    x = [0.0] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][total_cols]
    x[-1] -= SHIFT
    return x[-1], x

def solve_lp_even(D_max, use_vtype_rates=False, forbid_w1_v0_d3=False):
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
            row = [0.0] * nvars; row[idx_R(k)] = 1.0; row[idx_M(k)] = -1.0
            A_ub.append(row); b_ub.append(0.0)
        else:
            for vt in ['V0', 'V1']:
                row = [0.0] * nvars; row[idx_R(k, vt)] = 1.0; row[idx_M(k)] = -1.0
                A_ub.append(row); b_ub.append(0.0)
        if k < D_max:
            row = [0.0] * nvars; row[idx_M(k + 1)] = 1.0; row[idx_M(k)] = -1.0
            A_ub.append(row); b_ub.append(0.0)

    for d_in in range(1, D_max + 1):
        for k_min in range(1, D_max + 1):
            alpha = k_min
            for vt in ['V0', 'V1']:
                if vt == 'V0':
                    d_outs = [4 if (forbid_w1_v0_d3 and d_in == 1) else 3]
                else:
                    d_outs = [1, 2, 3]
                for d_out in d_outs:
                    c0 = alpha - d_in - (3 if vt == 'V0' else 4)
                    db = 3 if d_out == 1 else (1 if (d_out == 2 and d_in <= 4) else 0)
                    c0s = c0 - db
                    row = [0.0] * nvars
                    row[idx_M(k_min)] = float(d_in)
                    row[idx_R(d_in, vt)] = -float(d_out)
                    row[idx_t] = -1.0
                    A_ub.append(row); b_ub.append(float(-c0s))

    c = [0.0] * nvars; c[idx_t] = 1.0
    val, x = simplex_min(c, A_ub, b_ub)
    print(f"EVEN D_max={D_max} (vt={int(use_vtype_rates)}, no_w1v0d3={int(forbid_w1_v0_d3)}): min_t={val:.6f}")
    if not use_vtype_rates:
        print("  R =", [round(x[idx_R(k)], 4) for k in range(1, D_max + 1)])
    else:
        print("  R_V0 =", [round(x[idx_R(k, 'V0')], 4) for k in range(1, D_max + 1)])
        print("  R_V1 =", [round(x[idx_R(k, 'V1')], 4) for k in range(1, D_max + 1)])

def solve_lp_odd(D_max, use_vtype_rates=False):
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
            row = [0.0] * nvars; row[idx_R(k)] = 1.0; row[idx_M(k)] = -1.0
            A_ub.append(row); b_ub.append(0.0)
        else:
            for vt in ['V0', 'V1']:
                row = [0.0] * nvars; row[idx_R(k, vt)] = 1.0; row[idx_M(k)] = -1.0
                A_ub.append(row); b_ub.append(0.0)
        if k < D_max:
            row = [0.0] * nvars; row[idx_M(k + 1)] = 1.0; row[idx_M(k)] = -1.0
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
                    c0s = c0
                    row = [0.0] * nvars
                    row[idx_M(k_min)] = float(d_in)
                    row[idx_R(d_in, vt)] = -float(d_out)
                    row[idx_t] = -1.0
                    A_ub.append(row); b_ub.append(float(-c0s))
    c = [0.0] * nvars; c[idx_t] = 1.0
    val, x = simplex_min(c, A_ub, b_ub)
    print(f"ODD SF D_max={D_max} (vt={int(use_vtype_rates)}): min_t={val:.6f}")
    if not use_vtype_rates:
        print("  R =", [round(x[idx_R(k)], 4) for k in range(1, D_max + 1)])

for D in [8, 9, 10, 11]:
    solve_lp_even(D, use_vtype_rates=False, forbid_w1_v0_d3=False)
    solve_lp_even(D, use_vtype_rates=True, forbid_w1_v0_d3=True)
print()
for D in [6, 7]:
    solve_lp_odd(D, use_vtype_rates=False)
    solve_lp_odd(D, use_vtype_rates=True)
