from fractions import Fraction

def solve_minimax_lp(A_rows):
    """
    Solve:
        min  t
        s.t. sum_j A_rows[i][j] * w_j <= t   for all i = 0..m-1
             sum_j w_j = 1
             w_j >= 0
    Returns (t_opt, w_opt) as exact Fractions.
    Uses exact Phase I / Phase II Simplex with Bland's rule on dual or primal.
    Actually, since A_rows[i][j] >= 0 and max_j A_rows[i][j] > 0:
    Substitute y_j = w_j / t (>= 0). Then:
        max  sum_j y_j   (= 1/t)
        s.t. sum_j A_rows[i][j] * y_j <= 1   for all i = 0..m-1
             y_j >= 0
    That's ALREADY in standard feasible tableau form with y = 0, slacks s = 1 >= 0!
    """
    m = len(A_rows)
    n = len(A_rows[0])
    # Tableau: rows 0..m-1 are constraints, row m is objective (maximize sum y_j => minimize -sum y_j)
    # Columns: 0..n-1 are y_j, n..n+m-1 are slacks s_i, n+m is RHS
    num_vars = n + m
    T = []
    for i in range(m):
        row = [Fraction(x) for x in A_rows[i]] + [Fraction(1 if k == i else 0) for k in range(m)] + [Fraction(1)]
        T.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    T.append(obj)
    basis = [n + i for i in range(m)]

    while True:
        # Bland's rule: first column with obj[c] < 0
        enter = None
        for c in range(num_vars):
            if T[m][c] < 0:
                enter = c
                break
        if enter is None:
            break
        # Minimum ratio test with Bland's tie-breaking on basis[r]
        leave = None
        best_ratio = None
        for r in range(m):
            a = T[r][enter]
            if a > 0:
                ratio = T[r][num_vars] / a
                if leave is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave is not None, "Unbounded LP"
        # Pivot on (leave, enter)
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(m + 1):
            if r != leave and T[r][enter] != 0:
                fac = T[r][enter]
                T[r] = [T[r][c] - fac * T[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter

    y = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            y[basis[r]] = T[r][num_vars]
    sum_y = sum(y)
    t_opt = Fraction(1) / sum_y
    w_opt = [yi * t_opt for yi in y]
    return t_opt, w_opt

if __name__ == "__main__":
    # Quick sanity test on C_3
    A = [[1,1,0],[0,1,1],[1,0,1]]
    t, w = solve_minimax_lp(A)
    print("C3:", t, w)
    assert t == Fraction(2, 3)
