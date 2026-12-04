from fractions import Fraction

# All 10 exact 9-vertex-critical oriented Delta^- <= 3 digraphs
ALL_10_CRIT = [
    ("Case1_#1_3reg", [416, 200, 336, 261, 131, 70, 25, 44, 50]),
    ("Case1_#2_3reg", [416, 200, 336, 261, 67, 134, 41, 28, 50]),
    ("Case1_#3_3reg", [352, 200, 400, 133, 35, 262, 44, 81, 26]),
    ("Case1_#4_3reg", [208, 276, 352, 69, 392, 19, 162, 14, 41]),
    ("Case1_#5_3reg", [208, 276, 104, 321, 392, 19, 162, 14, 37]),
    ("Case1_#6_3reg", [400, 196, 104, 321, 266, 19, 161, 28, 38]),
    ("Case1_#7_3reg", [208, 388, 104, 321, 266, 19, 162, 28, 37]),
    ("Case1_#8_223333344", [96, 20, 208, 385, 296, 204, 266, 19, 39]),
    ("Case1_#9_233333334", [144, 336, 74, 193, 168, 7, 289, 262, 60]),
    ("Case2_#1_m26", [72, 132, 144, 96, 130, 65, 278, 297, 63]),
]

def all_qks(n, adj):
    all_mask = (1 << n) - 1
    res = []
    for Q in range(1, 1 << n):
        nplus = 0
        cur = Q
        while cur:
            lb = cur & -cur
            v = lb.bit_length() - 1
            cur ^= lb
            nplus |= adj[v]
        if nplus & Q:
            continue
        r1 = Q | nplus
        r2 = r1
        cur = nplus
        while cur:
            lb = cur & -cur
            v = lb.bit_length() - 1
            cur ^= lb
            r2 |= adj[v]
        if r2 == all_mask:
            res.append((Q, r1))
    return res

def find_2_cover(n, qks):
    all_mask = (1 << n) - 1
    for i in range(len(qks)):
        Q1, C1 = qks[i]
        for j in range(i + 1, len(qks)):
            Q2, C2 = qks[j]
            if (Q1 & Q2) == 0 and (C1 | C2) == all_mask:
                return (Q1, Q2)
    return None

def exact_strongsim_beta(n, qks):
    """
    Maximize beta subject to:
      sum_j x_j = 1, x_j >= 0
      sum_{j: v in C_j} x_j >= beta   for all v in 0..n-1
    Solved via exact Fraction two-phase simplex (minimize -beta).
    Actually: minimize sum_j y_j subject to sum_{j: v in C_j} y_j >= 1, y_j >= 0;
    then beta* = 1 / min(sum y_j)!!
    That's a pure covering LP with 9 constraints, super fast in exact Fraction!
    """
    # Dual of min sum y_j s.t. A y >= 1, y >= 0:
    # max sum_{v=0}^{n-1} w_v s.t. sum_{v in C_j} w_v <= 1, w_v >= 0!
    # Wait: solving the DUAL has only n=9 variables w_0..w_8 and m=#QKs constraints,
    # OR solving the PRIMAL has m=#QKs variables and n=9 constraints (9x(m+10) tableau!).
    # Let's solve the PRIMAL via exact two-phase simplex with Bland's rule!
    # Deduplicate identical coverage masks C_j first!
    covs = sorted(set(c for _, c in qks))
    m = len(covs)
    # Variables: y_0..y_{m-1} (cols 0..m-1), surplus s_0..s_{n-1} (cols m..m+n-1),
    # artificial a_0..a_{n-1} (cols m+n..m+2n-1), RHS at last col.
    # Row i (0..n-1): sum_{j: i in C_j} y_j - s_i + a_i = 1
    ncols = m + 2 * n
    tab = []
    for i in range(n):
        row = [Fraction(0)] * (ncols + 1)
        for j in range(m):
            if (covs[j] >> i) & 1:
                row[j] = Fraction(1)
        row[m + i] = Fraction(-1)
        row[m + n + i] = Fraction(1)
        row[ncols] = Fraction(1)
        tab.append(row)
    basis = [m + n + i for i in range(n)]

    def pivot(pr, pc):
        pv = tab[pr][pc]
        tab[pr] = [x / pv for x in tab[pr]]
        for r in range(len(tab)):
            if r != pr and tab[r][pc] != 0:
                f = tab[r][pc]
                tab[r] = [tab[r][c] - f * tab[pr][c] for c in range(len(tab[r]))]
        basis[pr] = pc

    def run_simplex(obj, active_cols):
        # Append objective row: minimize sum obj[c]*x_c -> reduced costs c_j - c_B B^{-1} A_j
        # Store -obj in last row? Let's maintain reduced cost row directly:
        # rc[c] = obj[c] - sum_i obj[basis[i]] * tab[i][c]
        # Enter smallest index c < active_cols with rc[c] < 0 (Bland's rule)
        while True:
            rc = [Fraction(0)] * (ncols + 1)
            for c in range(active_cols):
                v = obj[c]
                for i in range(n):
                    v -= obj[basis[i]] * tab[i][c]
                rc[c] = v
            pc = -1
            for c in range(active_cols):
                if rc[c] < 0:
                    pc = c
                    break
            if pc == -1:
                break
            # Ratio test (Bland's tie-break on basis[i])
            pr = -1
            best_ratio = None
            for i in range(n):
                if tab[i][pc] > 0:
                    ratio = tab[i][ncols] / tab[i][pc]
                    if pr == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pr]):
                        best_ratio = ratio
                        pr = i
            assert pr != -1
            pivot(pr, pc)
        return sum(obj[basis[i]] * tab[i][ncols] for i in range(n))

    # Phase 1: minimize sum a_i
    obj1 = [Fraction(0)] * ncols
    for i in range(n):
        obj1[m + n + i] = Fraction(1)
    p1 = run_simplex(obj1, ncols)
    assert p1 == 0
    # Drive out any artificials still in basis (if any)
    for i in range(n):
        if basis[i] >= m + n:
            for c in range(m + n):
                if tab[i][c] != 0:
                    pivot(i, c)
                    break
    # Phase 2: minimize sum y_j over cols 0..m+n-1
    obj2 = [Fraction(0)] * ncols
    for j in range(m):
        obj2[j] = Fraction(1)
    val = run_simplex(obj2, m + n)
    return Fraction(1) / val

print("=== Exact Fraction StrongSim for ALL 10 9-Vertex-Critical Oriented Delta^- <= 3 Digraphs ===")
min_beta = Fraction(1)
for name, adj in ALL_10_CRIT:
    qks = all_qks(9, adj)
    cov2 = find_2_cover(9, qks)
    beta = exact_strongsim_beta(9, qks)
    min_beta = min(min_beta, beta)
    # Also verify Circ(9, {1, 4, 6}) isomorphism? Check out-degs and #QKs
    print(f"  {name:20s}: #QKs={len(qks):2d}, 2-Cover={cov2 is not None}, exact beta = {beta} ({float(beta):.4f})")
print(f"MINIMUM exact beta across ALL 10 9-vertex-critical classes: {min_beta} ({float(min_beta):.4f})")
