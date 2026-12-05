from fractions import Fraction
from check_k2k1_thm31 import kings, unreached, alpha_le_2, is_sf, all_qks, generate_remaining_k2k1

def solve_jss_exact(n, adj, qks=None):
    """
    Exact Fraction simplex solver for max t s.t.:
      sum_Q x_Q = 1, x_Q >= 0
      for each v: sum_{Q ni v} x_Q <= 1 - t   (Wait: JSS is Pr[v in Q] <= 1/2 and Pr[v in N^+[Q]] >= 1/2)
      Let's solve: max t s.t.
        sum_Q x_Q = 1, x_Q >= 0
        for each v: sum_{Q: v in N^+[Q]} x_Q >= t
        for each v: sum_{Q: v in Q} x_Q <= 1 - t
    Wait: standard JSS t*: Pr[v in Q] <= 1 - t and Pr[v in N^+[Q]] >= t. At t = 1/2, both are 1/2!
    """
    if qks is None:
        qks = all_qks(n, adj)
    m = len(qks)
    # Precompute bitmasks
    q_masks = []
    cov_masks = []
    for q in qks:
        qm = 0
        cm = 0
        for u in q:
            qm |= (1 << u)
            cm |= (1 << u) | adj[u]
        q_masks.append(qm)
        cov_masks.append(cm)

    # Variables: x_0..x_{m-1} >= 0, t >= 0 (unrestricted? t>=0 is fine since t=0 feasible)
    # Constraints (2n inequalities + 1 equality):
    # For v in 0..n-1:
    #   -sum_{v in N^+[Q]} x_Q + t <= 0
    #    sum_{v in Q} x_Q + t <= 1
    # Equality: sum_Q x_Q = 1
    # Wait: eliminate x_{m-1} = 1 - sum_{j=0}^{m-2} x_j? Easier: two-phase simplex!
    # Actually, let's solve the standard form directly with Phase I + Phase II in Fraction.
    num_vars = m + 1  # x_0..x_{m-1}, t
    # Rows:
    # 0..n-1:  t - sum_{v in N^+[Q]} x_Q + s_v = 0
    # n..2n-1: t + sum_{v in Q} x_Q + s_{n+v} = 1
    # 2n:      sum x_Q = 1  (artificial a_0)
    # Wait: row 0..n-1 has RHS 0, row n..2n-1 has RHS 1, row 2n has RHS 1.
    # Even better: start with x_0 = 1, x_j = 0 (j>0), t = 0!
    # Check if x_0=1, t=0 is feasible for all 2n+1 rows:
    #   row v (0..n-1): -I[v in N^+[Q_0]] + 0 <= 0  (TRUE! slack = I[v in N^+[Q_0]] >= 0)
    #   row n+v:         I[v in Q_0] + 0 <= 1        (TRUE! slack = 1 - I[v in Q_0] >= 0)
    #   row 2n:          sum x_Q = 1                 (TRUE!)
    # YES!! Substituting x_0 = 1 - sum_{j=1}^{m-1} x_j gives an IMMEDIATELY FEASIBLE basic solution (all slacks >= 0) with NO Phase I needed!!
    # Let's double check!
    # Variables: u_0..u_{m-2} (= x_1..x_{m-1}), t, plus 2n+1 slacks (last slack is x_0 = 1 - sum u_j >= 0)!
    # Total non-basic vars = m (u_0..u_{m-2}, t), basic vars = 2n + 1 (slacks + x_0).
    # Let's build tableau: rows = 2n + 1, cols = m + (2n+1) + 1 (last col is RHS).
    # Actually, dictionary form (rows = basic, cols = non-basic) is super clean and fast!
    nb = list(range(m))  # 0..m-2 are x_1..x_{m-1}; m-1 is t
    # basic vars: m .. m + 2n (m..m+n-1 are cov slacks, m+n..m+2n-1 are in slacks, m+2n is x_0)
    B = [m + i for i in range(2 * n + 1)]
    # Tableau T[i][j] represents: basic[i] = rhs[i] - sum_j T[i][j] * nb[j]
    # Objective: z = obj_val + sum_j c[j] * nb[j], maximize z = t.
    T = []
    rhs = []
    # Row 0..n-1: s_v = (I[v in cov0]) - sum_{j=1}^{m-1} (I[v in cov0] - I[v in cov_j]) x_j - t
    for v in range(n):
        c0 = 1 if (cov_masks[0] >> v) & 1 else 0
        row = []
        for j in range(1, m):
            cj = 1 if (cov_masks[j] >> v) & 1 else 0
            row.append(Fraction(c0 - cj))
        row.append(Fraction(1))  # coeff of t
        T.append(row)
        rhs.append(Fraction(c0))
    # Row n..2n-1: s_{n+v} = (1 - I[v in q0]) - sum_{j=1}^{m-1} (I[v in q_j] - I[v in q0]) x_j - t
    for v in range(n):
        q0 = 1 if (q_masks[0] >> v) & 1 else 0
        row = []
        for j in range(1, m):
            qj = 1 if (q_masks[j] >> v) & 1 else 0
            row.append(Fraction(qj - q0))
        row.append(Fraction(1))  # coeff of t
        T.append(row)
        rhs.append(Fraction(1 - q0))
    # Row 2n: x_0 = 1 - sum_{j=1}^{m-1} x_j
    row = [Fraction(1)] * (m - 1) + [Fraction(0)]
    T.append(row)
    rhs.append(Fraction(1))

    c = [Fraction(0)] * (m - 1) + [Fraction(1)]
    obj = Fraction(0)

    # Bland's rule simplex
    num_rows = 2 * n + 1
    num_nb = m
    while True:
        # Entering variable: smallest var id among nb with c[j] > 0
        enter = -1
        best_id = 10**9
        for j in range(num_nb):
            if c[j] > 0 and nb[j] < best_id:
                best_id = nb[j]
                enter = j
        if enter == -1:
            break
        # Leaving variable: min ratio rhs[i] / T[i][enter] for T[i][enter] > 0 (tie-break smallest B[i])
        leave = -1
        best_ratio = None
        for i in range(num_rows):
            a = T[i][enter]
            if a > 0:
                ratio = rhs[i] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and B[i] < B[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            raise RuntimeError("Unbounded LP")
        # Pivot (leave, enter)
        piv = T[leave][enter]
        # Update leaving row
        inv_piv = Fraction(1) / piv
        rhs[leave] *= inv_piv
        for j in range(num_nb):
            if j != enter:
                T[leave][j] *= inv_piv
        T[leave][enter] = inv_piv
        # Update other rows
        for i in range(num_rows):
            if i == leave:
                continue
            factor = T[i][enter]
            if factor != 0:
                rhs[i] -= factor * rhs[leave]
                for j in range(num_nb):
                    if j != enter:
                        T[i][j] -= factor * T[leave][j]
                T[i][enter] = -factor * inv_piv
        # Update objective
        cf = c[enter]
        if cf != 0:
            obj += cf * rhs[leave]
            for j in range(num_nb):
                if j != enter:
                    c[j] -= cf * T[leave][j]
            c[enter] = -cf * inv_piv
        B[leave], nb[enter] = nb[enter], B[leave]

    return obj

def main():
    insts = generate_remaining_k2k1(100, seed=42)
    # Check exact JSS on the 6 escapers AND check if restricting to QKs of size <= 2 using {x}, {x,0}, {z1}, {z1,y}, {z2}, etc. suffices
    escapers = []
    for idx, (n, adj, b0, b1, b2, ks, U01, U02) in enumerate(insts):
        no_A1_ok = any(
            all(((adj[z1] >> k) & 1) or ((adj[k] >> z1) & 1) for k in ks if k != z1)
            for z1 in U01
        )
        if not no_A1_ok:
            escapers.append((idx, n, adj, b0, b1, b2, ks, U01, U02))
    print(f"Checking exact JSS on {len(escapers)} remaining escapers (N1 != empty):")
    for idx, n, adj, b0, b1, b2, ks, U01, U02 in escapers:
        t_star = solve_jss_exact(n, adj)
        # Check which QKs exist and check if z1 in U01 has {z1, y} for y in N1
        qks = all_qks(n, adj)
        print(f"  Escaper #{idx}: n={n}, B=({b0},{b1},{b2}), K={ks}, U01={U01}, U02={U02}, |QKs|={len(qks)}, exact JSS t*={t_star}")

    # Also check: in ALL 100 instances, does EVERY b in {b1, b2} have a v*-avoiding QK? No, we saw no_qk_1=50!
    # Check how often U(b1) = {v*} or U(b2) = {v*}!
    u1_eq_1 = 0
    u2_eq_1 = 0
    both_eq_1_same = 0
    for idx, (n, adj, b0, b1, b2, ks, U01, U02) in enumerate(insts):
        U1 = set(unreached(n, adj, b1))
        U2 = set(unreached(n, adj, b2))
        if len(U1) == 1:
            u1_eq_1 += 1
        if len(U2) == 1:
            u2_eq_1 += 1
        if len(U1) == 1 and U1 == U2:
            both_eq_1_same += 1
    print(f"\nAcross 100 remaining-subcase K2+K1: |U(b1)|=1: {u1_eq_1}, |U(b2)|=1: {u2_eq_1}, U(b1)=U(b2)={{v*}}: {both_eq_1_same}")

if __name__ == "__main__":
    main()
