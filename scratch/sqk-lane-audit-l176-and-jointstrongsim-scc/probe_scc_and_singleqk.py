import itertools, random
from fractions import Fraction

def exact_joint_strong_sim_lp(n, qks, closed_out):
    """
    Maximize t s.t.
      sum_j p_j = 1, p_j >= 0
      for all v: sum_j (1/2 - I[v in Q_j]) p_j >= t
      for all v: sum_j (I[v in N+[Q_j]] - 1/2) p_j >= t
    Shift s = t + 1 >= 0 (t >= -1/2 => s >= 1/2):
      sum_j p_j = 1
      for all v: sum_j (I[v in Q_j] - 1/2) p_j + s + slack_v = 1
      for all v: sum_j (1/2 - I[v in N+[Q_j]]) p_j + s + slack_{n+v} = 1
    Maximize s (minimize -s).
    Only row 0 needs an artificial variable (or just pick p_0 = 1 as initial basic variable!).
    Wait: if p_0 = 1, s = 0, then slack_v = 1 - (I[v in Q_0] - 1/2) >= 1/2 > 0!
    SO NO PHASE 1 IS EVEN NEEDED!! p_0, slack_0..slack_{2n-1} is an IMMEDIATELY FEASIBLE BASIS!
    """
    m = len(qks)
    if m == 0:
        return Fraction(-1), None, None
    rows = 2 * n + 1
    n_slacks = 2 * n
    total_vars = m + 1 + n_slacks # cols: 0..m-1 (p), m (s), m+1..m+2n (slacks)

    tab = [[Fraction(0)] * (total_vars + 1) for _ in range(rows + 1)]
    # Row 0: sum p_j = 1
    for j in range(m):
        tab[0][j] = Fraction(1)
    tab[0][-1] = Fraction(1)

    for v in range(n):
        r1 = 1 + v
        for j, q in enumerate(qks):
            tab[r1][j] = Fraction(1, 2) if ((q >> v) & 1) else Fraction(-1, 2)
        tab[r1][m] = Fraction(1)
        tab[r1][m + 1 + v] = Fraction(1)
        tab[r1][-1] = Fraction(1)

        r2 = 1 + n + v
        for j, co in enumerate(closed_out):
            tab[r2][j] = Fraction(-1, 2) if ((co >> v) & 1) else Fraction(1, 2)
        tab[r2][m] = Fraction(1)
        tab[r2][m + 1 + n + v] = Fraction(1)
        tab[r2][-1] = Fraction(1)

    # Objective: minimize -s
    tab[rows][m] = Fraction(-1)

    # Initial basis: p_0 in row 0, slacks in rows 1..2n
    basis = [0] + [m + 1 + k for k in range(2 * n)]
    # Eliminate p_0 from rows 1..2n
    for r in range(1, rows):
        f = tab[r][0]
        if f != 0:
            for c in range(total_vars + 1):
                tab[r][c] -= f * tab[0][c]

    def pivot(pr, pc):
        pv = tab[pr][pc]
        row_p = tab[pr]
        for c in range(total_vars + 1):
            row_p[c] /= pv
        for r in range(rows + 1):
            if r == pr:
                continue
            f = tab[r][pc]
            if f != 0:
                row_r = tab[r]
                for c in range(total_vars + 1):
                    row_r[c] -= f * row_p[c]
        basis[pr] = pc

    while True:
        pc = -1
        for c in range(total_vars):
            if tab[rows][c] < 0:
                pc = c
                break
        if pc == -1:
            break
        pr = -1
        best_ratio = None
        for r in range(rows):
            a = tab[r][pc]
            if a > 0:
                ratio = tab[r][-1] / a
                if pr == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[pr]):
                    pr = r
                    best_ratio = ratio
        assert pr != -1, "Unbounded LP!"
        pivot(pr, pc)

    s_val = tab[rows][-1]
    t_val = s_val - Fraction(1)
    p = [Fraction(0)] * m
    for r in range(rows):
        if basis[r] < m:
            p[basis[r]] = tab[r][-1]
    a = [tab[rows][m + 1 + v] for v in range(n)]
    b = [tab[rows][m + 1 + n + v] for v in range(n)]
    return t_val, p, (a, b)

def get_b_relaxed_qks(n, out_mask, B_mask):
    full = (1 << n) - 1
    need = full ^ B_mask
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (out_mask[u] >> v) & 1:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
    qks = []
    closed_out = []
    def dfs(u, q, blocked):
        if u == n:
            n1 = 0
            tmp = q
            while tmp:
                lsb = tmp & -tmp
                idx = lsb.bit_length() - 1
                n1 |= out_mask[idx]
                tmp ^= lsb
            co = q | n1
            n2 = 0
            tmp = n1
            while tmp:
                lsb = tmp & -tmp
                idx = lsb.bit_length() - 1
                n2 |= out_mask[idx]
                tmp ^= lsb
            if ((co | n2) & need) == need:
                qks.append(q)
                closed_out.append(co)
            return
        dfs(u + 1, q, blocked)
        if not ((blocked >> u) & 1):
            dfs(u + 1, q | (1 << u), blocked | adj[u] | (1 << u))
    dfs(0, 0, 0)
    return qks, closed_out

rng = random.Random(42)
fails = 0
total = 0
first_ce = None
for nC in [3, 4, 5, 6]:
    for trial in range(300):
        out = [0] * nC
        for i in range(nC):
            out[i] |= 1 << ((i + 1) % nC)
        p_arc = rng.choice([0.1, 0.2, 0.3, 0.5])
        for u in range(nC):
            for v in range(nC):
                if u != v and rng.random() < p_arc:
                    out[u] |= 1 << v
        kA = rng.randint(1, nC - 1)
        A = set(rng.sample(range(nC), kA))
        R = [v for v in range(nC) if v not in A]
        idx_map = {v: i for i, v in enumerate(R)}
        nR = len(R)
        out_H = [0] * nR
        for v in R:
            for w in R:
                if (out[v] >> w) & 1:
                    out_H[idx_map[v]] |= 1 << idx_map[w]
        B_mask = 0
        for a in A:
            for w in R:
                if (out[a] >> w) & 1:
                    B_mask |= 1 << idx_map[w]
        qks, co = get_b_relaxed_qks(nR, out_H, B_mask)
        t_val, p, dual = exact_joint_strong_sim_lp(nR, qks, co)
        total += 1
        if t_val < 0:
            fails += 1
            if first_ce is None:
                first_ce = (nC, out, A, R, out_H, B_mask, t_val, dual)

print(f"Residual B-relaxed JointStrongSim probe: {fails}/{total} failures!")
if first_ce:
    nC, out, A, R, out_H, B_mask, t_val, dual = first_ce
    print("FIRST CE FOUND!")
    print(f"  nC={nC}, A={A}, R={R}, B_mask={bin(B_mask)}, t_val={t_val}")
    print(f"  out_C={[bin(x) for x in out]}")
    print(f"  out_H={[bin(x) for x in out_H]}")
    print(f"  dual a={dual[0]}, b={dual[1]}")
