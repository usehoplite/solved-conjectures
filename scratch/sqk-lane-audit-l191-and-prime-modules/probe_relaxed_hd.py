import random
from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t

def solve_relaxed_hd(n, qks, v_sub, alpha=Fraction(1, 2)):
    # Maximize alpha * Pr[v_sub in Q] + Pr[v_sub in N+(Q)]
    # subject to:
    #   sum mu_q = 1, mu_q >= 0
    #   for all u != v_sub: Pr[u in Q] <= 1/2
    #   for all u != v_sub: Pr[u in N+[Q]] >= 1/2
    m = len(qks)
    ineq_rows = []
    ineq_rhs = []
    ineq_types = []
    for u in range(n):
        if u == v_sub:
            continue
        r1 = [Fraction(1 if u in Q else 0) for Q, _ in qks]
        ineq_rows.append(r1); ineq_rhs.append(Fraction(1, 2)); ineq_types.append("<=")
        r2 = [Fraction(1 if u in Np else 0) for _, Np in qks]
        ineq_rows.append(r2); ineq_rhs.append(Fraction(1, 2)); ineq_types.append(">=")
    # objective: maximize sum_q c_q mu_q
    c = [Fraction(0)] * m
    for idx, (Q, Np) in enumerate(qks):
        if v_sub in Q:
            c[idx] = alpha
        elif v_sub in Np:
            c[idx] = Fraction(1)
    # Solve via exact simplex
    num_slack = len(ineq_rows)
    total_orig = m + num_slack
    A = [[Fraction(1)] * m + [Fraction(0)] * num_slack]
    b = [Fraction(1)]
    for idx, (r, val, tp) in enumerate(zip(ineq_rows, ineq_rhs, ineq_types)):
        row = r + [Fraction(0)] * num_slack
        row[m + idx] = Fraction(1) if tp == "<=" else Fraction(-1)
        A.append(row); b.append(val)
    num_rows = len(A)
    num_art = num_rows
    num_cols = total_orig + num_art
    tab = []
    for i in range(num_rows):
        row = A[i] + [Fraction(0)] * num_art + [b[i]]
        row[total_orig + i] = Fraction(1)
        tab.append(row)
    basis = [total_orig + i for i in range(num_rows)]
    obj = [Fraction(0)] * (num_cols + 1)
    for i in range(num_rows):
        obj[total_orig + i] = Fraction(1)
        for j in range(num_cols + 1):
            obj[j] -= tab[i][j]
    tab.append(obj)

    def run_simplex(tab, basis, active_cols):
        nrows = len(tab) - 1
        while True:
            enter = -1
            for j in range(active_cols):
                if tab[-1][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(nrows):
                if tab[i][enter] > 0:
                    ratio = tab[i][-1] / tab[i][enter]
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        leave = i
                        best_ratio = ratio
            if leave == -1:
                return False
            piv = tab[leave][enter]
            tab[leave] = [x / piv for x in tab[leave]]
            for i in range(nrows + 1):
                if i != leave and tab[i][enter] != 0:
                    fac = tab[i][enter]
                    tab[i] = [tab[i][j] - fac * tab[leave][j] for j in range(len(tab[i]))]
            basis[leave] = enter

    run_simplex(tab, basis, num_cols)
    if tab[-1][-1] < 0:
        return None
    for i in range(num_rows):
        if basis[i] >= total_orig:
            piv_j = next((j for j in range(total_orig) if tab[i][j] != 0), -1)
            if piv_j != -1:
                piv = tab[i][piv_j]
                tab[i] = [x / piv for x in tab[i]]
                for k in range(num_rows + 1):
                    if k != i and tab[k][piv_j] != 0:
                        fac = tab[k][piv_j]
                        tab[k] = [tab[k][j] - fac * tab[i][j] for j in range(len(tab[k]))]
                basis[i] = piv_j
    # Phase 2: maximize sum_q c[q] mu_q  <=>  obj - sum c[q] mu_q = 0
    obj2 = [-c[j] if j < m else Fraction(0) for j in range(num_cols)] + [Fraction(0)]
    for i in range(num_rows):
        b_col = basis[i]
        if b_col < m and obj2[b_col] != 0:
            fac = obj2[b_col]
            for j in range(num_cols + 1):
                obj2[j] -= fac * tab[i][j]
    tab[-1] = obj2
    run_simplex(tab, basis, total_orig)
    return tab[-1][-1]

def is_sc(n, adj):
    for s in range(n):
        vis = {s}; q = [s]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v); q.append(v)
        if len(vis) < n:
            return False
    return True

rng = random.Random(123)
min_val = Fraction(1)
checked = 0
for trial in range(4000):
    nS = rng.choice([4, 5, 6, 7])
    adjS = [set() for _ in range(nS)]
    p = rng.uniform(0.25, 0.55)
    for i in range(nS):
        for j in range(i + 1, nS):
            if rng.random() < p:
                if rng.random() < 0.5:
                    adjS[i].add(j)
                else:
                    adjS[j].add(i)
    in_deg = [0] * nS
    for u in range(nS):
        for v in adjS[u]:
            in_deg[v] += 1
    if any(d == 0 for d in in_deg):
        continue
    qksS = find_qks(nS, adjS)
    if not qksS or len(qksS) > 40:
        continue
    used = set()
    for Q, _ in qksS:
        used |= Q
    for v in range(nS):
        in_v = {u for u in range(nS) if v in adjS[u]}
        if not (in_v & used):
            checked += 1
            val = solve_relaxed_hd(nS, qksS, v, Fraction(1, 2))
            if val is not None and val < min_val:
                min_val = val
                print(f"New min relaxed HD = {val} at trial {trial}, nS={nS}, SC={is_sc(nS, adjS)}, v={v}, adjS={[sorted(s) for s in adjS]}")
                if val < Fraction(1, 2):
                    # also test with alpha=4/7 (P7) and 2/3 (C3)
                    print("  alpha=4/7 (P7):", solve_relaxed_hd(nS, qksS, v, Fraction(4, 7)))
                    print("  alpha=2/3 (C3):", solve_relaxed_hd(nS, qksS, v, Fraction(2, 3)))
                    break
    if min_val < Fraction(1, 2):
        break

print(f"Done. Checked {checked} pairs. min_val = {min_val}")
