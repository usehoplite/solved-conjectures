import random
from fractions import Fraction

def exact_fsp_lp(n, qks, enforce_size=True):
    """
    Exact rational Simplex solver for:
      maximize t
      s.t. sum_j x_j * 1[v in c1_j] - t >= 0   for all v in 0..n-1
           sum_j x_j * (2*|Q_j| - n) <= 0      (if enforce_size)
           sum_j x_j = 1
           x_j >= 0, t >= 0
    Returns (t_star, dist_dict) where dist_dict maps qk_index -> Fraction.
    """
    m = len(qks)
    if m == 0:
        return Fraction(0), {}
    # Convert to standard form: maximize t
    # Variables: x_0..x_{m-1} (m), t (1), slack s_0..s_{n-1} (n), [slack s_sz (1) if enforce_size]
    # Constraints:
    #   (1) sum_j x_j = 1
    #   (2) -sum_j a_{v,j} x_j + t + s_v = 0  (i.e. sum_j a_{v,j} x_j - t - s_v = 0 -> multiply by -1? No, RHS=0!)
    # Wait: to get a trivial Phase-I basis with RHS >= 0:
    #   Row 0..n-1: -sum_j a_{v,j} x_j + t + s_v = 0  (Wait: s_v >= 0 means sum a_{v,j} x_j - t = s_v >= 0!)
    #   Row n (if enforce_size): sum_j (2*|Q_j| - n) x_j + s_sz = 0
    #   Row last: sum_j x_j = 1
    # Wait: in Row n, if some Q_j has 2|Q_j| <= n, we can pick one such Q_j as initial basis for sum x_j = 1!
    # Better: standard Two-Phase Simplex with Bland's rule in exact Fraction!
    num_x = m
    idx_t = m
    # Inequality constraints:
    #   For each v: -sum_j a_{v,j} x_j + t + s_v = 0  (s_v >= 0) -> wait: that means t + s_v = sum a x, so sum a x >= t! YES!
    #   Size: sum_j (2|Q_j| - n) x_j + s_sz = 0 (s_sz >= 0) -> sum (2|Q_j|-n) x_j <= 0! YES!
    #   Sum: sum_j x_j = 1
    rows = []
    rhs = []
    # Add equality row first: sum x_j = 1 (needs artificial var a_0)
    # Add n coverage rows: sum a_{v,j} x_j - t - s_v = 0 -> rewrite as -sum a_{v,j} x_j + t + s_v = 0 (s_v is basic!)
    # Add size row: sum (2|Q_j| - n) x_j + s_sz = 0 (s_sz is basic!)
    # WAIT: if we add artificial variable a_0 for sum x_j = 1, then basis = [s_0..s_{n-1}, s_sz, a_0] has RHS = [0..0, 0, 1] >= 0!!
    # THAT'S SO CLEAN! Only ONE artificial variable!
    n_slacks = n + (1 if enforce_size else 0)
    idx_art = m + 1 + n_slacks
    total_vars = idx_art + 1

    # Build tableau: each row has length total_vars + 1 (last col is RHS)
    T = []
    basis = []
    # Coverage rows: -sum a_{v,j} x_j + t + s_v = 0
    for v in range(n):
        row = [Fraction(0)] * (total_vars + 1)
        for j, (mask, c1) in enumerate(qks):
            if (c1 >> v) & 1:
                row[j] = Fraction(-1)
        row[idx_t] = Fraction(1)
        row[m + 1 + v] = Fraction(1)
        T.append(row)
        basis.append(m + 1 + v)
    if enforce_size:
        row = [Fraction(0)] * (total_vars + 1)
        for j, (mask, c1) in enumerate(qks):
            row[j] = Fraction(2 * mask.bit_count() - n)
        row[m + 1 + n] = Fraction(1)
        T.append(row)
        basis.append(m + 1 + n)
    # Sum row: sum x_j + a_0 = 1
    row = [Fraction(0)] * (total_vars + 1)
    for j in range(m):
        row[j] = Fraction(1)
    row[idx_art] = Fraction(1)
    row[total_vars] = Fraction(1)
    T.append(row)
    basis.append(idx_art)

    num_rows = len(T)

    def simplex(obj_coeffs, allowed_vars):
        # Maximize sum obj_coeffs[j] * var_j
        # Reduced cost row: rc[j] = obj_coeffs[j] - sum_i obj_coeffs[basis[i]] * T[i][j]
        while True:
            # compute reduced costs
            enter = -1
            best_rc = Fraction(0)
            # Bland's rule: smallest index with rc > 0
            for j in range(allowed_vars):
                rc = obj_coeffs[j]
                for i in range(num_rows):
                    c_b = obj_coeffs[basis[i]]
                    if c_b != 0 and T[i][j] != 0:
                        rc -= c_b * T[i][j]
                if rc > 0:
                    enter = j
                    break
            if enter == -1:
                return True
            # Ratio test (Bland's tie-breaking: smallest basis[i])
            leave = -1
            best_ratio = None
            for i in range(num_rows):
                a = T[i][enter]
                if a > 0:
                    ratio = T[i][total_vars] / a
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        leave = i
                        best_ratio = ratio
            if leave == -1:
                return False  # unbounded
            # Pivot on (leave, enter)
            piv = T[leave][enter]
            T[leave] = [val / piv for val in T[leave]]
            for i in range(num_rows):
                if i != leave and T[i][enter] != 0:
                    fac = T[i][enter]
                    T[i] = [T[i][k] - fac * T[leave][k] for k in range(total_vars + 1)]
            basis[leave] = enter

    # Phase I: maximize -a_0
    obj1 = [Fraction(0)] * total_vars
    obj1[idx_art] = Fraction(-1)
    simplex(obj1, total_vars)
    # Check if a_0 == 0
    art_val = Fraction(0)
    for i in range(num_rows):
        if basis[i] == idx_art:
            art_val = T[i][total_vars]
            if art_val != 0:
                return None, {}  # infeasible
            # pivot out artificial variable if still in basis with value 0
            piv_col = -1
            for j in range(idx_art):
                if T[i][j] != 0:
                    piv_col = j
                    break
            if piv_col != -1:
                piv = T[i][piv_col]
                T[i] = [val / piv for val in T[i]]
                for r in range(num_rows):
                    if r != i and T[r][piv_col] != 0:
                        fac = T[r][piv_col]
                        T[r] = [T[r][k] - fac * T[i][k] for k in range(total_vars + 1)]
                basis[i] = piv_col

    # Phase II: maximize t (over vars 0..idx_art-1)
    obj2 = [Fraction(0)] * total_vars
    obj2[idx_t] = Fraction(1)
    simplex(obj2, idx_art)

    sol = [Fraction(0)] * total_vars
    for i in range(num_rows):
        sol[basis[i]] = T[i][total_vars]
    t_star = sol[idx_t]
    dist = {j: sol[j] for j in range(m) if sol[j] > 0}
    return t_star, dist

def all_qks(n, adj):
    qks = []
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    def bt(idx, mask, forb):
        if idx == n:
            if mask == 0:
                return
            c1 = mask
            m = mask
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                c1 |= adj[u]
                m ^= lb
            c2 = c1
            m = c1
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                c2 |= adj[u]
                m ^= lb
            if c2 == full:
                qks.append((mask, c1))
            return
        bt(idx + 1, mask, forb)
        if not ((forb >> idx) & 1):
            bt(idx + 1, mask | (1 << idx), forb | adj[idx] | in_adj[idx])
    bt(0, 0, 0)
    return qks

def has_strong_p(n, adj, qks=None):
    if qks is None:
        qks = all_qks(n, adj)
    full = (1 << n) - 1
    for i in range(len(qks)):
        m1, c1 = qks[i]
        s1 = m1.bit_count()
        for j in range(i, len(qks)):
            m2, c2 = qks[j]
            if (c1 | c2) == full and s1 + m2.bit_count() <= n:
                return True
    return False

def main():
    # 1. Verify 9v_2A_CE exact FSP t*
    adj9 = [14, 168, 98, 292, 1, 449, 283, 93, 135]
    qks9 = all_qks(9, adj9)
    t9, d9 = exact_fsp_lp(9, qks9, enforce_size=True)
    print(f"9v_2A_CE: #QKs={len(qks9)}, Strong-P={has_strong_p(9, adj9, qks9)}, exact t*={t9}, supp={len(d9)}")

    # 2. Construct 10v_2C_CE: I1={0}, I2={1}, K={2}, M=P_7={3..9}
    # Goal: M = P_7, K={2} -> M complete (so M subseteq N^+(2)),
    # only 1 QK inside {0,1,2} (namely {1}), Strong-P fails, exact t* = 4/7!
    # Let's see: if 2 -> {3..9}, and 1 -> 2, 0 -> 1, and M -> 0, M -> 1, M -> 2?
    # Wait: for {1} to be a QK: 1 -> 2 (so 2 is 1-cov, M is 2-cov via 1->2->M!), and 1 -> 0 (so 0 is 1-cov!).
    # Wait: if 1 -> 0 and 1 -> 2, then {1} IS a QK!
    # For {0} NOT to be a QK: 0 has no arc to 2, and 0 -> 1? If 0 -> 1, then 0 -> 1 -> 2 covers 2, NOT M! So {0} is NOT a QK!
    # For {2} NOT to be a QK: 2 -> M, if M has NO arc to 1 (only 0 -> 1), then 1 is NOT 2-covered by {2}!
    # And {0, 2}: if 0 -> 2 or 2 -> 0, not independent; if independent, {0,2} covers 0,1,2,M -> QK! So put 2 -> 0 or 0 -> 2 (e.g. 0 -> 2? No, if 0 -> 2 then 0->2->M covers M, so {0} would be QK if 0->1 too; instead put 2 -> 0 or M -> 0 and 1 -> 0, and 0 -> 2? Wait: if 0 -> 2, then 0 doesn't cover 1 unless 0->1 or 2->1!).
    # Let's check: 1 -> 0, 1 -> 2, 2 -> M (all 7 vertices of P_7), M -> 0 (all), M -> 1 (all? no, if M->1 then 2->M->1 makes {2} a QK! So NO arcs M -> 1!),
    # wait: 1 needs an in-neighbor (for SF): 0 -> 1? If 0 <-> 1 digon, or 0 -> 1 (oriented) and 2 -> 0!
    # Check oriented: 0 -> 1 -> 2 -> M, 2 -> 0? No, if 2 -> 0 then 2 -> 0 -> 1 makes {2} a QK!
    # Instead: 0 -> 1 -> 2 -> M, M -> 0 (all), and NO arcs M -> 1, NO arcs 2 -> 0, NO arcs 2 -> 1!
    # Wait: then {0, 2} IS independent! To kill {0, 2}, put 0 -> 2? If 0 -> 2 and 0 -> 1, then {0} 1-covers 1,2 and 2-covers M -> {0} is a QK!
    # To kill {0} AND {0,2}: put 2 -> 0 (kills {0,2}) AND kill {2} by making 1 have NO in-neighbor in {0} u M? Impossible for SF!
    # WAIT: What if 2 -> M (all 7), 1 -> 2, and 0 -> 1, and M -> 0, and 0 -> 2? No, then {0} is a QK.
    # What if 1 -> 0 (so 1 covers 0), 0 -> 2? No, then 1 needs in-neighbor: M -> 1? If M -> 1, then {2} 2-covers 1!
    # Wait: why would {2} NOT be a QK if 2 -> M and M -> 1? Only if 2 DOESN'T point to ALL of M? No, M subseteq N^+(2) in 2C!
    # If M subseteq N^+(2), then 2 1-covers ALL of M, so 2 2-covers ALL of N^+(M)!
    # Therefore, for {2} NOT to be a QK, SOME vertex in {0, 1} must NOT be in N^+(M) u N^+(2) u N^+(N^+(2))!
    # Wait: N^+(2) contains M, so N^{++}[2] contains N^+(M) AND N^+(2)!
    # For v in {0, 1} NOT to be in N^{++}[2]: v has NO in-neighbor in {2} u M, so its ONLY in-neighbor is the OTHER vertex in {0, 1} (which itself must NOT be in N^+(2))!
    # AHA!!
    # Put: 2 -> M (all 7), M -> 0 (all 7), 0 -> 1, 1 -> 2, and 0 -> 2? NO, if 0 -> 2 then 0 is in N^-(2), wait:
    # If 2 -> M, M -> 0, 0 -> 1, 1 -> 2, and NO other arcs between {0,1,2}:
    #   - Check {2}: N^+[2] = {2} u M; N^{++}[2] = {2} u M u {0} (misses 1!! Because 1's only in-neighbor is 0, and 0 not in N^+[2]!). NOT a QK!
    #   - Check {1}: N^+[1] = {1, 2}; N^{++}[1] = {1, 2} u M (misses 0 unless 1->0 or M->0... wait: 1->2->M doesn't reach 0 in 2 steps!).
    #   - If we ADD 1 -> 0? No, 0 -> 1 is already there. Add 1 -> M? No, if 1 -> M then 1->M->0 covers 0 in 2 steps!
    #   - AND {0, 2}: independent? If NO arc between 0 and 2, then {0, 2} covers {0, 1, 2} u M -> QK!
    #   - Wait: if we put 0 -> 2 (oriented!), then {0, 2} is NOT independent! And N^+[0] = {0, 1, 2}, N^{++}[0] = ALL -> {0} IS a QK!
    #   - So {0} is the ONLY QK inside {0, 1, 2}!! (Just swap labels 0 and 1!)
    # LET'S TEST THAT EXACT 10-VERTEX ORIENTED 2C GRAPH!!
    adj10 = [0] * 10
    # P_7 on {3..9}: QR_7 = {1, 2, 4}
    for i in range(7):
        for d in (1, 2, 4):
            adj10[3 + i] |= (1 << (3 + (i + d) % 7))
    # Let I1={0}, I2={1}, K={2}, M={3..9}:
    # 2 -> M (all)
    for m in range(3, 10):
        adj10[2] |= (1 << m)
    # M -> 1 (all), 1 -> 0, 1 -> 2, 0 -> 2? Wait: if 0 -> 2 then {0} misses 1? No, check!
    # Swap 0 and 1 from above: M -> 1, 1 -> 0, 0 -> 2, 1 -> 2!
    # Wait: if 0 -> 2, then 0 -> 2 -> M covers M, and 0 misses 1 (1's in-neighbors are M, not 0 or 2!).
    # So {1} has N^+[1] = {1, 0, 2}, N^{++}[1] = ALL -> {1} IS a QK!
    # {0} has N^+[0] = {0, 2}, N^{++}[0] = {0, 2} u M (misses 1!) -> NOT a QK!
    # {2} has N^+[2] = {2} u M, N^{++}[2] = {2} u M u {1} (misses 0!) -> NOT a QK!
    # {0, 1}, {0, 2}, {1, 2}: ALL have arcs (1->0, 0->2, 1->2), so NO pair is independent!
    for m in range(3, 10):
        adj10[m] |= (1 << 1)
    adj10[1] |= (1 << 0) | (1 << 2)
    adj10[0] |= (1 << 2)
    qks10 = all_qks(10, adj10)
    in_012 = [q for q, _ in qks10 if (q & ~0b111) == 0]
    t10, d10 = exact_fsp_lp(10, qks10, enforce_size=True)
    print(f"10v_2C_CE: #QKs={len(qks10)}, QKs in {{0,1,2}}={in_012}, Strong-P={has_strong_p(10, adj10, qks10)}, exact t*={t10}, supp={len(d10)}")
    for idx, w in d10.items():
        q, c1 = qks10[idx]
        verts = [v for v in range(10) if (q >> v) & 1]
        print(f"   QK {verts}: weight {w}")

    # 3. Quick check: Do 5-colorable SF digraphs ALWAYS satisfy Strong-P? Or can we break Strong-P at chi=5?
    rng = random.Random(270)
    fails5 = 0
    for trial in range(400):
        n = rng.randint(7, 11)
        colors = [rng.randint(0, 4) for _ in range(n)]
        for c in range(5):
            colors[c] = c
        adj = [0] * n
        p_arc = rng.uniform(0.3, 0.9)
        for u in range(n):
            for v in range(u + 1, n):
                if colors[u] == colors[v]:
                    continue
                if rng.random() < p_arc:
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                cands = [u for u in range(n) if colors[u] != colors[v]]
                adj[rng.choice(cands)] |= (1 << v)
        if not has_strong_p(n, adj):
            fails5 += 1
            print(f"FOUND 5-colorable Strong-P FAIL at n={n}: adj={adj}")
            break
    print(f"5-colorable random Strong-P test: fails = {fails5} / 400")

if __name__ == "__main__":
    main()
