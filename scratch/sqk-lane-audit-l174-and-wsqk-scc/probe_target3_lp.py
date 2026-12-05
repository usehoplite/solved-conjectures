from fractions import Fraction
import random

def is_alpha_le_2(n, out):
    adj = [out[i] | (1 << i) for i in range(n)]
    for i in range(n):
        for j in range(n):
            if (out[i] >> j) & 1: adj[j] |= (1 << i)
    for i in range(n):
        for j in range(i+1, n):
            if (adj[i] >> j) & 1: continue
            for k in range(j+1, n):
                if ((adj[i] | adj[j]) >> k) & 1: continue
                return False
    return True

def is_sc(n, out):
    allm = (1 << n) - 1
    vis = 1; q = 1
    while q:
        u = (q & -q).bit_length() - 1; q &= q - 1
        nxt = out[u] & ~vis; vis |= nxt; q |= nxt
    if vis != allm: return False
    inm = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: inm[v] |= (1 << u)
    vis = 1; q = 1
    while q:
        u = (q & -q).bit_length() - 1; q &= q - 1
        nxt = inm[u] & ~vis; vis |= nxt; q |= nxt
    return vis == allm

def exact_his_wlqk_lp(n, out):
    """
    Compute exact min theta s.t.
      w >= 0, sum w = 1,
      w(N^+(S)) >= w(S) for all non-empty IS S,
      w(N^+[Q]) <= theta for all Q in QK(D).
    Using exact Fraction dual simplex / two-phase simplex.
    Equivalently:
      min sum_v w_v s.t.
        w_v >= 0,
        w(N^+[Q]) <= 1 for all Q in QK(D)? No, if we scale by theta = 1:
        MAX sum_v w_v s.t.
          w_v >= 0,
          w(N^+[Q]) <= 1 for all Q in QK(D),
          w(S) - w(N^+(S)) <= 0 for all S in I(D)!
    WAIT A SECOND!
    Check feasibility of w = 0:
      w(N^+[Q]) = 0 <= 1, and w(S) - w(N^+(S)) = 0 <= 0!
    SO w = 0 IS ALWAYS FEASIBLE (NO PHASE I NEEDED!!)!
    AND opt = max (W / theta) = 1 / theta*!!
    Plain WLQK >= 1/2 holds for ALL Heavy-IS-free weights on D iff opt <= 2 (i.e. theta* = 1/opt >= 1/2)!!
    Wait: if opt = 0, then NO non-zero Heavy-IS-free weight exists on D (vacuously satisfied!).
    """
    allm = (1 << n) - 1
    # Find all non-empty IS (size 1 and 2 since alpha <= 2)
    IS_list = []
    for i in range(n):
        IS_list.append((1 << i, out[i]))
    for i in range(n):
        for j in range(i+1, n):
            if ((out[i] >> j) & 1) or ((out[j] >> i) & 1): continue
            IS_list.append(((1 << i) | (1 << j), out[i] | out[j]))

    # Find all QKs
    r2 = [0]*n
    for i in range(n):
        r = (1 << i) | out[i]
        for j in range(n):
            if (out[i] >> j) & 1: r |= out[j]
        r2[i] = r

    QK_np = []
    for smask, omask in IS_list:
        r = 0
        for i in range(n):
            if (smask >> i) & 1: r |= r2[i]
        if r == allm:
            QK_np.append(smask | omask)

    # Constraints:
    # 1) For each np in QK_np: sum_{v in np} w_v <= 1
    # 2) For each (smask, omask) in IS_list: sum_{v in smask} w_v - sum_{v in omask} w_v <= 0
    # Wait: note smask and omask are disjoint because S is independent!
    # Variables: w_0..w_{n-1} >= 0. Objective: max sum w_v.
    # Since RHS >= 0 for all rows, slack basis is immediately feasible!
    m_rows = len(QK_np) + len(IS_list)
    cols = n + m_rows
    T = [[Fraction(0)] * (cols + 1) for _ in range(m_rows + 1)]
    r = 0
    for np in QK_np:
        for v in range(n):
            if (np >> v) & 1: T[r][v] = Fraction(1)
        T[r][n + r] = Fraction(1)
        T[r][cols] = Fraction(1)
        r += 1
    for smask, omask in IS_list:
        for v in range(n):
            if (smask >> v) & 1: T[r][v] = Fraction(1)
            elif (omask >> v) & 1: T[r][v] = Fraction(-1)
        T[r][n + r] = Fraction(1)
        T[r][cols] = Fraction(0)
        r += 1
    for v in range(n):
        T[m_rows][v] = Fraction(-1)

    basis = [n + i for i in range(m_rows)]
    iters = 0
    while True:
        iters += 1
        if iters > 5000:
            return None, None
        enter = -1
        for c in range(cols):
            if T[m_rows][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        min_ratio = None
        for i in range(m_rows):
            if T[i][enter] > 0:
                ratio = T[i][cols] / T[i][enter]
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[i] < basis[leave]):
                    min_ratio = ratio
                    leave = i
        if leave == -1:
            return Fraction(0), None # unbounded => theta* = 0
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for i in range(m_rows + 1):
            if i != leave and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [T[i][c] - f * T[leave][c] for c in range(cols + 1)]
        basis[leave] = enter

    opt = T[m_rows][cols]
    if opt == 0:
        return Fraction(1), None # no nonzero HIS-free weight
    w = [Fraction(0)] * n
    for i in range(m_rows):
        if basis[i] < n:
            w[basis[i]] = T[i][cols] / opt
    return Fraction(1, 1) / opt, w

# Test on random SC alpha <= 2 digraphs for n = 5, 6, 7, 8
rng = random.Random(2026)
for n in [5, 6, 7, 8]:
    worst = Fraction(1)
    worst_info = None
    tested = 0
    non_vac = 0
    target_trials = 300 if n <= 7 else 150
    for _ in range(target_trials * 5):
        if tested >= target_trials: break
        out = [0]*n
        for i in range(n):
            for j in range(i+1, n):
                m = rng.randint(0, 4)
                if m in (0, 2, 4): out[i] |= (1 << j)
                if m in (1, 3, 4): out[j] |= (1 << i)
        # remove some edges preserving alpha <= 2
        for _ in range(rng.randint(1, n*2)):
            i, j = rng.sample(range(n), 2)
            old_i, old_j = out[i], out[j]
            out[i] &= ~(1 << j); out[j] &= ~(1 << i)
            if not is_alpha_le_2(n, out):
                out[i], out[j] = old_i, old_j
        if not is_sc(n, out): continue
        tested += 1
        theta, w = exact_his_wlqk_lp(n, out)
        if theta is not None and w is not None:
            non_vac += 1
            if theta < worst:
                worst = theta
                worst_info = (out[:], w)
    print(f"n={n}: tested {tested} SC alpha<=2 ({non_vac} non-vacuous), min exact theta* = {worst} ({float(worst):.6f})")
    if worst_info and worst < Fraction(3, 5):
        out_b, w_b = worst_info
        arcs = [(u, v) for u in range(n) for v in range(n) if (out_b[u] >> v) & 1]
        print(f"  tightest arcs: {arcs}")
        print(f"  tightest w: {[str(x) for x in w_b]}")
