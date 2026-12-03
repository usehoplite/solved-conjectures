from fractions import Fraction
import random
import itertools

def exact_game_val(n, covs):
    """Exact minimax value of the matrix game M_{i,j} = 1 if vertex i in covs[j] else 0.
    Player 1 (minimizer) picks f in Delta(n), Player 2 (maximizer) picks j in covs.
    Returns (val: Fraction, f_opt: list[Fraction]).
    Uses dual simplex / primal simplex in exact Fractions on:
      minimize t
      s.t. sum_i M_{i,j} f_i <= t  for all j
           sum_i f_i = 1, f_i >= 0.
    Equivalently, let x_i = f_i / t >= 0 (if val > 0):
      maximize sum_i x_i
      s.t. sum_i M_{i,j} x_i <= 1  for all j
           x_i >= 0.
    Then val = 1 / (sum_i x_i^*)!
    """
    if not covs:
        return Fraction(0), [Fraction(1, n)] * n
    union_c = 0
    for c in covs:
        union_c |= c
    if union_c != (1 << n) - 1:
        for i in range(n):
            if not ((union_c >> i) & 1):
                f = [Fraction(0)] * n
                f[i] = Fraction(1)
                return Fraction(0), f

    # Deduplicate and remove dominated covs (if c1 subset of c2, c1 is redundant for max_j)
    uniq = sorted(set(covs), key=lambda x: -x.bit_count())
    maximal = []
    for c in uniq:
        if not any((c & m) == c for m in maximal):
            maximal.append(c)

    m = len(maximal)
    # Standard simplex: maximize sum_{i=0}^{n-1} x_i
    # s.t. A x + s = 1, x >= 0, s >= 0
    # Tableau: m+1 rows, n+m+1 cols (last col is RHS)
    cols = n + m
    tab = [[Fraction(0)] * (cols + 1) for _ in range(m + 1)]
    for r, c in enumerate(maximal):
        for i in range(n):
            if (c >> i) & 1:
                tab[r][i] = Fraction(1)
        tab[r][n + r] = Fraction(1)
        tab[r][cols] = Fraction(1)
    for i in range(n):
        tab[m][i] = Fraction(-1)
    basis = [n + r for r in range(m)]

    while True:
        # Bland's rule: first negative entry in objective row
        piv_col = -1
        for j in range(cols):
            if tab[m][j] < 0:
                piv_col = j
                break
        if piv_col == -1:
            break
        piv_row = -1
        best_ratio = None
        for r in range(m):
            a = tab[r][piv_col]
            if a > 0:
                ratio = tab[r][cols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[piv_row]):
                    best_ratio = ratio
                    piv_row = r
        if piv_row == -1:
            # Unbounded -> val = 0
            return Fraction(0), [Fraction(0)] * n
        piv = tab[piv_row][piv_col]
        for j in range(cols + 1):
            tab[piv_row][j] /= piv
        for r in range(m + 1):
            if r != piv_row and tab[r][piv_col] != 0:
                fac = tab[r][piv_col]
                for j in range(cols + 1):
                    tab[r][j] -= fac * tab[piv_row][j]
        basis[piv_row] = piv_col

    opt_sum = tab[m][cols]
    x = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            x[basis[r]] = tab[r][cols]
    val = Fraction(1) / opt_sum
    f_opt = [xi * val for xi in x]
    return val, f_opt

def all_qks(n, out_mask, subset_mask=None):
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    k = len(verts)
    if k == 0:
        return [0]
    sub_out = [out_mask[v] & subset_mask for v in range(n)]
    sub_in = [0] * n
    for u in verts:
        m = sub_out[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            sub_in[w] |= (1 << u)
            m ^= lsb
    adj = [sub_out[u] | sub_in[u] for u in range(n)]
    reach2 = [0] * n
    for u in verts:
        r2 = (1 << u) | sub_out[u]
        m = sub_out[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            r2 |= sub_out[w]
            m ^= lsb
        reach2[u] = r2
    suf = [0] * (k + 1)
    for i in range(k - 1, -1, -1):
        suf[i] = suf[i + 1] | reach2[verts[i]]
    qks = []
    def dfs(idx, cur, reach, forb):
        if reach == subset_mask:
            qks.append(cur)
        if idx == k or (reach | suf[idx]) != subset_mask:
            return
        v = verts[idx]
        if not ((forb >> v) & 1):
            dfs(idx + 1, cur | (1 << v), reach | reach2[v], forb | adj[v] | (1 << v))
        dfs(idx + 1, cur, reach, forb)
    dfs(0, 0, 0, 0)
    return qks

def cov_of(out_mask, q):
    c = q
    m = q
    while m:
        lsb = m & -m
        c |= out_mask[lsb.bit_length() - 1]
        m ^= lsb
    return c

def f1_covs(n, out_mask):
    full = (1 << n) - 1
    in_mask = [0] * n
    r2 = [0] * n
    for u in range(n):
        m = out_mask[u]
        ru = (1 << u) | m
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            in_mask[w] |= (1 << u)
            ru |= out_mask[w]
            m ^= lsb
        r2[u] = ru
    covs = set()
    for v in range(n):
        mv = full & ~((1 << v) | out_mask[v] | in_mask[v])
        for q in all_qks(n, out_mask, mv):
            reach = r2[v]
            m = q
            while m:
                lsb = m & -m
                reach |= r2[lsb.bit_length() - 1]
                m ^= lsb
            if reach == full:
                covs.add(cov_of(out_mask, q | (1 << v)))
    return list(covs)

def fcl_covs(n, out_mask):
    full = (1 << n) - 1
    in_mask = [0] * n
    for u in range(n):
        m = out_mask[u]
        while m:
            lsb = m & -m
            in_mask[lsb.bit_length() - 1] |= (1 << u)
            m ^= lsb
    covs = set()
    for v in range(n):
        hv = full & ~((1 << v) | out_mask[v])
        for q in all_qks(n, out_mask, hv):
            res = q if (q & in_mask[v]) else (q | (1 << v))
            covs.add(cov_of(out_mask, res))
    return list(covs)

# 1. Test non-cyclic Cayley digraphs: Z_a x Z_b
print("=== 1. Testing Cayley digraphs of Z_a x Z_b ===")
for (a, b, samples) in [(3, 3, 255), (4, 3, 2000), (3, 5, 1000), (6, 3, 500)]:
    n = a * b
    elems = [(i, j) for i in range(a) for j in range(b)]
    idx = {e: k for k, e in enumerate(elems)}
    non_id = [e for e in elems if e != (0, 0)]
    empty_cnt = 0
    low_cnt = 0
    min_val = Fraction(1)
    rng = random.Random(42)
    if a == 3 and b == 3:
        gen_sets = []
        for mask in range(1, 1 << len(non_id)):
            gen_sets.append([non_id[k] for k in range(len(non_id)) if (mask >> k) & 1])
    else:
        gen_sets = []
        for _ in range(samples):
            p = rng.uniform(0.15, 0.55)
            S = [e for e in non_id if rng.random() < p]
            if S:
                gen_sets.append(S)
    for S in gen_sets:
        out_mask = [0] * n
        for u, (i, j) in enumerate(elems):
            m = 0
            for (di, dj) in S:
                m |= 1 << idx[((i + di) % a, (j + dj) % b)]
            out_mask[u] = m
        # By vertex-transitivity, only check v = 0!
        full = (1 << n) - 1
        in0 = sum((1 << u) for u in range(n) if (out_mask[u] & 1))
        m0 = full & ~(1 | out_mask[0] | in0)
        r2 = [0] * n
        for u in range(n):
            m = out_mask[u]
            ru = (1 << u) | m
            while m:
                lsb = m & -m
                ru |= out_mask[lsb.bit_length() - 1]
                m ^= lsb
            r2[u] = ru
        best_cov = 0
        for q in all_qks(n, out_mask, m0):
            reach = r2[0]
            m = q
            while m:
                lsb = m & -m
                reach |= r2[lsb.bit_length() - 1]
                m ^= lsb
            if reach == full:
                c = cov_of(out_mask, q | 1).bit_count()
                if c > best_cov:
                    best_cov = c
        if best_cov == 0:
            empty_cnt += 1
            print(f"  [EMPTY F1] Z_{a}xZ_{b} S={S}")
        else:
            v = Fraction(best_cov, n)
            if v < min_val:
                min_val = v
            if v < Fraction(1, 2):
                low_cnt += 1
                print(f"  [VAL < 1/2] Z_{a}xZ_{b} S={S}: {v}")
    print(f"  Z_{a}xZ_{b} (n={n}): tested {len(gen_sets)}, empty={empty_cnt}, low={low_cnt}, min_val={min_val}")

# 2. Check strict separations val(F1) < val(Q) and val(F_CL) < val(Q) on random n=7..9
print("\n=== 2. Exact LP comparison: val(F1) vs val(F_CL) vs val(Q) ===")
rng = random.Random(123)
for n in [7, 8, 9]:
    sep_f1 = 0
    sep_fcl = 0
    min_f1 = Fraction(1)
    min_fcl = Fraction(1)
    worst_sep = None
    trials = 400 if n <= 8 else 150
    for t in range(trials):
        out_mask = [0] * n
        p = rng.uniform(0.25, 0.55)
        oriented = (t % 2 == 0)
        for u in range(n):
            for v in range(u + 1, n):
                if oriented:
                    x = rng.random()
                    if x < p * 0.5: out_mask[u] |= (1 << v)
                    elif x < p: out_mask[v] |= (1 << u)
                else:
                    if rng.random() < p: out_mask[u] |= (1 << v)
                    if rng.random() < p: out_mask[v] |= (1 << u)
        q_all = [cov_of(out_mask, q) for q in all_qks(n, out_mask)]
        c_f1 = f1_covs(n, out_mask)
        c_fcl = fcl_covs(n, out_mask)
        vq, _ = exact_game_val(n, q_all)
        vf1, _ = exact_game_val(n, c_f1)
        vfcl, _ = exact_game_val(n, c_fcl)
        if vf1 < min_f1: min_f1 = vf1
        if vfcl < min_fcl: min_fcl = vfcl
        if vf1 < vq:
            sep_f1 += 1
            if worst_sep is None or (vq - vf1) > worst_sep[0]:
                worst_sep = (vq - vf1, vf1, vq, vfcl, out_mask[:])
        if vfcl < vq:
            sep_fcl += 1
    print(f"  n={n} ({trials} trials): min_f1={min_f1}, min_fcl={min_fcl}, sep(F1<Q)={sep_f1}, sep(F_CL<Q)={sep_fcl}")
    if worst_sep:
        gap, vf1, vq, vfcl, om = worst_sep
        print(f"    worst F1<Q gap: val(F1)={vf1}, val(F_CL)={vfcl}, val(Q)={vq}")
