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

def solve_bhit_lp(n, out, require_his=True):
    """
    For each non-QK IS I* of D, check if there exists w >= 0 (W > 0) such that:
      - w(N^+[I]) - w(N^+[I*]) <= 0 for all IS I
      - (if require_his) w(S) - w(N^+(S)) <= 0 for all IS S
      - w(N^+[Q]) <= 1 for all QK Q intersecting B(I*)
    Maximize sum_v w_v! If opt > 2, then B(I*)_hit < 1/2 is ACHIEVED!
    """
    allm = (1 << n) - 1
    r2 = [0]*n
    for i in range(n):
        r = (1 << i) | out[i]
        for j in range(n):
            if (out[i] >> j) & 1: r |= out[j]
        r2[i] = r

    IS_list = [(1 << i, out[i], r2[i]) for i in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if not ((out[i]>>j)&1) and not ((out[j]>>i)&1):
                IS_list.append(((1<<i)|(1<<j), out[i]|out[j], r2[i]|r2[j]))

    QKs = [(s, s|o) for s, o, rr in IS_list if rr == allm]

    best_theta = Fraction(1)
    best_witness = None

    for idx_star, (s_star, o_star, rr_star) in enumerate(IS_list):
        B_mask = allm ^ rr_star
        if B_mask == 0: continue
        np_star = s_star | o_star

        hit_QKs = [np for s, np in QKs if (s & B_mask) != 0]
        # Build LP: max sum w_v s.t.
        # 1) w(np) <= 1 for np in hit_QKs
        # 2) w(np_I) - w(np_star) <= 0 for all IS I
        # 3) if require_his: w(S) - w(O) <= 0 for all IS S
        # Note: if hit_QKs is empty, add sum w_v <= 100 just to detect feasibility!
        rows = []
        rhs = []
        if not hit_QKs:
            rows.append([Fraction(1)] * n)
            rhs.append(Fraction(1))
        else:
            for np in hit_QKs:
                rows.append([Fraction(1) if (np >> v) & 1 else Fraction(0) for v in range(n)])
                rhs.append(Fraction(1))
        for s_i, o_i, _ in IS_list:
            np_i = s_i | o_i
            if np_i == np_star: continue
            row = [Fraction(((np_i >> v) & 1) - ((np_star >> v) & 1)) for v in range(n)]
            if any(x != 0 for x in row):
                rows.append(row)
                rhs.append(Fraction(0))
        if require_his:
            for s_i, o_i, _ in IS_list:
                row = [Fraction(((s_i >> v) & 1) - ((o_i >> v) & 1)) for v in range(n)]
                rows.append(row)
                rhs.append(Fraction(0))

        m_rows = len(rows)
        cols = n + m_rows
        T = [[Fraction(0)] * (cols + 1) for _ in range(m_rows + 1)]
        for r in range(m_rows):
            for v in range(n): T[r][v] = rows[r][v]
            T[r][n + r] = Fraction(1)
            T[r][cols] = rhs[r]
        for v in range(n): T[m_rows][v] = Fraction(-1)

        basis = [n + r for r in range(m_rows)]
        iters = 0
        ok = True
        while True:
            iters += 1
            if iters > 3000: ok = False; break
            enter = -1
            for c in range(cols):
                if T[m_rows][c] < 0: enter = c; break
            if enter == -1: break
            leave = -1
            min_ratio = None
            for r in range(m_rows):
                if T[r][enter] > 0:
                    ratio = T[r][cols] / T[r][enter]
                    if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[r] < basis[leave]):
                        min_ratio = ratio
                        leave = r
            if leave == -1:
                # unbounded -> theta = 0!
                ok = False
                return Fraction(0), (s_star, B_mask, "unbounded")
            piv = T[leave][enter]
            T[leave] = [x / piv for x in T[leave]]
            for r in range(m_rows + 1):
                if r != leave and T[r][enter] != 0:
                    f = T[r][enter]
                    T[r] = [T[r][c] - f * T[leave][c] for c in range(cols + 1)]
            basis[leave] = enter
        if not ok: continue
        opt = T[m_rows][cols]
        if opt > 0:
            if not hit_QKs:
                w = [Fraction(0)] * n
                for r in range(m_rows):
                    if basis[r] < n: w[basis[r]] = T[r][cols]
                return Fraction(0), (s_star, B_mask, w)
            th = Fraction(1, 1) / opt
            if th < best_theta:
                w = [Fraction(0)] * n
                for r in range(m_rows):
                    if basis[r] < n: w[basis[r]] = T[r][cols] / opt
                best_theta = th
                best_witness = (s_star, B_mask, w)
    return best_theta, best_witness

rng = random.Random(101)
for req_his in [False, True]:
    print(f"=== require_his={req_his} ===")
    for n in [6, 7]:
        worst = Fraction(1)
        worst_info = None
        tested = 0
        for _ in range(1500):
            if tested >= 200: break
            out = [0]*n
            k = rng.randint(1, n - 3)
            b = n - 1
            for v in range(1, k+1): out[0] |= (1 << v)
            out[b] |= (1 << 0)
            for v in range(1, k+1):
                if rng.random() < 0.25: out[b] |= (1 << v)
            for u in range(k+1, b):
                out[rng.randint(1, k)] |= (1 << u)
                for v2 in range(1, k+1):
                    if rng.random() < 0.3: out[v2] |= (1 << u)
                    if rng.random() < 0.3: out[u] |= (1 << v2)
                r = rng.random()
                if r < 0.55: out[u] |= (1 << b)
                elif r < 0.75: out[b] |= (1 << u)
                if rng.random() < 0.4: out[u] |= (1 << 0)
            for u in range(1, b):
                for v in range(u+1, b):
                    if not ((out[u]>>v)&1) and not ((out[v]>>u)&1):
                        r = rng.random()
                        if r < 0.45: out[u] |= (1 << v)
                        elif r < 0.9: out[v] |= (1 << u)
            if not is_alpha_le_2(n, out) or not is_sc(n, out): continue
            tested += 1
            th, wit = solve_bhit_lp(n, out, require_his=req_his)
            if th < worst:
                worst = th
                worst_info = (out[:], wit)
        print(f"  n={n}: tested {tested}, min exact B(I*)_hit = {worst} ({float(worst):.6f})")
        if worst < Fraction(1, 2):
            out_b, (ss, bm, w_b) = worst_info
            arcs = [(u, v) for u in range(n) for v in range(n) if (out_b[u]>>v)&1]
            print(f"    BREAK! I*={bin(ss)}, B={bin(bm)}, w={[str(x) for x in w_b] if isinstance(w_b, list) else w_b}")
            print(f"    arcs={arcs}")
