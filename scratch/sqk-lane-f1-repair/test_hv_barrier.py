from fractions import Fraction
import random


def exact_game_val(verts, covs):
    """Exact minimax value of matrix game on vertex set `verts` and `covs` (bitmasks)."""
    k = len(verts)
    if k == 0:
        return Fraction(1), []
    if not covs:
        return Fraction(0), [Fraction(1, k)] * k
    mapped = []
    for c in covs:
        mc = 0
        for idx, u in enumerate(verts):
            if (c >> u) & 1:
                mc |= 1 << idx
        mapped.append(mc)
    full = (1 << k) - 1
    union_c = 0
    for c in mapped:
        union_c |= c
    if union_c != full:
        for i in range(k):
            if not ((union_c >> i) & 1):
                f = [Fraction(0)] * k
                f[i] = Fraction(1)
                return Fraction(0), f

    uniq = sorted(set(mapped), key=lambda x: -x.bit_count())
    maximal = []
    for c in uniq:
        if not any((c & m) == c for m in maximal):
            maximal.append(c)

    m = len(maximal)
    cols = k + m
    tab = [[Fraction(0)] * (cols + 1) for _ in range(m + 1)]
    for r, c in enumerate(maximal):
        for i in range(k):
            if (c >> i) & 1:
                tab[r][i] = Fraction(1)
        tab[r][k + r] = Fraction(1)
        tab[r][cols] = Fraction(1)
    for i in range(k):
        tab[m][i] = Fraction(-1)
    basis = [k + r for r in range(m)]

    while True:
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
            return Fraction(0), [Fraction(0)] * k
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
    x = [Fraction(0)] * k
    for r in range(m):
        if basis[r] < k:
            x[basis[r]] = tab[r][cols]
    val = Fraction(1) / opt_sum
    f_opt = [xi * val for xi in x]
    return val, f_opt


def all_qks(n, out_mask, subset_mask):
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
            sub_in[lsb.bit_length() - 1] |= 1 << u
            m ^= lsb
    adj = [sub_out[u] | sub_in[u] for u in range(n)]
    reach2 = [0] * n
    for u in verts:
        r2 = (1 << u) | sub_out[u]
        m = sub_out[u]
        while m:
            lsb = m & -m
            r2 |= sub_out[lsb.bit_length() - 1]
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


def check_hv_barrier_vertex(n, out_mask, f, v):
    full = (1 << n) - 1
    in_v = sum((1 << u) for u in range(n) if (out_mask[u] >> v) & 1)
    hv = full & ~((1 << v) | out_mask[v])
    verts_hv = [u for u in range(n) if (hv >> u) & 1]
    f_total = sum(f)
    qks = all_qks(n, out_mask, hv)
    bad_covs_hv = []
    for q in qks:
        res = q if (q & in_v) else (q | (1 << v))
        c_full = cov_of(out_mask, res)
        f_cov = sum(f[u] for u in range(n) if (c_full >> u) & 1)
        if 2 * f_cov < f_total:
            c_hv = cov_of(out_mask, q) & hv
            bad_covs_hv.append(c_hv)
    val, g_opt = exact_game_val(verts_hv, bad_covs_hv)
    return val, len(bad_covs_hv), len(qks), g_opt


if __name__ == "__main__":
    print("=== 1. Testing black-box H_v modified-weight barrier on circulants C_n(S) with f = 1 ===")
    barriers = []
    for n in range(5, 14):
        limit = 1 << (n - 1)
        n_bar = 0
        for mask in range(1, limit):
            S = [d + 1 for d in range(n - 1) if (mask >> d) & 1]
            out_mask = [0] * n
            for u in range(n):
                m = 0
                for d in S:
                    m |= 1 << ((u + d) % n)
                out_mask[u] = m
            f = [1] * n
            val, n_bad, n_q, _ = check_hv_barrier_vertex(n, out_mask, f, 0)
            if val >= Fraction(1, 2):
                n_bar += 1
                barriers.append((n, S, val, n_bad, n_q))
                if len(barriers) <= 10:
                    print(f"  [BARRIER!] C_{n}({S}): val_H0(B_0) = {val} >= 1/2 (|B_0|={n_bad}/{n_q})")
        print(f"n={n:2d}: checked {limit-1:4d} circulants, barriers={n_bar}")
        if len(barriers) >= 20:
            break
