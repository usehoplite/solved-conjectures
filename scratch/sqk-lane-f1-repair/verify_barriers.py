from fractions import Fraction
import sys
sys.path.insert(0, "scratch/sqk-lane-f1-repair")
from test_hv_barrier import exact_game_val, all_qks, cov_of, check_hv_barrier_vertex


def dual_mu_cert(verts, covs):
    """Verify val(verts, covs) and return (val, mu_weights) using simplex on the dual:
    max v s.t. sum_j mu_j M_{i,j} >= v, sum_j mu_j = 1, mu_j >= 0.
    Equivalently: min sum_j y_j s.t. sum_j M_{i,j} y_j >= 1, y_j >= 0; val = 1 / sum y_j.
    We just use exact_game_val on the transpose? No, let's solve directly or check uniform/small support!
    Actually, exact_game_val's final tableau ALREADY contains the exact dual optimal solution mu!
    Let's return both (val, f_opt, mu_opt) from exact simplex!
    """
    k = len(verts)
    if k == 0 or not covs:
        return Fraction(0), [], []
    mapped = []
    for c in covs:
        mc = 0
        for idx, u in enumerate(verts):
            if (c >> u) & 1:
                mc |= 1 << idx
        mapped.append(mc)
    # Deduplicate keeping indices
    seen = {}
    uniq_idx = []
    uniq_c = []
    for idx, mc in enumerate(mapped):
        if mc not in seen:
            seen[mc] = idx
            uniq_idx.append(idx)
            uniq_c.append(mc)
    m = len(uniq_c)
    cols = k + m
    tab = [[Fraction(0)] * (cols + 1) for _ in range(m + 1)]
    for r, c in enumerate(uniq_c):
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
            return Fraction(0), [], []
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
    val = Fraction(1) / opt_sum
    # Dual variables y_r are in tab[m][k + r], with sum y_r = opt_sum!
    mu = [(uniq_idx[r], tab[m][k + r] * val) for r in range(m) if tab[m][k + r] > 0]
    return val, mu


def make_circulant(n, S):
    out_mask = [0] * n
    for u in range(n):
        m = 0
        for d in S:
            m |= 1 << ((u + d) % n)
        out_mask[u] = m
    return out_mask


def inspect_hv_barrier(n, S):
    out_mask = make_circulant(n, S)
    full = (1 << n) - 1
    in0 = sum((1 << u) for u in range(n) if (out_mask[u] & 1))
    hv = full & ~(1 | out_mask[0])
    verts_hv = [u for u in range(n) if (hv >> u) & 1]
    qks = all_qks(n, out_mask, hv)
    bad_qks = []
    bad_covs_hv = []
    for q in qks:
        res = q if (q & in0) else (q | 1)
        c_full = cov_of(out_mask, res)
        if 2 * c_full.bit_count() < n:
            bad_qks.append((q, res, c_full.bit_count()))
            bad_covs_hv.append(cov_of(out_mask, q) & hv)
    val, mu = dual_mu_cert(verts_hv, bad_covs_hv)
    # Independent verification of mu!
    assert sum(p for _, p in mu) == 1
    for u in verts_hv:
        prob = sum(p for idx, p in mu if (bad_covs_hv[idx] >> u) & 1)
        assert prob >= val, f"Failed for {u}: {prob} < {val}"
    oriented = all(not ((out_mask[u] >> v) & 1 and (out_mask[v] >> u) & 1) for u in range(n) for v in range(n))
    print(f"C_{n}({S}): oriented={oriented}, |H_0|={len(verts_hv)}, |B_0|={len(bad_qks)}/{len(qks)}, val_H0(B_0)={val}")
    for idx, p in mu:
        q, res, sz = bad_qks[idx]
        q_list = [u for u in range(n) if (q >> u) & 1]
        c_hv_list = [u for u in verts_hv if (bad_covs_hv[idx] >> u) & 1]
        print(f"  prob={p}: Q={q_list}, N_H0^+[Q]={c_hv_list}, |N_D^+[Phi_0(Q)]|={sz}/{n}")


print("=== 1. Exact certificates for H_v black-box barrier on C_11 ===")
inspect_hv_barrier(11, [1, 3, 4, 5])
inspect_hv_barrier(11, [1, 3, 5, 9])

print("\n=== 2. Checking if any C_13(S) has STRICT barrier val_H0(B_0) > 1/2 ===")
strict_cnt = 0
max_val = Fraction(0)
best_13 = None
for mask in range(1, (1 << 12) - 1):  # exclude complete graph
    S = [d + 1 for d in range(12) if (mask >> d) & 1]
    out_mask = make_circulant(13, S)
    val, n_bad, n_q, _ = check_hv_barrier_vertex(13, out_mask, [1] * 13, 0)
    if val > max_val:
        max_val = val
        best_13 = (S, val, n_bad, n_q)
    if val > Fraction(1, 2):
        strict_cnt += 1
        if strict_cnt <= 5:
            print(f"  [STRICT > 1/2!] C_13({S}): val_H0(B_0) = {val} (|B_0|={n_bad}/{n_q})")
print(f"C_13 summary: strict_barriers={strict_cnt}, max_val={max_val}, best={best_13}")
if best_13 and best_13[1] > Fraction(1, 2):
    inspect_hv_barrier(13, best_13[0])

print("\n=== 3. Testing black-box M(v) modified-weight barrier on circulants C_n(S), f = 1 ===")
for n in range(7, 14):
    limit = (1 << (n - 1)) - 1
    mv_bars = []
    for mask in range(1, limit):
        S = [d + 1 for d in range(n - 1) if (mask >> d) & 1]
        out_mask = make_circulant(n, S)
        full = (1 << n) - 1
        in0 = sum((1 << u) for u in range(n) if (out_mask[u] & 1))
        m0 = full & ~(1 | out_mask[0] | in0)
        if m0 == 0:
            continue
        verts_m0 = [u for u in range(n) if (m0 >> u) & 1]
        # reach2 in D
        r2 = [0] * n
        for u in range(n):
            m = out_mask[u]
            ru = (1 << u) | m
            while m:
                lsb = m & -m
                ru |= out_mask[lsb.bit_length() - 1]
                m ^= lsb
            r2[u] = ru
        qks = all_qks(n, out_mask, m0)
        bad_covs_m0 = []
        for q in qks:
            reach = r2[0]
            m = q
            while m:
                lsb = m & -m
                reach |= r2[lsb.bit_length() - 1]
                m ^= lsb
            is_qk = (reach == full)
            c_full = cov_of(out_mask, q | 1)
            if (not is_qk) or (2 * c_full.bit_count() < n):
                bad_covs_m0.append(cov_of(out_mask, q) & m0)
        val, _ = exact_game_val(verts_m0, bad_covs_m0)
        if val >= Fraction(1, 2):
            mv_bars.append((S, val, len(bad_covs_m0), len(qks)))
    print(f"  n={n:2d}: M(v) barriers = {len(mv_bars)}" + (f" (e.g. C_{n}({mv_bars[0][0]}): val={mv_bars[0][1]}, |B|={mv_bars[0][2]}/{mv_bars[0][3]})" if mv_bars else ""))
