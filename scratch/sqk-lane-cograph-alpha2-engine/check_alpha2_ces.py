from itertools import combinations

def check_whis_exact(n, out_masks, w, S_mask):
    C = S_mask
    for i in range(n):
        if S_mask & (1 << i):
            C |= out_masks[i]
    uadj = [0] * n
    for i in range(n):
        for j in range(n):
            if (out_masks[i] & (1 << j)) or (out_masks[j] & (1 << i)):
                uadj[i] |= (1 << j)
    U_verts = [i for i in range(n) if not (C & (1 << i))]
    cov = sum(w[i] for i in range(n) if C & (1 << i))
    max_def = 0
    best_As = []
    for r in range(1, len(U_verts) + 1):
        for comb in combinations(U_verts, r):
            A = 0
            nb = 0
            wA = 0
            for u in comb:
                A |= (1 << u)
                nb |= (uadj[u] & C)
                wA += w[u]
            wnb = sum(w[c] for c in range(n) if nb & (1 << c))
            d = wA - wnb
            if d > max_def:
                max_def = d
                best_As = [A]
            elif d == max_def and d > 0:
                best_As.append(A)
    if max_def == 0:
        return 0, 0, 0, cov
    min_A = best_As[0]
    max_A = best_As[0]
    for A in best_As[1:]:
        min_A &= A
        max_A |= A
    assert min_A in best_As and max_A in best_As
    return max_def, min_A, max_A, cov

def verify_alpha2_ce(name, n, out_masks, w):
    uadj = [0] * n
    digons = 0
    for i in range(n):
        for j in range(i + 1, n):
            ij = bool(out_masks[i] & (1 << j))
            ji = bool(out_masks[j] & (1 << i))
            if ij or ji:
                uadj[i] |= (1 << j)
                uadj[j] |= (1 << i)
            if ij and ji:
                digons += 1
    for i, j, k in combinations(range(n), 3):
        if not (uadj[i] & (1 << j)) and not (uadj[i] & (1 << k)) and not (uadj[j] & (1 << k)):
            raise AssertionError(f"{name}: alpha >= 3 ({i},{j},{k})")
    wV = sum(w)
    print(f"=== {name}: n={n}, digons={digons}, wV={wV} ===")
    all_s_bad = True
    s_info = []
    for s in range(n):
        d, minA, maxA, cov = check_whis_exact(n, out_masks, w, 1 << s)
        in_nu = bool(uadj[s] & minA)
        if d == 0 or not in_nu:
            all_s_bad = False
        s_info.append((s, cov, d, in_nu))
    print("  all_s_bad (every singleton fails WH-IS with s in N_U(minA)):", all_s_bad)
    for s, cov, d, in_nu in s_info:
        print(f"    s={s}: cov={cov}, def={d}, s_in_NU(minA)={in_nu}")
    all_is = [1 << i for i in range(n)]
    for i, j in combinations(range(n), 2):
        if not (uadj[i] & (1 << j)):
            all_is.append((1 << i) | (1 << j))
    best_cov = -1
    maxcov_sets = []
    whis_pass = []
    for S in all_is:
        d, minA, maxA, cov = check_whis_exact(n, out_masks, w, S)
        if d == 0:
            whis_pass.append((S, cov))
        if cov > best_cov:
            best_cov = cov
            maxcov_sets = [(S, d, minA)]
        elif cov == best_cov:
            maxcov_sets.append((S, d, minA))
    print(f"  maxcov = {best_cov}, count = {len(maxcov_sets)}, sets = {[(bin(S), d) for S, d, _ in maxcov_sets]}")
    print(f"  total WH-IS passing sets = {len(whis_pass)}")
    for S, d, minA in maxcov_sets:
        if d > 0:
            C = S
            for i in range(n):
                if S & (1 << i): C |= out_masks[i]
            nuA = 0
            for i in range(n):
                if minA & (1 << i): nuA |= uadj[i]
            K = C & ~nuA
            A_v = [i for i in range(n) if minA & (1 << i)]
            K_v = [i for i in range(n) if K & (1 << i)]
            best_p_cov = -1
            best_ps = []
            for a in A_v:
                for k in K_v:
                    P = (1 << a) | (1 << k)
                    dp, _, _, cp = check_whis_exact(n, out_masks, w, P)
                    if cp > best_p_cov:
                        best_p_cov = cp
                        best_ps = [(P, dp, cp)]
                    elif cp == best_p_cov:
                        best_ps.append((P, dp, cp))
            print(f"  GBP on maxcov S={S}: A={A_v}, K={K_v}, best_pair_cov={best_p_cov}, results={[(bin(P), dp) for P, dp, _ in best_ps]}")

n = 10
out10 = [0] * n
out10[0] |= (1 << 1)
for k in range(5, 10): out10[0] |= (1 << k)
for a in range(2, 5): out10[a] |= (1 << 0)
for a in range(2, 5): out10[1] |= (1 << a)
for k in range(5, 10): out10[k] |= (1 << 1)
for i in range(3): out10[2 + i] |= (1 << (2 + (i + 1) % 3))
for i in range(5):
    out10[5 + i] |= (1 << (5 + (i + 1) % 5))
    out10[5 + i] |= (1 << (5 + (i + 2) % 5))
w10 = [12, 17, 10, 10, 10, 11, 11, 11, 11, 11]
verify_alpha2_ce("H_{10,survA}", n, out10, w10)

out8 = [202, 32, 162, 6, 7, 16, 8, 50]
w8 = [143, 1, 357, 1, 341, 489, 2, 1]
verify_alpha2_ce("H_{8,GBP}", 8, out8, w8)
