from fractions import Fraction
import itertools

def solve_fractional_cover(subsets, n_verts):
    m = len(subsets)
    cols = n_verts + m + 1
    tab = [[Fraction(0) for _ in range(cols)] for _ in range(m + 1)]
    for r, S in enumerate(subsets):
        for i in S:
            tab[r][i] = Fraction(1)
        tab[r][n_verts + r] = Fraction(1)
        tab[r][-1] = Fraction(1)
    for i in range(n_verts):
        tab[m][i] = Fraction(-1)
    basis = [n_verts + r for r in range(m)]

    while True:
        enter = -1
        for c in range(n_verts + m):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][-1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols)]
        basis[leave] = enter

    val = tab[m][-1]
    x = [tab[m][n_verts + r] for r in range(m)]
    y = [Fraction(0)] * n_verts
    for r in range(m):
        if basis[r] < n_verts:
            y[basis[r]] = tab[r][-1]
    assert all(v >= 0 for v in x)
    assert sum(x) == val
    for i in range(n_verts):
        cov = sum(x[r] for r, S in enumerate(subsets) if i in S)
        assert cov >= 1, f"Primal infeasible at {i}: {cov}"
    assert all(v >= 0 for v in y)
    assert sum(y) == val
    for S in subsets:
        assert sum(y[i] for i in S) <= 1
    return val, x, y

def decode_t7(code):
    out = [0] * 7
    bit = 0
    for i in range(7):
        for j in range(i + 1, 7):
            if (code >> bit) & 1:
                out[i] |= (1 << j)
            else:
                out[j] |= (1 << i)
            bit += 1
    return out

def is_c3(out, a, b, c):
    ab = (out[a] >> b) & 1
    bc = (out[b] >> c) & 1
    ca = (out[c] >> a) & 1
    return ab == bc == ca

def get_kp_subsets_t7(out):
    kp = []
    for sz in (3, 4):
        for comb in itertools.combinations(range(7), sz):
            if all(not is_c3(out, *tri) for tri in itertools.combinations(comb, 3)):
                kp.append(comb)
    return kp

classes = [(5617, 560), (9522, 5040), (22066, 1680), (85298, 240)]
for code, cnt in classes:
    out = decode_t7(code)
    scores = sorted(bin(o).count("1") for o in out)
    kp = get_kp_subsets_t7(out)
    n4 = sum(1 for S in kp if len(S) == 4)
    n3 = sum(1 for S in kp if len(S) == 3)
    val, x, y = solve_fractional_cover(kp, 7)
    print(f"Class {code:5d} (count={cnt:4d}, scores={scores}): n3={n3}, n4={n4}, EXACT chi_{{KP,f}} = {val} ({float(val):.6f})")
    supp = [(kp[r], x[r]) for r in range(len(kp)) if x[r] > 0]
    print(f"  Primal support ({len(supp)} sets): {[(S, str(w)) for S, w in supp]}")
    print(f"  Dual witness y: {[str(v) for v in y]}")
