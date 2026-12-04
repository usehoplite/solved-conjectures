import subprocess
from fractions import Fraction

def get_qks(n, out):
    all_m = (1 << n) - 1
    qks, covs = [], []
    for mask in range(1, 1 << n):
        indep = True
        cov1 = mask
        for u in range(n):
            if (mask >> u) & 1:
                if out[u] & mask:
                    indep = False
                    break
                cov1 |= out[u]
        if not indep:
            continue
        cov2 = cov1
        for u in range(n):
            if (cov1 >> u) & 1:
                cov2 |= out[u]
        if cov2 == all_m:
            qks.append(mask)
            covs.append(cov1)
    return qks, covs

def check_weights_exact(n, qks, covs, weights):
    assert sum(weights) == 1
    assert all(w >= 0 for w in weights)
    max_q = max(sum(weights[i] for i in range(len(qks)) if (qks[i] >> v) & 1) for v in range(n))
    min_c = min(sum(weights[i] for i in range(len(qks)) if (covs[i] >> v) & 1) for v in range(n))
    return max_q, min_c

def exact_simplex_strongsim(n, qks, covs):
    m = len(qks)
    A = []
    b = []
    A.append([Fraction(1)] * m + [Fraction(0)])
    b.append(Fraction(1))
    A.append([Fraction(-1)] * m + [Fraction(0)])
    b.append(Fraction(-1))
    for v in range(n):
        A.append([Fraction(1 if ((q >> v) & 1) else 0) for q in qks] + [Fraction(0)])
        b.append(Fraction(1, 2))
    for v in range(n):
        A.append([Fraction(-1 if ((c >> v) & 1) else 0) for c in covs] + [Fraction(1)])
        b.append(Fraction(0))

    num_rows = len(A)
    num_vars = m + 1
    cols = num_vars + num_rows + 2
    x0_col = num_vars + num_rows
    rhs_col = num_vars + num_rows + 1
    T = [[Fraction(0)] * cols for _ in range(num_rows + 1)]
    basis = [num_vars + i for i in range(num_rows)]
    for i in range(num_rows):
        for j in range(num_vars):
            T[i][j] = A[i][j]
        T[i][num_vars + i] = Fraction(1)
        T[i][x0_col] = Fraction(-1)
        T[i][rhs_col] = b[i]

    def pivot(r, col):
        basis[r] = col
        piv = T[r][col]
        row_r = T[r]
        for j in range(cols):
            row_r[j] /= piv
        for i in range(num_rows + 1):
            if i == r:
                continue
            factor = T[i][col]
            if factor != 0:
                row_i = T[i]
                for j in range(cols):
                    row_i[j] -= factor * row_r[j]

    min_b_row = min(range(num_rows), key=lambda i: T[i][rhs_col])
    if T[min_b_row][rhs_col] < 0:
        T[num_rows][x0_col] = Fraction(1)
        pivot(min_b_row, x0_col)
        while True:
            col = -1
            for j in range(x0_col + 1):
                if T[num_rows][j] < 0:
                    col = j
                    break
            if col == -1:
                break
            r = -1
            best_ratio = None
            for i in range(num_rows):
                if T[i][col] > 0:
                    ratio = T[i][rhs_col] / T[i][col]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[r]):
                        best_ratio = ratio
                        r = i
            assert r != -1
            pivot(r, col)
        if T[num_rows][rhs_col] < 0:
            return None, None
        if x0_col in basis:
            r = basis.index(x0_col)
            for j in range(x0_col):
                if T[r][j] != 0:
                    pivot(r, j)
                    break

    for j in range(cols):
        T[num_rows][j] = Fraction(0)
    T[num_rows][m] = Fraction(-1)
    for i in range(num_rows):
        col = basis[i]
        if col < num_vars and T[num_rows][col] != 0:
            factor = T[num_rows][col]
            for j in range(cols):
                T[num_rows][j] -= factor * T[i][j]

    while True:
        col = -1
        for j in range(x0_col):
            if T[num_rows][j] < 0:
                col = j
                break
        if col == -1:
            break
        r = -1
        best_ratio = None
        for i in range(num_rows):
            if T[i][col] > 0:
                ratio = T[i][rhs_col] / T[i][col]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[r]):
                    best_ratio = ratio
                    r = i
        assert r != -1
        pivot(r, col)

    x = [Fraction(0)] * num_vars
    for i in range(num_rows):
        if basis[i] < num_vars:
            x[basis[i]] = T[i][rhs_col]
    return x[m], x[:m]

def main():
    res = subprocess.run(['/tmp/dump_n8_2cover_fails'], capture_output=True, text=True, check=True)
    lines = [l.strip() for l in res.stdout.strip().splitlines() if l.strip()]
    print(f"Total n=8 source-free non-2-acyclic 2-cover-fail classes: {len(lines)}")
    min_beta = Fraction(1, 1)
    for idx, line in enumerate(lines):
        parts = list(map(int, line.split()))
        sc, semi, trans = parts[0], parts[1], parts[2]
        out = parts[3:]
        qks, covs = get_qks(8, out)
        w_found = None
        tag = ""
        s1 = [i for i, q in enumerate(qks) if bin(q).count('1') == 1]
        for name, idxs in [("UNIF-SZ1", s1), ("UNIF-ALL", list(range(len(qks))))]:
            if not idxs:
                continue
            w = [Fraction(1, len(idxs)) if i in idxs else Fraction(0) for i in range(len(qks))]
            mq, mc = check_weights_exact(8, qks, covs, w)
            if mq <= Fraction(1, 2) and mc >= Fraction(1, 2):
                w_found = w
                tag = name
                beta = mc
                break
        if w_found is None:
            beta, w_found = exact_simplex_strongsim(8, qks, covs)
            assert beta is not None
            mq, mc = check_weights_exact(8, qks, covs, w_found)
            assert mq <= Fraction(1, 2) and mc == beta
            tag = "EXACT-LP"
        assert beta >= Fraction(1, 2)
        if beta < min_beta:
            min_beta = beta
        supp = [(qks[i], str(w_found[i])) for i in range(len(qks)) if w_found[i] > 0]
        print(f"#{idx:2d} sc={sc} semi={semi} trans={trans} QKs={len(qks):2d} [{tag:8s}] max_Q={mq} min_N+={mc} |supp|={len(supp)}")
        if sc == 1 and semi == 0 and trans == 0:
            print(f"     REDUCED out={out} supp={supp}")
    print(f"ALL {len(lines)} classes EXACTLY verified StrongSim! min_beta = {min_beta}")

if __name__ == '__main__':
    main()
