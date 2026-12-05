import random
from fractions import Fraction

def get_qks(n, adj):
    all_v = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        indep = True
        n1 = mask
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if adj[u] & mask:
                indep = False
                break
            n1 |= adj[u]
            m ^= lb
        if not indep:
            continue
        n2 = n1
        m = n1
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            n2 |= adj[u]
            m ^= lb
        if n2 == all_v:
            qks.append((mask, n1))
    return qks

def exact_wlqk_lp(n, cov_masks, extra_w_constraints=None):
    cov_masks = list(dict.fromkeys(cov_masks))
    if extra_w_constraints is None:
        extra_w_constraints = []
    m_cov = len(cov_masks)
    m_ext = len(extra_w_constraints)
    num_vars = m_cov + m_ext + 1 + n
    z_col = m_cov + m_ext
    s_start = z_col + 1
    tab = [[Fraction(0)] * (num_vars + 1) for _ in range(n + 2)]
    for v in range(n):
        for i, cm in enumerate(cov_masks):
            if (cm >> v) & 1:
                tab[v][i] = Fraction(-1)
        for j, (coeffs, rhs) in enumerate(extra_w_constraints):
            tab[v][m_cov + j] = -Fraction(coeffs[v])
        tab[v][z_col] = Fraction(1)
        tab[v][s_start + v] = Fraction(1)
        tab[v][num_vars] = Fraction(0)
    for i in range(m_cov):
        tab[n][i] = Fraction(1)
    tab[n][num_vars] = Fraction(1)
    tab[n + 1][z_col] = Fraction(-1)
    for j, (coeffs, rhs) in enumerate(extra_w_constraints):
        tab[n + 1][m_cov + j] = Fraction(rhs)

    basis = [s_start + v for v in range(n)] + [0]
    for r in range(n + 2):
        if r == n: continue
        f = tab[r][0]
        if f != 0:
            for c in range(num_vars + 1):
                tab[r][c] -= f * tab[n][c]

    while True:
        ent = -1
        for c in range(num_vars):
            if tab[n + 1][c] < 0:
                ent = c
                break
        if ent == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(n + 1):
            a = tab[r][ent]
            if a > 0:
                ratio = tab[r][num_vars] / a
                if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    leave = r
                    best_ratio = ratio
        if leave == -1:
            raise RuntimeError("Unbounded dual (infeasible primal)")
        piv = tab[leave][ent]
        for c in range(num_vars + 1):
            tab[leave][c] /= piv
        for r in range(n + 2):
            if r == leave: continue
            f = tab[r][ent]
            if f != 0:
                for c in range(num_vars + 1):
                    tab[r][c] -= f * tab[leave][c]
        basis[leave] = ent

    x = [Fraction(0)] * num_vars
    for r in range(n + 1):
        x[basis[r]] = tab[r][num_vars]
    val = x[z_col] - sum(Fraction(rhs) * x[m_cov + j] for j, (_, rhs) in enumerate(extra_w_constraints))
    w = [tab[n + 1][s_start + v] for v in range(n)]
    return val, w, x[:m_cov]

rng = random.Random(42)
fails = 0
for trial in range(500):
    n = 8
    adj = [0] * n
    k1 = rng.choice([[0], [0, 1]])
    k2 = rng.choice([[4], [4, 5]])
    for u in range(n):
        for v in range(n):
            if u == v: continue
            if u in k1 and v in k1: continue
            if u in k2 and v in k2: continue
            if rng.random() < 0.45:
                adj[u] |= 1 << v
    for v in range(4):
        if v not in k1:
            adj[rng.choice(k1)] |= 1 << v
    for v in range(4, 8):
        if v not in k2:
            adj[rng.choice(k2)] |= 1 << v
    qks = get_qks(n, adj)
    all_v = (1 << n) - 1
    sp = any((n1 | n2) == all_v for _, n1 in qks for _, n2 in qks)
    if not sp:
        fails += 1
        print("Two-OKP FAIL:", k1, k2, adj)
        break
print("1. Two-OKP => Strong-P fails:", fails, "/ 500")

adj = [0] * 8
adj[0] |= 1 << 1
for m in (5, 6, 7):
    adj[m] |= 1 << 0
    adj[1] |= 1 << m
    for b in (2, 3, 4):
        adj[m] |= 1 << b
adj[2] |= 1 << 3; adj[3] |= 1 << 4; adj[4] |= 1 << 2
adj[5] |= 1 << 6; adj[6] |= 1 << 7; adj[7] |= 1 << 5

qks = get_qks(8, adj)
q0 = [(q, c) for q, c in qks if not ((q >> 1) & 1)]
cov0 = [c for _, c in q0]
t_un, w_un, _ = exact_wlqk_lp(8, cov0)
c1 = [1, 0, 0, 0, 0, 1, 1, 1]
t_c1, w_c1, _ = exact_wlqk_lp(8, cov0, [(c1, Fraction(1, 2))])
c2 = [-1, -1, Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2), 0, 0, 0]
t_c2, w_c2, _ = exact_wlqk_lp(8, cov0, [(c2, Fraction(-1, 2))])
print("2. H_tilde(3,3) barrier:")
print("   unconstrained:", t_un, "w=", w_un)
print("   w(u*)+w(M^-)<=1/2:", t_c1, "w=", w_c1)
print("   w_u+w_a+w_B/2>=1/2:", t_c2, "w=", w_c2)
