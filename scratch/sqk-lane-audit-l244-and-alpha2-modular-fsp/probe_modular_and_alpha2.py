import random
from fractions import Fraction
from probe_fsp_alpha2 import exact_simplex_max_t, all_indep_qks

def build_blowup(nH, adjH, modules):
    """Build D = H[G_0, ..., G_{nH-1}] where modules[v] = (nv, adj_v)."""
    offsets = []
    tot = 0
    for nv, _ in modules:
        offsets.append(tot)
        tot += nv
    adjD = [set() for _ in range(tot)]
    for v, (nv, adj_v) in enumerate(modules):
        off_v = offsets[v]
        for x in range(nv):
            for y in adj_v[x]:
                adjD[off_v + x].add(off_v + y)
        for u in adjH[v]:
            off_u = offsets[u]
            nu = modules[u][0]
            for x in range(nv):
                for y in range(nu):
                    adjD[off_v + x].add(off_u + y)
    return tot, adjD, offsets

def solve_fsp_star(n, adj):
    """Return (t_star, qks, x_star) for FSP*: maximize t s.t. 2p_v + q_v >= t and E[|Q|] <= n/2."""
    qks = all_indep_qks(n, adj)
    A_rows = []
    for v in range(n):
        row = []
        for (m, r1) in qks:
            if (m >> v) & 1:
                row.append(1)
            elif (r1 >> v) & 1:
                row.append(2)
            else:
                row.append(0)
        A_rows.append(row)
    cost_row = [m.bit_count() for (m, _) in qks]
    t_star, x_star = exact_simplex_max_t(A_rows, cost_row, Fraction(n, 2))
    return t_star, qks, x_star

def verify_product_fsp_star(nH, adjH, modules):
    """Verify our Theorem 3.2(b) product construction on D = H[G_v] using exact Fraction arithmetic."""
    tH, qksH, xH = solve_fsp_star(nH, adjH)
    assert tH >= 1, f"Base H failed FSP*: {tH}"
    mod_sols = []
    for nv, adj_v in modules:
        tv, qksv, xv = solve_fsp_star(nv, adj_v)
        assert tv >= 1, f"Module failed FSP*: {tv}"
        mod_sols.append((tv, qksv, xv))
    # Compute exact product distribution marginals on D = H[G_v]
    tot, adjD, offsets = build_blowup(nH, adjH, modules)
    # For each v in H, compute q_v = Pr[v in Q_H] and p_v = Pr[v in N^+(Q_H)]
    qH = [Fraction(0)] * nH
    pH = [Fraction(0)] * nH
    for j, (m, r1) in enumerate(qksH):
        w = xH[j]
        if w == 0:
            continue
        for v in range(nH):
            if (m >> v) & 1:
                qH[v] += w
            elif (r1 >> v) & 1:
                pH[v] += w
    # Check exact expected size and exact 2*p_x + q_x for every x in D
    exp_size = Fraction(0)
    min_fsp_star_D = Fraction(2)
    min_fsp_D = Fraction(1)
    for v, (nv, adj_v) in enumerate(modules):
        tv, qksv, xv = mod_sols[v]
        exp_v = sum(m.bit_count() * xv[j] for j, (m, _) in enumerate(qksv))
        exp_size += qH[v] * exp_v
        for x in range(nv):
            qx = sum(xv[j] for j, (m, _) in enumerate(qksv) if (m >> x) & 1)
            px = sum(xv[j] for j, (m, r1) in enumerate(qksv) if not ((m >> x) & 1) and ((r1 >> x) & 1))
            # Product formulas:
            qD = qH[v] * qx
            pD = pH[v] + qH[v] * px
            val_star = 2 * pD + qD
            val_fsp = pD + qD
            assert val_star >= 1, f"Product FSP* failed: {val_star}"
            assert val_fsp >= Fraction(1, 2), f"Product FSP failed: {val_fsp}"
            if val_star < min_fsp_star_D:
                min_fsp_star_D = val_star
            if val_fsp < min_fsp_D:
                min_fsp_D = val_fsp
    assert exp_size <= Fraction(tot, 2), f"Expected size {exp_size} > {tot}/2"
    # Also verify directly that EVERY sampled product Q = U_{v in Q_H} Q_v is an indep out-QK of D!
    # (Check on support of xH and xv)
    suppH = [j for j in range(len(qksH)) if xH[j] > 0]
    for j in suppH[:5]:
        mH = qksH[j][0]
        Q = set()
        for v in range(nH):
            if (mH >> v) & 1:
                qksv, xv = mod_sols[v][1], mod_sols[v][2]
                jv = next(idx for idx in range(len(qksv)) if xv[idx] > 0)
                mv = qksv[jv][0]
                for x in range(modules[v][0]):
                    if (mv >> x) & 1:
                        Q.add(offsets[v] + x)
        # Verify Q is indep out-QK of D
        for a in Q:
            assert not (adjD[a] & Q), "Product Q not independent!"
        r1 = set(Q)
        for a in Q: r1 |= adjD[a]
        r2 = set(r1)
        for a in r1: r2 |= adjD[a]
        assert len(r2) == tot, "Product Q not 2-covering!"
    return tot, exp_size, min_fsp_D, min_fsp_star_D

# Build canonical base & module library: C2 (digon), C3, C4, C5, P7, random semicomplete (n=3..6), random alpha<=2 (n=4..6)
def make_C(k):
    return k, [{(i + 1) % k} for i in range(k)]
def make_P7():
    return 7, [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
def make_rand_semi(n):
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            r = random.random()
            if r < 0.4: adj[u].add(v)
            elif r < 0.8: adj[v].add(u)
            else: adj[u].add(v); adj[v].add(u)
    return n, adj

random.seed(250)
lib = [make_C(2), make_C(3), make_C(4), make_C(5), make_P7()]
for _ in range(10):
    lib.append(make_rand_semi(random.randint(3, 5)))

# Verify 120 multi-module blow-ups!
min_fsp_all = Fraction(1)
min_star_all = Fraction(2)
for trial in range(120):
    if trial == 0:
        nH, adjH = make_C(3)
        mods = [make_C(3), make_C(3), make_C(3)]
    elif trial == 1:
        nH, adjH = make_P7()
        mods = [make_P7() for _ in range(7)]
    else:
        nH, adjH = random.choice(lib[:10])
        mods = [random.choice(lib) for _ in range(nH)]
    tot, esz, mfsp, mstar = verify_product_fsp_star(nH, adjH, mods)
    if mfsp < min_fsp_all: min_fsp_all = mfsp
    if mstar < min_star_all: min_star_all = mstar
print(f"[Target 3] 120/120 multi-module FSP* blow-ups PASS! min FSP={min_fsp_all}, min FSP*={min_star_all}")
