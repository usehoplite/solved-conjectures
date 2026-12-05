import random
from fractions import Fraction
from probe_target1_3 import all_qks, n_plus_closed, exact_simplex_max

def check_jss_lp(adj, n):
    qks = all_qks(adj, n)
    m = len(qks)
    c = [Fraction(0)] * m + [Fraction(1)]
    A, b = [], []
    A.append([Fraction(1)] * m + [Fraction(0)]); b.append(Fraction(1))
    A.append([Fraction(-1)] * m + [Fraction(0)]); b.append(Fraction(-1))
    for u in range(n):
        A.append([Fraction(1 if u in q else 0) for q in qks] + [Fraction(1)]); b.append(Fraction(1))
        A.append([Fraction(-1 if ((n_plus_closed(adj, q) >> u) & 1) else 0) for q in qks] + [Fraction(1)]); b.append(Fraction(0))
    st, val, x = exact_simplex_max(c, A, b)
    return st, val, x[:m] if x else None, qks

rng = random.Random(2003)
passed_gen_dmk = 0
for trial in range(40):
    nh = rng.randint(4, 6)
    nk = rng.randint(3, 5)
    ah = [0] * nh
    for u in range(nh):
        for v in range(nh):
            if u != v and rng.random() < 0.45:
                ah[u] |= (1 << v)
    for v in range(nh):
        if not any((ah[u] >> v) & 1 for u in range(nh)):
            u = (v + 1) % nh
            ah[u] |= (1 << v)
    st, val, mu_h, qks_h = check_jss_lp(ah, nh)
    if st != "optimal" or val < Fraction(1, 2):
        continue
    n = nh + nk
    ad = [0] * n
    for u in range(nh):
        ad[u] = ah[u]
    A_sets = [set() for _ in range(nk)]
    for h in range(nh):
        k = rng.randint(0, nk - 1)
        A_sets[k].add(h)
        ad[nh + k] |= (1 << h)
        ad[h] |= (1 << (nh + k))
    for k in range(nk):
        if not A_sets[k]:
            h = rng.randint(0, nh - 1)
            A_sets[k].add(h)
            ad[h] |= (1 << (nh + k))
        for h in range(nh):
            if rng.random() < 0.35:
                A_sets[k].add(h)
                ad[h] |= (1 << (nh + k))
                if rng.random() < 0.6:
                    ad[nh + k] |= (1 << h)
    theta = []
    for k in range(nk):
        Ak_mask = sum(1 << h for h in A_sets[k])
        pk = Fraction(0)
        rk = Fraction(0)
        qk = Fraction(0)
        for q, w in zip(qks_h, mu_h):
            if w == 0: continue
            q_mask = sum(1 << h for h in q)
            c_mask = n_plus_closed(ah, q)
            if q_mask & Ak_mask:
                pk += w
            elif not (c_mask & Ak_mask):
                rk += w
            else:
                qk += w
        assert rk <= Fraction(1, 2)
        if pk + rk >= Fraction(1, 2):
            theta.append(Fraction(0))
        else:
            th = (Fraction(1, 2) - rk) / qk
            assert Fraction(0) <= th <= Fraction(1)
            theta.append(th)
    for h in range(nh):
        pr_in = sum(w for q, w in zip(qks_h, mu_h) if h in q)
        pr_cov = sum(w for q, w in zip(qks_h, mu_h) if (n_plus_closed(ah, q) >> h) & 1)
        assert pr_in <= Fraction(1, 2) and pr_cov >= Fraction(1, 2)
    for k in range(nk):
        Ak_mask = sum(1 << h for h in A_sets[k])
        pr_in = Fraction(0)
        pr_cov = Fraction(0)
        for q, w in zip(qks_h, mu_h):
            if w == 0: continue
            q_mask = sum(1 << h for h in q)
            c_mask = n_plus_closed(ah, q)
            if q_mask & Ak_mask:
                pr_cov += w
            elif not (c_mask & Ak_mask):
                pr_in += w
                pr_cov += w
            else:
                pr_in += w * theta[k]
                pr_cov += w * theta[k]
        assert pr_in <= Fraction(1, 2), f"k={k} pr_in={pr_in}"
        assert pr_cov >= Fraction(1, 2), f"k={k} pr_cov={pr_cov}"
    for q, w in zip(qks_h, mu_h):
        if w == 0: continue
        q_mask = sum(1 << h for h in q)
        c_mask = n_plus_closed(ah, q)
        req = []
        opt = []
        for k in range(nk):
            Ak_mask = sum(1 << h for h in A_sets[k])
            if q_mask & Ak_mask:
                continue
            elif not (c_mask & Ak_mask):
                req.append(nh + k)
            else:
                opt.append(nh + k)
        for Q in [list(q) + req, list(q) + req + opt]:
            for u in Q:
                for v in Q:
                    assert not ((ad[u] >> v) & 1)
            m1 = n_plus_closed(ad, Q)
            m2 = m1
            for u in range(n):
                if (m1 >> u) & 1:
                    m2 |= ad[u]
            assert m2 == (1 << n) - 1
    passed_gen_dmk += 1

print(f"Generalized Digon-Kernel JSS Lift: {passed_gen_dmk}/{passed_gen_dmk} exact Fraction PASS")

adj12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
d2k = [0]*4
for i in range(4):
    for x in range(4, 12):
        if (adj12[i] >> x) & 1:
            for j in range(4):
                if j != i and ((adj12[x] >> j) & 1):
                    d2k[i] |= (1 << j)
print("Irred |K|=4 ori n=12 D^(2)[K]:", d2k, "QKs of D^(2)[K]:", all_qks(d2k, 4))
qks12 = all_qks(adj12, 12)
k_ints12 = sorted(set(tuple(x for x in q if x < 4) for q in qks12))
print("  Actual Q cap K in D:", k_ints12)
missing_d2k = [q for q in all_qks(d2k, 4) if q not in k_ints12]
print("  QKs of D^(2)[K] NOT realizable as Q cap K in D:", missing_d2k)
