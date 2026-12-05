#!/usr/bin/env python3
"""Exact Fraction audit of Lane 204: Lemma 2.0, Thm 3.1, Thm 3.2."""
from fractions import Fraction
import random

def is_indep(out, S):
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        if out[u] & S:
            return False
        m ^= (1 << u)
    return True

def n_plus_closed(out, S):
    c = S
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        c |= out[u]
        m ^= (1 << u)
    return c

def is_qk(n, out, S):
    if not is_indep(out, S):
        return False
    c1 = n_plus_closed(out, S)
    c2 = n_plus_closed(out, c1)
    return c2 == (1 << n) - 1

def in_masks(n, out):
    inm = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            v = (m & -m).bit_length() - 1
            inm[v] |= (1 << u)
            m ^= (1 << v)
    return inm

def all_qks(n, out):
    inm = in_masks(n, out)
    res = []
    def bt(i, cur, forb):
        if i == n:
            if is_qk(n, out, cur):
                res.append(cur)
            return
        bt(i + 1, cur, forb)
        if not ((forb >> i) & 1):
            bt(i + 1, cur | (1 << i), forb | out[i] | inm[i])
    bt(0, 0, 0)
    return res

def is_source_free(n, out):
    inm = in_masks(n, out)
    return all(inm[v] != 0 for v in range(n))

def verify_jss_dist(n, out, dist, require_qk=True):
    if sum(dist.values()) != Fraction(1):
        return False
    inc = [Fraction(0)] * n
    cov = [Fraction(0)] * n
    for S, w in dist.items():
        if w < 0:
            return False
        if w == 0:
            continue
        if require_qk:
            if not is_qk(n, out, S):
                return False
        else:
            if not is_indep(out, S):
                return False
        c = n_plus_closed(out, S)
        for v in range(n):
            if (S >> v) & 1: inc[v] += w
            if (c >> v) & 1: cov[v] += w
    return all(inc[v] <= Fraction(1, 2) and cov[v] >= Fraction(1, 2) for v in range(n))

def solve_jss_exact(n, out):
    qks = all_qks(n, out)
    if not qks:
        return None
    full = (1 << n) - 1
    covs = [n_plus_closed(out, q) for q in qks]
    for i in range(len(qks)):
        qi, ci = qks[i], covs[i]
        for j in range(i + 1, len(qks)):
            if (qi & qks[j]) == 0 and (ci | covs[j]) == full:
                return {qi: Fraction(1, 2), qks[j]: Fraction(1, 2)}
    m = len(qks)
    inc = [0] * n
    cov = [0] * n
    for q, c in zip(qks, covs):
        for v in range(n):
            if (q >> v) & 1: inc[v] += 1
            if (c >> v) & 1: cov[v] += 1
    if all(2 * inc[v] <= m and 2 * cov[v] >= m for v in range(n)):
        return {q: Fraction(1, m) for q in qks}
    import numpy as np
    from scipy.optimize import linprog
    A_ub = np.zeros((2 * n, m), dtype=float)
    b_ub = np.zeros(2 * n, dtype=float)
    for v in range(n):
        for i, (q, c) in enumerate(zip(qks, covs)):
            if (q >> v) & 1: A_ub[v, i] = 1.0
            if (c >> v) & 1: A_ub[n + v, i] = -1.0
        b_ub[v] = 0.5
        b_ub[n + v] = -0.5
    A_ub_t = np.hstack([A_ub, np.ones((2 * n, 1))])
    A_eq_t = np.hstack([np.ones((1, m)), np.zeros((1, 1))])
    c_obj = np.zeros(m + 1)
    c_obj[-1] = -1.0
    bounds = [(0, None)] * m + [(None, None)]
    res = linprog(c_obj, A_ub=A_ub_t, b_ub=b_ub, A_eq=A_eq_t, b_eq=np.array([1.0]), bounds=bounds, method="highs")
    if not res.success or res.x[-1] < -1e-9:
        return None
    p_flt = res.x[:m]
    for lim in (100, 1000, 10000, 1000000):
        dist = {}
        for i, val in enumerate(p_flt):
            if val > 1e-10:
                dist[qks[i]] = Fraction(val).limit_denominator(lim)
        tot = sum(dist.values())
        if tot == 0:
            continue
        dist = {q: w / tot for q, w in dist.items()}
        if verify_jss_dist(n, out, dist, require_qk=True):
            return dist
    return None

def lemma_2_0_relaxed_jss(n, out):
    if n == 0:
        return {0: Fraction(1)}
    inm = in_masks(n, out)
    sources = [v for v in range(n) if inm[v] == 0]
    if not sources:
        dist = solve_jss_exact(n, out)
        assert dist is not None
        return dist
    s = sources[0]
    rem1 = [v for v in range(n) if v != s and not ((out[s] >> v) & 1)]
    rem2 = [v for v in range(n) if v != s]
    def sub_dist(rem):
        k = len(rem)
        idx_map = {v: i for i, v in enumerate(rem)}
        sub_out = [0] * k
        for i, u in enumerate(rem):
            m = out[u]
            while m:
                v = (m & -m).bit_length() - 1
                if v in idx_map:
                    sub_out[i] |= (1 << idx_map[v])
                m ^= (1 << v)
        d = lemma_2_0_relaxed_jss(k, sub_out)
        lifted = {}
        for S, w in d.items():
            orig = 0
            for i in range(k):
                if (S >> i) & 1:
                    orig |= (1 << rem[i])
            lifted[orig] = lifted.get(orig, Fraction(0)) + w
        return lifted
    d1 = sub_dist(rem1)
    d2 = sub_dist(rem2)
    res = {}
    for S, w in d1.items():
        kS = S | (1 << s)
        res[kS] = res.get(kS, Fraction(0)) + w * Fraction(1, 2)
    for S, w in d2.items():
        res[S] = res.get(S, Fraction(0)) + w * Fraction(1, 2)
    return res

print("=== AUDIT 1.1: Lemma 2.0 (120 random + adversarial digraphs) ===")
rng = random.Random(20601)
l20_pass = 0
l20_non_qk_count = 0
adversarial_F = [
    (1, [0]),
    (2, [0, 0]),
    (3, [0b10, 0b100, 0]),
    (4, [0b10, 0b100, 0b1000, 0]),
    (4, [0b1110, 0, 0, 0]),
    (5, [0b10, 0b100, 0b1000, 0b10000, 0b1000]),
    (6, [0b10, 0, 0b1000, 0b10000, 0b100, 0]),
]
for nF, outF in adversarial_F:
    d = lemma_2_0_relaxed_jss(nF, outF)
    assert verify_jss_dist(nF, outF, d, require_qk=False)
    if not verify_jss_dist(nF, outF, d, require_qk=True):
        l20_non_qk_count += 1
    l20_pass += 1

for t in range(113):
    nF = rng.randint(1, 7)
    p = rng.choice([0.0, 0.15, 0.3, 0.5, 0.7])
    outF = [0] * nF
    for u in range(nF):
        for v in range(nF):
            if u != v and rng.random() < p:
                outF[u] |= (1 << v)
    d = lemma_2_0_relaxed_jss(nF, outF)
    assert verify_jss_dist(nF, outF, d, require_qk=False)
    if not verify_jss_dist(nF, outF, d, require_qk=True):
        l20_non_qk_count += 1
    l20_pass += 1
print(f"  [PASS] Lemma 2.0: {l20_pass}/120 exact Fraction Relaxed-JSS pass ({l20_non_qk_count}/120 have non-QK support sets due to sources).")

print("\n=== AUDIT 1.3A: Theorem 3.1 (Half-Blocker Independent-Set JSS Lift) ===")
def lift_thm_3_1(nH, outH, muH, K_specs):
    mK = len(K_specs)
    nD = nH + mK
    outD = outH[:] + [0] * mK
    inH = in_masks(nH, outH)
    for idx, (Ak, Bk, ck) in enumerate(K_specs):
        k = nH + idx
        assert Ak != 0 and (Ak & Bk) == 0
        n_minus_Ak = 0
        m = Ak
        while m:
            a = (m & -m).bit_length() - 1
            n_minus_Ak |= inH[a]
            m ^= (1 << a)
        assert (Bk & ~n_minus_Ak) == 0
        Uk = (inH[ck] | (1 << ck)) & ~Ak
        assert (Uk & Bk) == 0
        mu_iter = Uk
        while mu_iter:
            u = (mu_iter & -mu_iter).bit_length() - 1
            mb = Bk
            while mb:
                b = (mb & -mb).bit_length() - 1
                assert ((outH[u] >> b) & 1) or ((outH[b] >> u) & 1)
                mb ^= (1 << b)
            mu_iter ^= (1 << u)
        m = Ak
        while m:
            a = (m & -m).bit_length() - 1
            outD[a] |= (1 << k)
            m ^= (1 << a)
        outD[k] |= Bk
    cur_dist = dict(muH)
    for idx, (Ak, Bk, ck) in enumerate(K_specs):
        k = nH + idx
        n_minus_Ak = 0
        m = Ak
        while m:
            a = (m & -m).bit_length() - 1
            n_minus_Ak |= inH[a]
            m ^= (1 << a)
        pk = betak = rk = qk = Fraction(0)
        for Q, w in muH.items():
            if Q & Ak:
                pk += w
            elif Q & Bk:
                betak += w
            elif (Q & n_minus_Ak) == 0:
                rk += w
            else:
                qk += w
        assert pk + betak + rk + qk == Fraction(1)
        assert rk <= Fraction(1, 2) and betak <= Fraction(1, 2)
        theta = Fraction(0) if qk == 0 else min(Fraction(1), (Fraction(1, 2) - rk) / qk)
        assert Fraction(0) <= theta <= Fraction(1)
        new_dist = {}
        for Q, w in cur_dist.items():
            QH = Q & ((1 << nH) - 1)
            if QH & Ak:
                new_dist[Q] = new_dist.get(Q, Fraction(0)) + w
            elif QH & Bk:
                new_dist[Q] = new_dist.get(Q, Fraction(0)) + w
            elif (QH & n_minus_Ak) == 0:
                Qk = Q | (1 << k)
                new_dist[Qk] = new_dist.get(Qk, Fraction(0)) + w
            else:
                if theta > 0:
                    Qk = Q | (1 << k)
                    new_dist[Qk] = new_dist.get(Qk, Fraction(0)) + w * theta
                if theta < 1:
                    new_dist[Q] = new_dist.get(Q, Fraction(0)) + w * (1 - theta)
        cur_dist = new_dist
    assert verify_jss_dist(nD, outD, cur_dist, require_qk=True)
    return nD, outD, cur_dist

t31_pass = t31_bk2 = t31_multiK = t31_nonsc = 0
rng31 = random.Random(20631)
while t31_pass < 150:
    nH = rng31.randint(4, 7)
    outH = [0] * nH
    if t31_pass % 5 == 0 and nH >= 6:
        outH[0] |= 1<<1; outH[1] |= 1<<2; outH[2] |= 1<<0
        for i in range(3, nH):
            outH[i] |= 1 << (3 + (i - 3 + 1) % (nH - 3))
        t31_nonsc += 1
    else:
        for u in range(nH):
            for v in range(nH):
                if u != v and rng31.random() < 0.45:
                    outH[u] |= (1 << v)
    if not is_source_free(nH, outH):
        continue
    inH = in_masks(nH, outH)
    specs = []
    for ck in range(nH):
        n_minus_c = inH[ck] | (1 << ck)
        for _ in range(15):
            Ak = rng31.randint(1, (1 << nH) - 1)
            Uk = n_minus_c & ~Ak
            n_minus_Ak = 0
            m = Ak
            while m:
                a = (m & -m).bit_length() - 1
                n_minus_Ak |= inH[a]
                m ^= (1 << a)
            cand_B = n_minus_Ak & ~Ak & ~Uk
            valid_B = 0
            m = cand_B
            while m:
                b = (m & -m).bit_length() - 1
                adj_b = outH[b] | inH[b]
                if (Uk & ~adj_b) == 0:
                    valid_B |= (1 << b)
                m ^= (1 << b)
            if valid_B.bit_count() >= 2 or (t31_pass % 7 == 0 and valid_B.bit_count() >= 0):
                specs.append((Ak, valid_B, ck))
                break
    if not specs:
        continue
    muH = solve_jss_exact(nH, outH)
    if muH is None:
        continue
    k_cnt = min(len(specs), rng31.randint(1, 3))
    chosen = rng31.sample(specs, k_cnt)
    if k_cnt >= 2 and t31_pass % 3 == 0:
        chosen[1] = chosen[0]
    lift_thm_3_1(nH, outH, muH, chosen)
    t31_pass += 1
    if any(Bk.bit_count() >= 2 for _, Bk, _ in chosen):
        t31_bk2 += 1
    if len(chosen) >= 2:
        t31_multiK += 1
print(f"  [PASS] Theorem 3.1: {t31_pass}/150 exact Fraction lifts pass ({t31_bk2} with |B_k|>=2, {t31_multiK} with |K|>=2, {t31_nonsc} disconnected H).")

print("\n=== AUDIT 1.3B: Theorem 3.2 (Source-Absorbed Serial-Star Lift) ===")
def lift_thm_3_2(nH, outH, muH, star_specs):
    nD = nH
    outD = outH[:]
    star_nodes = []
    for a_i, has_digon, s_flags in star_specs:
        k_i = nD
        nD += 1
        outD.append(0)
        outD[a_i] |= (1 << k_i)
        if has_digon:
            outD[k_i] |= (1 << a_i)
        s_list = []
        for to_a in s_flags:
            s = nD
            nD += 1
            outD.append(0)
            outD[k_i] |= (1 << s)
            if to_a:
                outD[s] |= (1 << a_i)
            s_list.append(s)
        star_nodes.append((a_i, k_i, s_list))
    cur_dist = dict(muH)
    for a_i, k_i, s_list in star_nodes:
        s_mask = 0
        for s in s_list:
            s_mask |= (1 << s)
        pi = qi = ri = Fraction(0)
        for Q, w in muH.items():
            c = n_plus_closed(outH, Q)
            if (Q >> a_i) & 1:
                pi += w
            elif (c >> a_i) & 1:
                qi += w
            else:
                ri += w
        assert pi + qi + ri == Fraction(1)
        assert pi <= Fraction(1, 2) and ri <= Fraction(1, 2)
        theta = Fraction(0) if qi == 0 else (Fraction(1, 2) - ri) / qi
        assert Fraction(0) <= theta <= Fraction(1)
        new_dist = {}
        for Q, w in cur_dist.items():
            QH = Q & ((1 << nH) - 1)
            c = n_plus_closed(outH, QH)
            if (QH >> a_i) & 1:
                new_dist[Q] = new_dist.get(Q, Fraction(0)) + w
            elif (c >> a_i) & 1:
                if theta > 0:
                    Qk = Q | (1 << k_i)
                    new_dist[Qk] = new_dist.get(Qk, Fraction(0)) + w * theta
                if theta < 1:
                    Qs = Q | s_mask
                    new_dist[Qs] = new_dist.get(Qs, Fraction(0)) + w * (1 - theta)
            else:
                Qk = Q | (1 << k_i)
                new_dist[Qk] = new_dist.get(Qk, Fraction(0)) + w
        cur_dist = new_dist
    assert verify_jss_dist(nD, outD, cur_dist, require_qk=True)
    return nD, outD, cur_dist

t32_pass = 0
rng32 = random.Random(20632)
while t32_pass < 120:
    nH = rng32.randint(3, 6)
    outH = [0] * nH
    if t32_pass % 5 == 0 and nH == 6:
        outH[0] |= 1<<1; outH[1] |= 1<<2; outH[2] |= 1<<0
        outH[3] |= 1<<4; outH[4] |= 1<<5; outH[5] |= 1<<3
    else:
        for u in range(nH):
            for v in range(nH):
                if u != v and rng32.random() < 0.45:
                    outH[u] |= (1 << v)
    if not is_source_free(nH, outH):
        continue
    muH = solve_jss_exact(nH, outH)
    if muH is None:
        continue
    m_stars = rng32.randint(1, 3)
    specs = []
    for _ in range(m_stars):
        a_i = rng32.randrange(nH)
        has_digon = rng32.choice([False, True])
        s_cnt = rng32.randint(0, 3)
        s_flags = [rng32.choice([False, True]) for _ in range(s_cnt)]
        specs.append((a_i, has_digon, s_flags))
    lift_thm_3_2(nH, outH, muH, specs)
    t32_pass += 1
print(f"  [PASS] Theorem 3.2: {t32_pass}/120 exact Fraction Serial-Star lifts pass (incl. digons, sinks, 3-cycle ears, multi-stars, disconnected H).")
