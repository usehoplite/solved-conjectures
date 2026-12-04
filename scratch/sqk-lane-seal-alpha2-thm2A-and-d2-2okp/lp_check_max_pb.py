import random
from fractions import Fraction
import scipy.optimize as opt
import numpy as np

def check_graph_lp(n, out, inn):
    full = (1 << n) - 1
    def out_m(s):
        r = 0
        for i in range(n):
            if (s >> i) & 1: r |= out[i]
        return r
    def is_qk(q):
        oq = out_m(q)
        if oq & q: return False
        return (q | oq | out_m(oq)) == full

    qks = []
    qkp = [0]*n
    in_qk = 0
    for i in range(n):
        if is_qk(1 << i):
            qks.append(1 << i); in_qk |= 1 << i
        for j in range(i + 1, n):
            if not ((out[i] >> j) & 1) and not ((out[j] >> i) & 1):
                p = (1 << i) | (1 << j)
                if is_qk(p):
                    qks.append(p); in_qk |= p
                    qkp[i] |= 1 << j; qkp[j] |= 1 << i

    # Precompute Phi_QK rows: 2*w(N+[v]) + w(qkp[v]) <= 2*t  (minimize t, want t < 0.5)
    phi_rows = []
    for i in range(n):
        if (in_qk >> i) & 1:
            row = np.zeros(n + 1)
            m1 = (1 << i) | out[i]
            m2 = qkp[i]
            for k in range(n):
                if (m1 >> k) & 1: row[k] += 1.0
                if (m2 >> k) & 1: row[k] += 0.5
            row[n] = -1.0 # <= t
            phi_rows.append(row)

    # Precompute Phi(v) vectors
    phi_vec = []
    for i in range(n):
        v = np.zeros(n)
        m1 = (1 << i) | out[i]
        Mv = full & ~(out[i] | inn[i] | (1 << i))
        for k in range(n):
            if (m1 >> k) & 1: v[k] += 1.0
            if (Mv >> k) & 1: v[k] += 0.5
        phi_vec.append(v)

    best_t = 1.0
    best_cert = None

    for vs in range(n):
        Mv = full & ~(out[vs] | inn[vs] | (1 << vs))
        ustars = [u for u in range(n) if (Mv >> u) & 1] if Mv else [-1]
        for us in ustars:
            Is = (1 << vs) if us == -1 else ((1 << vs) | (1 << us))
            B = full & ~(Is | out_m(Is) | out_m(out_m(Is)))
            if B == 0:
                continue
            # Check if B has 2-QK (skip since Thm 2.A seals it)
            has2 = False
            for i in range(n):
                if not ((B >> i) & 1): continue
                for j in range(i + 1, n):
                    if not ((B >> j) & 1): continue
                    if not ((out[i] >> j) & 1) and not ((out[j] >> i) & 1):
                        ob = (out[i] | out[j]) & B
                        if (((1 << i) | (1 << j)) | ob | (out_m(ob) & B)) == B:
                            has2 = True; break
                if has2: break
            if has2:
                continue

            # Build LP: variables [w_0..w_{n-1}, t], minimize t
            A_ub = []
            b_ub = []
            # Phi(v) - Phi(vs) <= 0
            for v in range(n):
                if v == vs: continue
                row = np.zeros(n + 1)
                row[:n] = phi_vec[v] - phi_vec[vs]
                A_ub.append(row); b_ub.append(0.0)
            # If us != -1: w(N+_M[u]) - w(N+_M[us]) <= 0
            if us != -1:
                m_us = ((1 << us) | out[us]) & Mv
                for u in ustars:
                    if u == us: continue
                    m_u = ((1 << u) | out[u]) & Mv
                    row = np.zeros(n + 1)
                    for k in range(n):
                        if (m_u >> k) & 1: row[k] += 1.0
                        if (m_us >> k) & 1: row[k] -= 1.0
                    A_ub.append(row); b_ub.append(0.0)
            # Phi_QK(v) <= t
            for row in phi_rows:
                A_ub.append(row); b_ub.append(0.0)
            # B-QKs <= t
            for q in qks:
                if q & B:
                    row = np.zeros(n + 1)
                    m = q | out_m(q)
                    for k in range(n):
                        if (m >> k) & 1: row[k] = 1.0
                    row[n] = -1.0
                    A_ub.append(row); b_ub.append(0.0)

            A_eq = np.zeros((1, n + 1)); A_eq[0, :n] = 1.0
            b_eq = np.array([1.0])
            c = np.zeros(n + 1); c[n] = 1.0
            bounds = [(0.0, None)] * n + [(0.0, 1.0)]
            res = opt.linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
            if res.success and res.fun < best_t - 1e-9:
                best_t = res.fun
                best_cert = (vs, us, B, res.x[:n].copy())
                if best_t < 0.499:
                    return best_t, best_cert
    return best_t, best_cert

rng = random.Random(167)
min_t = 1.0
best_all = None
checked = 0
for it in range(600):
    n = rng.randint(6, 9)
    a = n // 2
    out = [0]*n; inn = [0]*n
    for i in range(n):
        for j in range(i + 1, n):
            if i < a and j >= a and rng.random() < 0.45:
                continue
            if rng.random() < 0.5:
                out[i] |= 1 << j; inn[j] |= 1 << i
            else:
                out[j] |= 1 << i; inn[i] |= 1 << j
    # Check alpha <= 2
    full = (1 << n) - 1
    bad = False
    for i in range(n):
        ni = full & ~(out[i] | inn[i] | (1 << i))
        for j in range(i + 1, n):
            if (ni >> j) & 1:
                nij = ni & ~(out[j] | inn[j] | (1 << j))
                if nij >> (j + 1):
                    bad = True; break
        if bad: break
    if bad: continue
    checked += 1
    t, cert = check_graph_lp(n, out, inn)
    if t < min_t - 1e-9:
        min_t = t
        best_all = (n, out, inn, cert)
        print(f"it={it} n={n} NEW min_t={min_t:.6f} vs={cert[0]} us={cert[1]} B={bin(cert[2])} w={np.round(cert[3], 4)}")
        if min_t < 0.499:
            break

print(f"DONE checked={checked} min_t={min_t:.6f}")
if best_all and min_t < 0.499:
    n, out, inn, cert = best_all
    arcs = [(i, j) for i in range(n) for j in range(n) if (out[i] >> j) & 1]
    print("COUNTEREXAMPLE arcs=", arcs)
