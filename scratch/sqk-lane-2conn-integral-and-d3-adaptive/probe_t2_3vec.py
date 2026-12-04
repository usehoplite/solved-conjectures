#!/usr/bin/env python3
"""
1) Verify exact Fraction refutation of the 2-vector cone {a*w_S + b*mu : a,b >= 0} on W55 (k_Y2=29).
2) Adversarially test the 3-vector adaptive certificate {w_+, w_-, mu} on W26, W55, W20_allT, SBS(5).
"""
from fractions import Fraction
import random
from probe_t2_w26 import build_W26_plus_Z
from probe_t2_exact import analyze_d3

# 1) Verify W55 (k_Y2 = 29)
n, out = build_W26_plus_Z(29)
dig, inn, M, B, S_ok, T = analyze_d3(n, out, check_assert=True)
def Fh(v, s):
    if v == s or v in out[s]: return Fraction(1, 2)
    if v in M[s]: return Fraction(0)
    return Fraction(-1, 2)

# Exact integer weights (multiply by 2900):
# w_T = 4 * 2900 = 11600, w_Y = 3 * 2900 = 8700, w_Z = 1301 (sum W_Z = 29 * 1301 = 37729 = 13.01 * 2900!)
w = [Fraction(0)] * n
for u in [0, 1, 2]: w[u] = Fraction(11600)
for y in range(18, 24): w[y] = Fraction(8700)
for z in range(26, 55): w[z] = Fraction(1301)

lam_S = {s: w[s] for s in S_ok}
lam_T = {s: Fraction(0) for s in S_ok}
for u in T:
    for b in B[u]:
        lam_T[b] += w[u] / len(B[u])

f1 = sum(w[v] * Fh(v, s) * lam_S[s] for v in range(n) for s in S_ok)
f2 = sum(w[v] * Fh(v, s) * lam_T[s] for v in range(n) for s in S_ok)
print(f"=== W55 (n={n}, dig={dig}, |S_ok|={len(S_ok)}, T={T}) ===")
print(f"Exact integer weights: w_T=11600^3, w_Y=8700^6, w_Z=1301^29 (W={sum(w)})")
print(f"  f1 = w^T F w_S = {f1} ({float(f1):.2f})  < 0? {f1 < 0}")
print(f"  f2 = w^T F mu  = {f2} ({float(f2):.2f})  < 0? {f2 < 0}")
assert f1 < 0 and f2 < 0, "Expected both f1 < 0 and f2 < 0!"

# Now check 3-vector {w_+, w_-, mu} on W55 at this w:
S_plus = [s for s in S_ok if sum(w[u] * Fh(u, s) for u in T) >= 0]
S_minus = [s for s in S_ok if sum(w[u] * Fh(u, s) for u in T) < 0]
fp = sum(w[v] * Fh(v, s) * w[s] for v in range(n) for s in S_plus)
fm = sum(w[v] * Fh(v, s) * w[s] for v in range(n) for s in S_minus)
print(f"  3-vec on W55 at this w: f_+ = {fp}, f_- = {fm}, f_mu = {f2}")

# Now do fast float adversarial search over w >= 0 on W55 trying to minimize max(f_+, f_-, f_mu) / W^2!
F_mat = [[float(Fh(v, s)) for s in S_ok] for v in range(n)]
S_idx = {s: j for j, s in enumerate(S_ok)}
B_idx = [[S_idx[b] for b in B[u]] for u in T]

def eval_3vec(w_vec):
    W = sum(w_vec)
    if W <= 1e-12: return 1.0
    # Determine S_+, S_-
    fp_v = 0.0
    fm_v = 0.0
    fmu_v = 0.0
    mu = [0.0] * len(S_ok)
    for ti, u in enumerate(T):
        ku = len(B_idx[ti])
        for bj in B_idx[ti]:
            mu[bj] += w_vec[u] / ku
    for j, s in enumerate(S_ok):
        tscore = sum(w_vec[u] * F_mat[u][j] for u in T)
        col_dot = sum(w_vec[v] * F_mat[v][j] for v in range(n))
        if tscore >= 0:
            fp_v += col_dot * w_vec[s]
        else:
            fm_v += col_dot * w_vec[s]
        fmu_v += col_dot * mu[j]
    return max(fp_v, fm_v, fmu_v) / (W * W)

rng = random.Random(42)
best_val = 1e9
best_w = None
# Focus on supports in T U Y U Z U X
for trial in range(2000):
    wv = [0.0] * n
    if trial < 1000:
        a = rng.uniform(0.1, 10.0)
        b = rng.uniform(0.1, 10.0)
        c = rng.uniform(0.1, 10.0)
        d = rng.uniform(0.0, 2.0) if trial % 3 == 0 else 0.0
        for u in T: wv[u] = a / len(T)
        for y in range(18, 24): wv[y] = b / 6.0
        for z in range(26, 55): wv[z] = c / 29.0
        for x in range(12, 18): wv[x] = d / 6.0
    else:
        for i in range(n):
            wv[i] = rng.random() ** 3
    val = eval_3vec(wv)
    if val < best_val:
        best_val = val
        best_w = wv[:]
print(f"Adversarial search on W55 for min max(f_+, f_-, f_mu)/W^2: best = {best_val:.6f}")
if best_val < 0:
    print("  FOUND NEGATIVE 3-VEC ON W55!!")
