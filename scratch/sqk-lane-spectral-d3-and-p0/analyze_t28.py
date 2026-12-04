#!/usr/bin/env python3
from fractions import Fraction

QR = {1, 2, 4}
def p7_arc(i, j): return ((j - i) % 7) in QR

S_sets = []
for v in range(7):
    ms = [(v + 3) % 7, (v + 5) % 7, (v + 6) % 7]
    for r in range(3):
        S_sets.append({v, ms[r], ms[(r + 1) % 3]})

print("Distinct S_sets out of 21:", len(set(frozenset(s) for s in S_sets)))

req = [set() for _ in range(21)]
for i in range(21):
    v, r = i // 3, i % 3
    a = [(v + 3) % 7, (v + 5) % 7, (v + 6) % 7][r]
    for j in range(21):
        if i != j and (v in S_sets[j]) and (a not in S_sets[j]):
            req[i].add(j)

n = 28
out = [set() for _ in range(n)]
for i in range(7):
    for j in range(7):
        if i != j and p7_arc(i, j): out[i].add(j)
for idx in range(21):
    y = 7 + idx
    for c in range(7):
        if c in S_sets[idx]: out[y].add(c)
        else: out[c].add(y)
for i in range(21):
    for j in range(i + 1, 21):
        if j in req[i]: out[7 + i].add(7 + j)
        elif i in req[j]: out[7 + j].add(7 + i)
        else: out[7 + i].add(7 + j)

def eval_t(w):
    W = sum(w)
    best_lifts = []
    for v in range(n):
        H = [u for u in range(n) if u != v and u not in out[v]]
        Hset = set(H)
        WH = sum(w[u] for u in H)
        bl = Fraction(0)
        for q in H:
            oq = out[q] & Hset
            r2 = {q} | oq
            for z in oq: r2 |= (out[z] & Hset)
            if r2 == Hset:
                cH = w[q] + sum(w[u] for u in oq)
                if 2 * cH >= WH:
                    cD = Fraction(w[q] + sum(w[u] for u in out[q]), W)
                    if cD > bl: bl = cD
        best_lifts.append(bl)
    p0 = sum(Fraction(w[v], W) * best_lifts[v] for v in range(n))
    r0 = max(best_lifts[v] for v in range(n) if w[v] > 0)
    # R1: check for ALL max-cov kings k* of D
    covs = [w[u] + sum(w[x] for x in out[u]) for u in range(n)]
    max_cov = max(covs)
    kstars = [u for u in range(n) if covs[u] == max_cov]
    r1_min = min(max(best_lifts[v] for v in ({k} | out[k])) for k in kstars)
    good_Y = [v for v in range(7, n) if best_lifts[v] >= Fraction(1, 2)]
    print(f"w_C={w[0]}, w_Y={w[7]}: W={W}, P0={p0} ({float(p0):.5f}), R0={r0} ({float(r0):.5f}), "
          f"R1_min={r1_min} ({float(r1_min):.5f}), good_Y={len(good_Y)}/21")

eval_t([1]*7 + [0]*21)
eval_t([100]*7 + [1]*21)

# Check if we can shrink T28 to T14 using ONLY 14 vertices? Wait: 21 S_sets were all distinct!
# Wait: what about Paley P_11 (k=11)? Check mutual conflicts!
def test_paley(p):
    qr = {(x * x) % p for x in range(1, p)}
    # For each v in 0..p-1, N^-_C(v) has size (p-1)/2.
    # For each x in N^-_C(v), define S(v, x) = {v, x} U (N^+_C(x) cap N^-_C(v)).
    # Size of S(v, x) = 2 + (p-3)/4 = (p+5)/4!
    S = []
    meta = []
    for v in range(p):
        nm = [u for u in range(p) if u != v and ((v - u) % p) in qr]
        nmset = set(nm)
        for x in nm:
            sx = {v, x} | {z for z in nm if ((z - x) % p) in qr}
            S.append(sx)
            meta.append((v, x))
    m = len(S)
    conflicts = 0
    for i in range(m):
        vi, xi = meta[i]
        for j in range(i + 1, m):
            vj, xj = meta[j]
            req_ij = (vi in S[j]) and (xi not in S[j])
            req_ji = (vj in S[i]) and (xj not in S[i])
            if req_ij and req_ji:
                conflicts += 1
    print(f"Paley P_{p}: |S(v,x)| = {len(S[0])}/{p} = {Fraction(len(S[0]), p)} ({float(Fraction(len(S[0]), p)):.4f}), "
          f"|Y|={m}, mutual conflicts = {conflicts}")

for p in [7, 11, 19]:
    test_paley(p)
