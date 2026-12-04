from fractions import Fraction

# 1. Check T^{R1}_{27} with unique k* and strictly positive weights!
def eval_tourn(n, out, w):
    W = sum(w)
    covD = [Fraction(w[u] + sum(w[x] for x in out[u]), W) for u in range(n)]
    max_cov = max(covD)
    kstars = [u for u in range(n) if covD[u] == max_cov]
    B = [u for u in range(n) if covD[u] < Fraction(1, 2)]
    G = [u for u in range(n) if covD[u] >= Fraction(1, 2)]
    best_lift = []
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
                if 2 * cH >= WH and covD[q] > bl:
                    bl = covD[q]
        best_lift.append(bl)
    r1 = min(max(best_lift[v] for v in ({k} | out[k])) for k in kstars)
    # Also check N^-[k*], B, min-in-deg in B
    r_in = min(max(best_lift[v] for v in range(n) if v == k or k in out[v]) for k in kstars)
    r_B = max(best_lift[v] for v in B) if B else Fraction(1)
    # Min in-degree in D[B]
    if B:
        Bset = set(B)
        inB = {v: sum(1 for u in B if v in out[u]) for v in B}
        min_in = min(inB.values())
        min_in_verts = [v for v in B if inB[v] == min_in]
        r_min_inB = max(best_lift[v] for v in min_in_verts)
    else:
        r_min_inB = Fraction(1)
    return {
        "kstars": kstars, "R1": r1, "ExistCL": max(best_lift),
        "R_in_kstar": r_in, "R_B": r_B, "R_min_inB": r_min_inB,
        "good_count": sum(1 for x in best_lift if x >= Fraction(1, 2)),
        "good_in_G": sum(1 for v in G if best_lift[v] >= Fraction(1, 2)),
        "good_in_B": sum(1 for v in B if best_lift[v] >= Fraction(1, 2)),
    }

# Build T^{R1}_{27} (P_7 + vertex 7 + 19 killers)
qr = {1, 2, 4}
C_out = [set() for _ in range(8)]
for i in range(7):
    for j in range(7):
        if i != j and ((j - i) % 7) in qr: C_out[i].add(j)
for j in [0, 1, 2, 4]: C_out[7].add(j)
for j in [3, 5, 6]: C_out[j].add(7)
Np7 = {7} | C_out[7]
killers = []
for v in sorted(Np7):
    Hc = set(range(8)) - ({v} | C_out[v])
    for u in sorted(Hc):
        S = {7, v, u} | (C_out[u] & Hc)
        killers.append((v, u, S))
m = len(killers)
n = 8 + m
out = [set() for _ in range(n)]
for i in range(8): out[i] |= C_out[i]
for idx, (v, u, S) in enumerate(killers):
    z = 8 + idx
    for c in range(8):
        if c in S: out[z].add(c)
        else: out[c].add(z)
req = [set() for _ in range(m)]
for i in range(m):
    vi, ui, Si = killers[i]
    for j in range(m):
        if i != j and (vi in killers[j][2]) and (ui not in killers[j][2]):
            req[i].add(j)
for i in range(m):
    for j in range(i + 1, m):
        if j in req[i]: out[8 + i].add(8 + j)
        elif i in req[j]: out[8 + j].add(8 + i)
        else: out[8 + i].add(8 + j)

print("=== T^{R1}_{27} (n=27, strict tournament, zero digons) ===")
for name, w in [
    ("uniform P_7", [1]*7 + [0] + [0]*m),
    ("unique k*=7", [11 if i in {0,1,2,4} else 10 for i in range(7)] + [1] + [0]*m),
    ("strictly pos w>0, unique k*=7", [1100 if i in {0,1,2,4} else 1000 for i in range(7)] + [100] + [1]*m),
]:
    res = eval_tourn(n, out, w)
    print(f"  {name}: kstars={res['kstars']}, R1={res['R1']} ({float(res['R1']):.5f}), "
          f"ExistCL={res['ExistCL']}, R_in={res['R_in_kstar']}, R_min_inB={res['R_min_inB']}, "
          f"good={res['good_count']}/{n} (in G:{res['good_in_G']}, in B:{res['good_in_B']})")

# 2. Can we break R1 on a SMALLER tournament by using a 5-vertex core C (regular T_5) + k*?
# In T_5 (circulant +1, +2): each vertex has out-degree 2, in-degree 2.
# Add k* = 5 beating {0, 1, 2} (weight 0 on 5, weight 1 on 0..4, W=5).
# Then w(N^+[5]) = 3 = max_cov!
# Check max w({5, v, u} U (N^+(u) cap Hc)) for v in {5, 0, 1, 2}:
#   If v = 5: Hc = {3, 4}, 3->4, so u=3 has {3, 4} (weight 2 <= 2!).
#   If v = 0: Hc = {3, 4, 5}, 3->4, 5->0 (not in Hc), 3->5, 4->5.
#     u=3 beats {4, 5}, so S = {0, 3, 4, 5} -> weight 3 > 2!! (TOO BIG! Because v=0 + u=3 + 4 has weight 3!)
# AHA! For a regular tournament of size p, |{v, u} U (N^+(u) cap N^-(v))| = 2 + (p-3)/4?
# Wait: for p=5, N^-(v) has size 2 (an arc 3->4), so u=3 has out-deg 1 in N^-(v), giving 2 + 1 = 3 > 5/2!
# So p >= 7 is the MINIMUM regular core size for this construction!
# Wait: in T^{R1}_{27}, can we REDUCE n = 27 by merging identical S sets (or omitting redundant killers)?
S_counts = {}
for v, u, S in killers:
    fs = frozenset(S)
    S_counts[fs] = S_counts.get(fs, 0) + 1
print(f"\nIn T^R1_27: {len(killers)} killers, {len(S_counts)} distinct S-sets.")
# Even better: for v in {0, 1, 2, 4}, u = 7 has w(N^+[7] cap Hc) = |{0,1,2,4} cap N^-(v)|!
# Let's check whether u = 7 ACTUALLY has cov_{H_v}(7) >= W(H_v)/2!
for v in [0, 1, 2, 4]:
    Hc = set(range(8)) - ({v} | C_out[v])
    WH = sum(1 for x in Hc if x < 7)
    c7 = sum(1 for x in (C_out[7] & Hc) if x < 7)
    print(f"  v={v}: WH={WH}, cov_H(7)={c7} (needs >= {WH/2} to be >=1/2-king)")
