from fractions import Fraction

# 1. Check asymptotic formula for R1 on T^{R1}(P_p) for p = 11, 19, 23
for p in [11, 19]:
    qr = {(x * x) % p for x in range(1, p)}
    C_out = [set() for _ in range(p)]
    for i in range(p):
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                C_out[i].add(j)
    Np0 = {0} | C_out[0]
    killers = []
    for v in sorted(Np0):
        Hc = set(range(p)) - ({v} | C_out[v])
        for u in sorted(Hc):
            S = {0, v, u} | (C_out[u] & Hc)
            killers.append((v, u, S))
    max_S = max(len(S) for _, _, S in killers)
    min_S = min(len(S) for _, _, S in killers)
    print(f"P_{p}: n={p+len(killers)}, |Z|={len(killers)}, |S| in [{min_S}, {max_S}], (p+9)/4={(p+9)//4}, (p-1)/2={(p-1)//2}")

# 2. Check if we can break R1 on a SMALLER semicomplete digraph with digons (e.g., n <= 20)!
# Suppose C = P_7 (weight 1 each, W=7), k* = 0, N^+[0] cap C = {0, 1, 2, 4}.
# Can we kill all C-kings in H_v for v in {0, 1, 2, 4} using Z subseteq N^-(0) with |S_z| <= 3?
# Wait: earlier we saw for P_7 that max |{0, v, u} U (N^+(u) cap Hc)| = 4 > 3!
# Why? Because when v in N^+(0) and 0 -> u -> v, 0 is NOT in N^+(u) cap Hc, so {0, v, u, x} has size 4!
# WAIT: what if C is NOT Paley, e.g. C has a vertex 0 of out-degree 4 in a 9-vertex tournament?
# Or what if C = 7-vertex tournament with non-uniform weights?
# Let's check for p = 7 with weighted C: say w(0) = 1, w(N^+(0)) = 2, w(N^-(0)) = 1?
# No, wait: what if C = 5-vertex tournament or 6-vertex semicomplete with digons?
# In a semicomplete digraph with digons, if 0 has a DIGON with z (0 <-> z), then z is in N^+(0),
# so z is in N^+[0] AND z is NOT in H_0! That doesn't help.
# What if 0 has NO digons to Z (all z -> 0, not 0 -> z)? Then we need |S_z| < W/2 for every z in Z.
# Let's check the MINIMUM size of a tournament C (say nC = 7, 8, 9) where
# max_{v in N^+[0], u in N^-(v)} w({0, v, u} U (N^+(u) cap N^-(v))) < W/2!
# Wait: for v in N^+(0) and u in N^-(v), if w(0) is TINY (e.g. w(0) = 0!!):
# WHOA!! STOP EVERYTHING!!
# WHAT IF w(0) = 0?!
# If w(0) = 0, then adding 0 to S_{v, u} costs **ZERO WEIGHT**!!
# WAIT A SECOND!! CHECK P_7 WITH AN EXTRA VERTEX 0 OF WEIGHT 0?!
# No, if w(0) = 0, then w(N^+[0]) = w(N^+(0)), which can STILL be the unique maximum if 0 beats 4 vertices of P_7 (say 0 beats 4 of 7, so w(N^+[0]) = 4, and every c in P_7 has w(N^+[c]) = 4)!
# Wait: then for v in N^+(0) (4 vertices of P_7), u in N^-(v) cap P_7 has |{v, u} U (N^+(u) cap N^-(v))| = 3!
# Adding 0 to S_{v, u} adds WEIGHT 0, so w(S_{v, u}) = 3 < 7/2!!
# AND for v = 0, H_0 cap P_7 has size 3 (the 3 vertices of P_7 that beat 0): if those 3 form a C_3, then each u in H_0 cap P_7 beats 1 vertex of H_0 cap P_7, so |{u} U N^+_{H_0}(u)| = 2, adding 0 gives weight 2 < 7/2!!
# TOTAL VERTICES: 7 (P_7) + 1 (vertex 0) + 3 (killers for v=0) + 4*3 (killers for v in N^+(0)) = 23 VERTICES!!
# LET'S TEST THIS 23-VERTEX TOURNAMENT RIGHT NOW!!
p = 7
qr = {1, 2, 4}
# Vertices: 0..6 = P_7 (weight 1 each), 7 = k* (weight 0, beats {0, 1, 2, 4} -- wait: {3, 5, 6} forms a C_3!)
# Check if {3, 5, 6} forms a C_3 in P_7: 3->5 (diff 2 in QR), 5->6 (diff 1 in QR), 6->3 (diff 4 in QR)! YES!
# Let kstar = 7, N^+(7) cap P_7 = {0, 1, 2, 4}, N^-(7) cap P_7 = {3, 5, 6}!
# Wait: for v in {0, 1, 2, 4}, is 7 in N^-(v)? YES! Because 7 -> v!
# So H_v cap (P_7 U {7}) = (N^-_{P_7}(v)) U {7}!
# What is N^+_{H_v}(7)? {0, 1, 2, 4} cap N^-_{P_7}(v), which has size 1 or 2!
# Wait: for v in {0, 1, 2, 4}, w(N^+[7]) = 4 = max_cov, so 7 is ALSO in H_v and must be killed!
# How many vertices of P_7 does 7 beat inside H_v? |{0, 1, 2, 4} cap N^-_{P_7}(v)| <= 2!
# So a killer for (v, 7) beats {7, v} U ({0, 1, 2, 4} cap N^-_{P_7}(v)), which has weight 1 + 2 = 3 < 7/2!!
# Let's build and verify this 27-vertex (or smaller!) tournament RIGHT NOW!
C_out = [set() for _ in range(8)]
for i in range(7):
    for j in range(7):
        if i != j and ((j - i) % 7) in qr:
            C_out[i].add(j)
for j in [0, 1, 2, 4]:
    C_out[7].add(j)
for j in [3, 5, 6]:
    C_out[j].add(7)

Np7 = {7} | C_out[7]  # {7, 0, 1, 2, 4}
killers = []
for v in sorted(Np7):
    Hc = set(range(8)) - ({v} | C_out[v])
    for u in sorted(Hc):
        S = {7, v, u} | (C_out[u] & Hc)
        wS = sum(1 for x in S if x < 7)
        killers.append((v, u, S, wS))

print(f"27-vertex P_7+k* test: |killers|={len(killers)}, max w(S)={max(x[3] for x in killers)} (limit 3)")
# Check mutual conflicts!
m = len(killers)
req = [set() for _ in range(m)]
conflicts = 0
for i in range(m):
    vi, ui, Si, _ = killers[i]
    for j in range(m):
        if i != j and (vi in killers[j][2]) and (ui not in killers[j][2]):
            req[i].add(j)
for i in range(m):
    for j in req[i]:
        if i in req[j]:
            conflicts += 1
print(f"  mutual conflicts = {conflicts // 2}")
if conflicts == 0:
    n = 8 + m
    out = [set() for _ in range(n)]
    for i in range(8):
        out[i] |= C_out[i]
    for idx, (v, u, S, _) in enumerate(killers):
        z = 8 + idx
        for c in range(8):
            if c in S: out[z].add(c)
            else: out[c].add(z)
    for i in range(m):
        for j in range(i + 1, m):
            if j in req[i]: out[8 + i].add(8 + j)
            elif i in req[j]: out[8 + j].add(8 + i)
            else: out[8 + i].add(8 + j)
    w = [1]*7 + [0] + [0]*m
    W = 7
    covD = [Fraction(w[u] + sum(w[x] for x in out[u]), W) for u in range(n)]
    kstars = [u for u in range(n) if covD[u] == max(covD)]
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
    r1_7 = max(best_lift[v] for v in ({7} | out[7]))
    print(f"  n={n}, kstars={kstars}, R1(at k*=7)={r1_7}, Exist-CL={max(best_lift)}")
