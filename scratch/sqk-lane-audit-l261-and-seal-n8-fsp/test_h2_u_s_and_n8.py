from fractions import Fraction
import random

def all_qks_alpha2(n, adj):
    full = (1 << n) - 1
    np = [(1 << v) | adj[v] for v in range(n)]
    r2 = [0] * n
    for v in range(n):
        m = np[v]; x = m
        while m: lsb = m & -m; x |= adj[lsb.bit_length() - 1]; m ^= lsb
        r2[v] = x
    qks = []
    for v in range(n):
        if r2[v] == full: qks.append((1 << v, np[v]))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) == 0 and ((adj[v] >> u) & 1) == 0:
                if (r2[u] | r2[v]) == full:
                    qks.append(((1 << u) | (1 << v), np[u] | np[v]))
    return qks

def exact_wlqk(n, qks):
    m = len(qks)
    cols = n + m
    T = []
    for j, (_, nplus) in enumerate(qks):
        row = [Fraction(1) if ((nplus >> i) & 1) else Fraction(0) for i in range(n)]
        row += [Fraction(1) if k == j else Fraction(0) for k in range(m)]
        row.append(Fraction(1))
        T.append(row)
    T.append([Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)])
    basis = [n + j for j in range(m)]
    while True:
        enter = -1
        for c in range(cols):
            if T[m][c] < 0: enter = c; break
        if enter == -1: break
        leave = -1; best_r = None
        for r in range(m):
            if T[r][enter] > 0:
                ratio = T[r][cols] / T[r][enter]
                if best_r is None or ratio < best_r or (ratio == best_r and basis[r] < basis[leave]):
                    best_r, leave = ratio, r
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(m + 1):
            if r != leave and T[r][enter] != 0:
                fac = T[r][enter]
                T[r] = [T[r][c] - fac * T[leave][c] for c in range(cols + 1)]
        basis[leave] = enter
    return Fraction(1) / T[m][cols]

# Test 1: H_2 u S (x1 -> x2, arbitrary digons, NO SF needed!) for |S| = 1..6!
rng = random.Random(20261205)
min_ratio_h2 = Fraction(10)
below_n1_2n = 0
below_half = 0
for trial in range(200):
    ns = rng.randint(1, 6)
    n = 2 + ns
    adj = [0] * n
    # x1 = 0 -> x2 = 1 (optional digon)
    adj[0] |= (1 << 1)
    if rng.random() < 0.2: adj[1] |= (1 << 0)
    # S = 2..n-1 semicomplete (with optional digons)
    for u in range(2, n):
        for v in range(u + 1, n):
            r = rng.random()
            if r < 0.45: adj[u] |= (1 << v)
            elif r < 0.9: adj[v] |= (1 << u)
            else: adj[u] |= (1 << v); adj[v] |= (1 << u)
    # Cross arcs between {0, 1} and S (arbitrary, including non-edges and digons)
    for u in [0, 1]:
        for v in range(2, n):
            r = rng.random()
            if r < 0.4: continue
            elif r < 0.65: adj[u] |= (1 << v)
            elif r < 0.9: adj[v] |= (1 << u)
            else: adj[u] |= (1 << v); adj[v] |= (1 << u)
    qks = all_qks_alpha2(n, adj)
    t = exact_wlqk(n, qks)
    b = Fraction(n + 1, 2 * n)
    if t < b:
        below_n1_2n += 1
        print(f"  H2 u S BELOW (n+1)/(2n)! n={n}, t={t} < {b}, adj={adj}")
    if t < Fraction(1, 2):
        below_half += 1
    if t / b < min_ratio_h2:
        min_ratio_h2 = t / b
print(f"200 random H2 u S (with digons, NO SF, n=3..8): below (n+1)/(2n) = {below_n1_2n}, below 1/2 = {below_half}, min t/((n+1)/(2n)) = {min_ratio_h2}")

# Test 2: Test the EXACT 2-line proof of H2 u S (x1 -> x2)!
# WAIT A SECOND!
# For H2 = {x1, x2} with x1 -> x2, look at the candidate family:
#   - Q_0 = {x1} (covers x1, x2, and N^+(x1) cap S!),
#   - For s in S:
#       J_s = {x1, s} if s non-adj x1,
#       J_s = {x2, s} if s adj x1 and s non-adj x2,
#       J_s = {s} if s adj both x1 and x2.
# Wait: if x1 -> x2, can we just delete x2? No, x2 might have arcs to S or from S!
# Check if the lexicographic maximizer of { {x1} } u { J_s : s in S_good } ALWAYS works!
# Wait: what if x2 -> s for ALL s in S, and x1 is non-adjacent to ALL s in S?
# Then {x1} reaches x2 in 1 step and S in 2 steps, so {x1} IS a QK, and {x1, s} IS a QK covering x1, x2, s, N^+[s]!
# Let's test if { {x1} } u { {x1, s} (s not~ x1) } u { {x2, s} (s not~ x2) } u { {s} } ALWAYS has a QK of cov >= (n+1)/(2n)!
# Wait: those are ALL independent sets of H2 u S EXCEPT {x2}!
# Check if {x2} is EVER needed (when x2 -> x1 is NOT present, x1 -> x2 strictly):
# If x1 -> x2 strictly, can {x2} even be a QK? Yes, if x2 -> s -> x1!
