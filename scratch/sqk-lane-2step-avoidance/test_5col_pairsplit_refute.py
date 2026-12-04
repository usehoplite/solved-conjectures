from fractions import Fraction

def nplus_closed(out, S):
    res = S
    tmp = S
    while tmp:
        lb = tmp & -tmp
        u = lb.bit_length() - 1
        res |= out[u]
        tmp ^= lb
    return res

def npp_closed(out, S):
    return nplus_closed(out, nplus_closed(out, S))

def get_qks(n, out, inn):
    all_m = (1 << n) - 1
    adj = [(out[i] | inn[i]) for i in range(n)]
    qks = []
    def dfs(cur, avail):
        if npp_closed(out, cur) == all_m:
            qks.append(cur)
        if npp_closed(out, cur | avail) != all_m:
            return
        while avail:
            lb = avail & -avail
            v = lb.bit_length() - 1
            avail ^= lb
            dfs(cur | lb, avail & ~adj[v])
    dfs(0, all_m)
    return qks

# Build an explicit 3-out-regular orientation of K_{2,2,2,2}:
# Parts: {0,4}, {1,5}, {2,6}, {3,7} (i.e. vertices i and i+4 mod 8 are non-adjacent!)
# Orient i -> i+1, i+2, i+3 (mod 8)!
# Check: no digons because {1,2,3} and {-1,-2,-3}={5,6,7} are disjoint! And 4 is the non-edge!
# Every vertex has d+ = 3, d- = 3! 4-colorable with colors i mod 4!
n0 = 8
out0 = [0] * n0
inn0 = [0] * n0
for i in range(n0):
    for d in (1, 2, 3):
        j = (i + d) % n0
        out0[i] |= (1 << j)
        inn0[j] |= (1 << i)

qks0 = get_qks(n0, out0, inn0)
print(f"Circulant C_8(1,2,3) (= oriented K_{{2,2,2,2}}): |Q(H_0)| = {len(qks0)}")
for S in qks0:
    verts = [i for i in range(n0) if (S >> i) & 1]
    n1 = [i for i in range(n0) if ((nplus_closed(out0, S) ^ S) >> i) & 1]
    print(f"  S={verts}, N+(S)={n1}")

# Check for every pair (S1, S2) in Q(H_0)^2 whether (N+(S1) \ (S1 u S2)) and (N+(S2) \ (S1 u S2)) are BOTH nonempty!
bad_pairs = 0
for S1 in qks0:
    for S2 in qks0:
        n1 = (nplus_closed(out0, S1) ^ S1) & ~(S1 | S2)
        n2 = (nplus_closed(out0, S2) ^ S2) & ~(S1 | S2)
        if n1 == 0 or n2 == 0:
            bad_pairs += 1
print(f"Pairs failing double-hit condition: {bad_pairs}/{len(qks0)**2}")

# Now find a SMALL set of sinks C_5 (each sink is a subset A of {0..7}, say size 1 or 2)
# that hits EVERY pair (S1, S2): i.e., for each (S1, S2), there is a sink A in C_5 such that
# A is disjoint from S1 u S2, AND A intersects N+(S1), AND A intersects N+(S2)!
candidates = []
# Size-1 sinks (just x in {0..7}): hits (S1, S2) iff x in N+(S1) & N+(S2) & ~(S1 | S2)
for x in range(8):
    candidates.append(1 << x)
# Size-2 sinks {x, y}
for x in range(8):
    for y in range(x + 1, 8):
        candidates.append((1 << x) | (1 << y))

pairs = []
for i in range(len(qks0)):
    for j in range(i, len(qks0)):
        S1, S2 = qks0[i], qks0[j]
        n1 = (nplus_closed(out0, S1) ^ S1) & ~(S1 | S2)
        n2 = (nplus_closed(out0, S2) ^ S2) & ~(S1 | S2)
        pairs.append((S1, S2, n1, n2))

def hits(A, S1, S2, n1, n2):
    return (A & (S1 | S2)) == 0 and (A & n1) != 0 and (A & n2) != 0

# Greedy set cover!
uncovered = set(range(len(pairs)))
chosen = []
while uncovered:
    best_c = None
    best_cov = set()
    for c in candidates:
        cov = {idx for idx in uncovered if hits(c, *pairs[idx])}
        if len(cov) > len(best_cov):
            best_cov = cov
            best_c = c
    chosen.append(best_c)
    uncovered -= best_cov

print(f"Greedy set cover size |C_5| = {len(chosen)} -> total |V(H)| = {8 + len(chosen)}, |V(H+)| = {2*(8 + len(chosen))}")
for c in chosen:
    print("  sink in-neighbors:", [i for i in range(8) if (c >> i) & 1])

# Verify DIRECTLY on H = H_0 u C_5 that NO two QKs F1, F2 of H have N+_H[F1] u N+_H[F2] = V(H)!
nH = 8 + len(chosen)
outH = list(out0) + [0] * len(chosen)
innH = list(inn0) + [0] * len(chosen)
for k, c in enumerate(chosen):
    v = 8 + k
    for i in range(8):
        if (c >> i) & 1:
            outH[i] |= (1 << v)
            innH[v] |= (1 << i)

qksH = get_qks(nH, outH, innH)
allH = (1 << nH) - 1
covH = sorted(set(nplus_closed(outH, F) for F in qksH))
max_pair_cov = max((c1 | c2).bit_count() for c1 in covH for c2 in covH)
print(f"Direct verification on H (n={nH}): source_free={all(innH[i] != 0 for i in range(nH))}, |Q(H)|={len(qksH)}, max |N+[F1] u N+[F2]| = {max_pair_cov}/{nH}")
