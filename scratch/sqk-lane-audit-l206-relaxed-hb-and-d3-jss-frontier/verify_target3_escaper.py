from fractions import Fraction
import itertools

QR19 = {(x * x) % 19 for x in range(1, 19)}
out19 = [0]*19
for x in range(19):
    m = 1 << x
    for d in QR19: m |= 1 << ((x + d) % 19)
    out19[x] = m
all19 = (1 << 19) - 1

# Find size-2 or size-3 sets O in P_19 whose missed set M = all19 \ N^+[O] is NOT contained in ANY N^+[t] of P_19!
good_O = []
for sz in [3, 2]:
    for comb in itertools.combinations(range(19), sz):
        cov = 0
        for x in comb: cov |= out19[x]
        M = all19 & ~cov
        if M == 0: continue
        # Check that NO vertex t in P_19' (with matching t -> t) has M <= N^+_{P_19'}[t]
        # Wait: t in P_19' reaches t in 1 step and N^+_{P_19'}(t) in 2 steps -> i.e. out19[t]!
        if all((M & ~out19[t]) != 0 for t in range(19)):
            O_mask = sum(1 << x for x in comb)
            good_O.append((O_mask, M, comb))
    if good_O:
        print(f"Found {len(good_O)} good size-{sz} sets O (no t in P_19' covers M!)")
        break

# Greedily cover all 19 vertices of P_19 with good_O!
chosen = []
cov = 0
while cov != all19:
    best = max(good_O, key=lambda item: (item[0] & ~cov).bit_count())
    chosen.append(best)
    cov |= best[0]
print(f"Covered all 19 vertices of P_19 with {len(chosen)} sets O_i:")
for i, (Om, M, comb) in enumerate(chosen):
    print(f"  p_{i}: O={comb}, |M|={M.bit_count()}")

# Build the exact SC |K|=4 digraph D_Escape!
# Vertices:
#   K = 0..3 (hub 0, leaves 1, 2, 3)
#   A = 4..6 (C_3: 4->5->6->4; a_{0j} -> 0, j; j -> a_{0j})
#   P_19 = 7..25 (Paley tournament on 19v; 0 -> P_19)
#   P_19' = 26..44 (Paley tournament on 19v; 0 -> P_19'; 26+x -> 7+x; 7+y -> 26+x for y != x)
#   B_p = 45..45+m-1 (m = len(chosen) blocked vertices; 0 -> p_i; p_i -> {4,5,6};
#                      p_i -> 7+x for x in O_i; 7+x -> p_i for x not in O_i;
#                      p_i non-adj to P_19'; B_p is a tournament!)
m = len(chosen)
n = 45 + m
out = [set() for _ in range(n)]
# K & A
for j in [1, 2, 3]:
    a = 3 + j
    out[a].add(0); out[a].add(j); out[j].add(a)
out[4].add(5); out[5].add(6); out[6].add(4)
# P_19 & P_19'
for x in range(19):
    out[0].add(7 + x)
    out[0].add(26 + x)
    out[26 + x].add(7 + x)
    for d in QR19:
        out[7 + x].add(7 + (x + d) % 19)
        out[26 + x].add(26 + (x + d) % 19)
    for y in range(19):
        if y != x:
            out[7 + y].add(26 + x)
# B_p (tournament: transitive or cyclic; make it cyclic i -> (i+d)%m for d=1..m//2)
for i, (Om, M, comb) in enumerate(chosen):
    p = 45 + i
    out[0].add(p)
    out[p].add(4); out[p].add(5); out[p].add(6)
    for x in range(19):
        if (Om >> x) & 1:
            out[p].add(7 + x)
        else:
            out[7 + x].add(p)
    for j in range(m):
        if j != i and ((j - i) % m) <= (m - 1) // 2:
            out[p].add(45 + j)
# Ensure tournament on B_p if m is even
for i in range(m):
    for j in range(i + 1, m):
        if (45 + j) not in out[45 + i] and (45 + i) not in out[45 + j]:
            out[45 + i].add(45 + j)

# 1. Check SC
def is_sc(n, out):
    for s in range(n):
        vis = {s}; q = [s]
        while q:
            u = q.pop()
            for v in out[u]:
                if v not in vis: vis.add(v); q.append(v)
        if len(vis) != n: return False
    return True

print(f"D_{n}_Escape_All: SC={is_sc(n, out)}")

# 2. Enumerate ALL QKs!
# Notice: V = K (4) u A (3, C3) u F (38, tournament) u B_p (m, tournament)!
# Since alpha(A)=1, alpha(F)=1, alpha(B_p)=1, ANY independent set has at most 1 from A, 1 from F, 1 from B_p!
# Total independent sets <= 16 * 4 * 39 * (m+1) ~ 25,000 -> instant exact enumeration!
adj = [0]*n; r2 = [0]*n; np_v = [0]*n
for u in range(n):
    adj[u] |= 1 << u; r2[u] |= 1 << u; np_v[u] |= 1 << u
    for v in out[u]:
        adj[u] |= 1 << v; adj[v] |= 1 << u
        r2[u] |= 1 << v; np_v[u] |= 1 << v
        for w in out[v]: r2[u] |= 1 << w
all_mask = (1 << n) - 1

qks = []
for k_mask in range(16):
    # K is independent
    forb_k = 0; cov_k = 0
    for k in range(4):
        if (k_mask >> k) & 1:
            forb_k |= adj[k]; cov_k |= r2[k]
    for a_opt in [None, 4, 5, 6]:
        if a_opt is not None and ((forb_k >> a_opt) & 1): continue
        cur_a = k_mask | (0 if a_opt is None else (1 << a_opt))
        forb_a = forb_k | (0 if a_opt is None else adj[a_opt])
        cov_a = cov_k | (0 if a_opt is None else r2[a_opt])
        for f_opt in [None] + list(range(7, 45)):
            if f_opt is not None and ((forb_a >> f_opt) & 1): continue
            cur_f = cur_a | (0 if f_opt is None else (1 << f_opt))
            forb_f = forb_a | (0 if f_opt is None else adj[f_opt])
            cov_f = cov_a | (0 if f_opt is None else r2[f_opt])
            for p_opt in [None] + list(range(45, n)):
                if p_opt is not None and ((forb_f >> p_opt) & 1): continue
                cov_p = cov_f | (0 if p_opt is None else r2[p_opt])
                if cov_p == all_mask:
                    qks.append(cur_f | (0 if p_opt is None else (1 << p_opt)))

disj_k = [q for q in qks if (q & 0b1111) == 0]
# Count Strong P pairs
np_q = []
for q in qks:
    nm = 0
    tmp = q
    while tmp:
        lsb = tmp & -tmp
        nm |= np_v[lsb.bit_length() - 1]
        tmp ^= lsb
    np_q.append(nm)
sp = 0
for i in range(len(qks)):
    for j in range(i + 1, len(qks)):
        if (qks[i] & qks[j]) == 0 and (np_q[i] | np_q[j]) == all_mask:
            sp += 1
print(f"  Exact QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}")

# 3. Check Upgraded Theorem 2.1' over ALL 4 roots and ALL pairwise-disjoint leaf-base triples!
in_adj = [set() for _ in range(n)]
for u in range(n):
    for v in out[u]: in_adj[v].add(u)
leaf_by_k = {k: [] for k in range(4)}
for q in qks:
    inter = q & 0b1111
    if inter and (inter & (inter - 1)) == 0:
        leaf_by_k[inter.bit_length() - 1].append(q)
print(f"  Leaf QK counts: { {k: len(v) for k, v in leaf_by_k.items()} }")

# Precompute for each leaf QK: B_set, Np_mask, F_mask, and per-vertex credit (0, 1/2, or 1)
# Credit in branch B:
#   1 if v in N^+[B]
#   1/2 if v in F_B OR exists x in F_B with N^-_{F_B}[x] <= N^-_D(v)
#   0 otherwise
def branch_credits(B):
    Bs = [v for v in range(n) if (B >> v) & 1]
    Np = 0; Ncl = 0
    for u in Bs:
        Np |= np_v[u]; Ncl |= adj[u]
    F_mask = all_mask & ~0b1111 & ~Ncl
    F_list = [v for v in range(n) if (F_mask >> v) & 1]
    # Precompute N^-_F[x] for each x in F_list
    Nin_F = [({x} | (in_adj[x] & set(F_list))) for x in F_list]
    cred = [0]*n # stored in halves: 2 = 1, 1 = 1/2, 0 = 0
    for v in range(n):
        if (Np >> v) & 1:
            cred[v] = 2
        elif (F_mask >> v) & 1:
            cred[v] = 1
        else:
            for nf in Nin_F:
                if nf <= in_adj[v]:
                    cred[v] = 1; break
    return cred

sealed_any = False
for r in range(4):
    others = [k for k in range(4) if k != r]
    if any(len(leaf_by_k[k]) == 0 for k in others): continue
    creds = {k: [(B, branch_credits(B)) for B in leaf_by_k[k]] for k in others}
    for b0, c0 in creds[others[0]]:
        for b1, c1 in creds[others[1]]:
            if b0 & b1: continue
            for b2, c2 in creds[others[2]]:
                if (b0 & b2) or (b1 & b2): continue
                if all(c0[v] + c1[v] + c2[v] >= 2 for v in range(n)):
                    sealed_any = True
                    print("  SEALED BY:", r, b0, b1, b2)
                    break
            if sealed_any: break
        if sealed_any: break
print(f"  Upgraded Theorem 2.1' sealed (over ALL 4 roots & ALL leaf QK triples): {sealed_any}")

# 4. Verify EXACT Fraction JSS via Sub-Residual Theorem 2.1'' (uniform on P_19 inside F_j)!
weights = {}
weights[0b1111] = Fraction(1, 4)
bases = [[1, 5], [2, 6], [3, 4]]
qks_set = set(qks)
for B in bases:
    for x in range(7, 26): # P_19
        qm = sum(1 << v for v in B) | (1 << x)
        assert qm in qks_set
        weights[qm] = weights.get(qm, Fraction(0)) + Fraction(1, 4 * 19)
assert sum(weights.values()) == 1
inc = [Fraction(0)]*n
cov = [Fraction(0)]*n
for qm, w in weights.items():
    nm = 0
    for u in range(n):
        if (qm >> u) & 1:
            inc[u] += w
            nm |= np_v[u]
    for v in range(n):
        if (nm >> v) & 1: cov[v] += w
print(f"  Sub-Residual Thm 2.1'' exact Fraction JSS: max_inc={max(inc)} (<=1/2: {max(inc)<=Fraction(1,2)}), min_cov={min(cov)} (>=1/2: {min(cov)>=Fraction(1,2)})")
