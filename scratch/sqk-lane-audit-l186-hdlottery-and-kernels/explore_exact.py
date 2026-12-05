from fractions import Fraction
import itertools

def find_all_qks(n, arcs):
    out = [0]*n
    inn = [0]*n
    for u, v in arcs:
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    full = (1 << n) - 1
    qks = []
    def dfs(i, cur, forb, o1):
        if i == n:
            if cur == 0: return
            reach = cur | o1
            r = o1
            while r:
                b = r & -r
                u = b.bit_length() - 1
                r ^= b
                reach |= out[u]
            if reach == full:
                qks.append((cur, o1))
            return
        dfs(i+1, cur, forb, o1)
        if not ((forb >> i) & 1):
            dfs(i+1, cur | (1 << i), forb | out[i] | inn[i] | (1 << i), o1 | out[i])
    dfs(0, 0, 0, 0)
    return qks

# 1. Check D14 = P7 <-> K7
qr7 = {1, 2, 4}
arcs14 = []
for u in range(7):
    for d in qr7:
        arcs14.append((u, (u + d) % 7))
for u in range(7):
    arcs14.append((u, 7 + u))
    arcs14.append((7 + u, u))
qks14 = find_all_qks(14, arcs14)
disj_pairs = 0
for i in range(len(qks14)):
    for j in range(i+1, len(qks14)):
        if (qks14[i][0] & qks14[j][0]) == 0:
            disj_pairs += 1
print(f"D14 (P7 <-> K7): |QKs|={len(qks14)}, disjoint_QK_pairs={disj_pairs}")
for q, o1 in qks14:
    verts = [v for v in range(14) if (q >> v) & 1]
    print("  QK:", verts)

# 2. Check C11(1, 2, 4) for HDLottery
arcs11 = [(u, (u + d) % 11) for u in range(11) for d in (1, 2, 4)]
qks11 = find_all_qks(11, arcs11)
best_hd11 = Fraction(0)
best_q11 = None
for q, o1 in qks11:
    s = bin(q).count('1')
    r = bin(o1).count('1')
    if Fraction(s, 11) <= Fraction(1, 2):
        val = Fraction(s, 22) + Fraction(r, 11)
        if val > best_hd11:
            best_hd11 = val
            best_q11 = (q, s, r)
print(f"C11(1,2,4): |QKs|={len(qks11)}, best VT HDLottery val={best_hd11} (|Q|={best_q11[1]}, |N+(Q)|={best_q11[2]})")

# 3. Check F21 = Cayley(Z_21, {1, 2, 4, 8, 16, 11}) and Frobenius F_21 (Z_7 x Z_3)
# Wait: Frobenius F_21 is the 21-vertex 4-regular oriented Cayley digraph on Z_7 x Z_3 (or 5-regular)?
# Let's check BOTH Cayley(Z_21, {1,2,4,8,16,11}) and standard 4-regular F_21 (x -> 2x, etc.)!
S21 = {1, 2, 4, 8, 16, 11}
out21 = [0]*21
for u in range(21):
    for d in S21:
        out21[u] |= (1 << ((u + d) % 21))
best_f21 = Fraction(0)
best_q21 = None
for a in range(1, 21):
    if (out21[0] >> a) & 1 or (out21[a] >> 0) & 1: continue
    q = 1 | (1 << a)
    o1 = out21[0] | out21[a]
    reach = q | o1
    r = o1
    while r:
        b = r & -r; u = b.bit_length() - 1; r ^= b
        reach |= out21[u]
    if reach == (1 << 21) - 1:
        val = Fraction(2, 42) + Fraction(bin(o1).count('1'), 21)
        if val > best_f21:
            best_f21 = val
            best_q21 = (2, bin(o1).count('1'))
print("Cayley(Z_21, {1,2,4,8,16,11}) 2-QK HDLottery val:", best_f21, best_q21)

# 4. Check P7 3-OKP 6-permutation backward-lift
arcs7 = [(u, (u + d) % 7) for u in range(7) for d in (1, 2, 4)]
out7 = [0]*7
for u, v in arcs7: out7[u] |= (1 << v)
parts = [{0, 1, 2}, {3, 4, 5}, {6}]
def acyclic_kernel(S):
    rem = set(S)
    ker = set()
    while rem:
        srcs = [v for v in rem if not any((out7[u] >> v) & 1 for u in rem if u != v)]
        assert srcs, f"Not acyclic: {rem}"
        ker.update(srcs)
        to_del = set(srcs)
        for s in srcs:
            for v in rem:
                if (out7[s] >> v) & 1:
                    to_del.add(v)
        rem -= to_del
    return ker

lift_qks = []
for perm in itertools.permutations([0, 1, 2]):
    Ka = acyclic_kernel(parts[perm[0]])
    npa = {v for u in Ka for v in range(7) if (out7[u] >> v) & 1}
    Kb = acyclic_kernel(parts[perm[1]] - npa)
    npab = npa | {v for u in Kb for v in range(7) if (out7[u] >> v) & 1}
    Kc = acyclic_kernel(parts[perm[2]] - npab)
    Bc = set(Kc)
    npc = {v for u in Bc for v in range(7) if (out7[u] >> v) & 1}
    Bb = Kb - npc
    npbc = npc | {v for u in Bb for v in range(7) if (out7[u] >> v) & 1}
    Ba = Ka - npbc
    Q = Ba | Bb | Bc
    lift_qks.append((perm, sorted(Q)))
print("P7 3-OKP 6-perm backward-lift QKs:")
for perm, q in lift_qks:
    print(" ", perm, "->", q)

# 5. Check D4 (4-vertex oriented SC Strong-P HDLottery CE)
arcs4 = [(0,1),(0,3),(1,2),(2,0),(3,1)]
qks4 = find_all_qks(4, arcs4)
print("D4 QKs:", [([v for v in range(4) if (q>>v)&1], [v for v in range(4) if (o>>v)&1]) for q, o in qks4])

# 6. Check T4 + (2 -> z) (5-vertex sink-attachment HDLottery CE)
arcs_t4z = [(0,1),(1,2),(2,3),(3,0),(0,2),(1,3),(2,4)]
qks_t4z = find_all_qks(5, arcs_t4z)
print("T4+(2->z) QKs:", [([v for v in range(5) if (q>>v)&1], [v for v in range(5) if (o>>v)&1]) for q, o in qks_t4z])
