from fractions import Fraction
from itertools import combinations

n = 12
col = [i % 5 for i in range(n)]
arcs = [(0,1),(0,4),(0,7),(0,9),(1,2),(1,8),(2,3),(2,4),(2,5),(2,11),(3,0),(3,1),
        (5,1),(5,3),(5,4),(6,4),(6,5),(6,7),(6,9),(7,1),(7,3),(7,4),(7,5),(8,2),
        (8,7),(8,9),(8,10),(8,11),(9,2),(9,3),(10,1),(10,4),(10,6),(10,7),(11,10)]
out = [0]*n
inn = [0]*n
for u, v in arcs:
    assert col[u] != col[v]
    out[u] |= (1 << v)
    inn[v] |= (1 << u)
full = (1 << n) - 1
assert all(inn[v] != 0 for v in range(n)), "Not source-free!"

def closed_out(S):
    r = S
    for v in range(n):
        if (S >> v) & 1: r |= out[v]
    return r

def enum_sub_qks(mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    res = []
    def dfs(idx, cur, forbid):
        if idx == len(verts):
            n1 = closed_out(cur) & mask
            n2 = closed_out(n1) & mask
            if n2 == mask: res.append(cur)
            return
        v = verts[idx]
        dfs(idx+1, cur, forbid)
        if not ((forbid >> v) & 1):
            dfs(idx+1, cur | (1<<v), forbid | out[v] | inn[v] | (1<<v))
    dfs(0, 0, 0)
    return res

def enum_out_kernels(mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    res = []
    def dfs(idx, cur, forbid):
        if idx == len(verts):
            if (closed_out(cur) & mask) == mask: res.append(cur)
            return
        v = verts[idx]
        dfs(idx+1, cur, forbid)
        if not ((forbid >> v) & 1):
            dfs(idx+1, cur | (1<<v), forbid | out[v] | inn[v] | (1<<v))
    dfs(0, 0, 0)
    return res

all_qks = enum_sub_qks(full)
print(f"Total QKs in D: {len(all_qks)}")
all_disj = [(q1, q2) for i, q1 in enumerate(all_qks) for q2 in all_qks[i+1:] if (q1 & q2) == 0]
print(f"Disjoint QK pairs in ALL Q(D): {len(all_disj)}")

C = [0]*5
for i in range(n): C[col[i]] |= (1 << i)
fam = set()
for i in range(5):
    for j in range(i+1, 5):
        A = C[i] | C[j]
        W = full & ~closed_out(A)
        for qw in enum_sub_qks(W):
            remA = A & ~closed_out(qw)
            for k in enum_out_kernels(remA):
                fam.add(qw | k)
fam = sorted(fam)
print(f"Optimal-Thm-2.3 family size: {len(fam)}")
for q in fam:
    vs = [v for v in range(n) if (q >> v) & 1]
    print("  fam QK:", vs, "cols:", [col[v] for v in vs])
fam_disj = [(q1, q2) for i, q1 in enumerate(fam) for q2 in fam[i+1:] if (q1 & q2) == 0]
print(f"Disjoint QK pairs in fam: {len(fam_disj)}")

inter = full
for q in fam: inter &= q
print("Intersection of all Q in fam:", [v for v in range(n) if (inter >> v) & 1])

for k in range(1, 7):
    found = False
    for S in combinations(range(n), k):
        sm = sum(1 << v for v in S)
        mn = min(bin(q & sm).count('1') for q in fam)
        if 2 * mn > k:
            is_ind = all((out[u] & sm) == 0 for u in S)
            print(f"  Uniform weight on S={S} (k={k}, IS={is_ind}): min w(Q) = {mn}/{k} = {Fraction(mn,k)} > 1/2!")
            found = True
            break
    if found: break

# Check ALL IS-supported uniform weights on fam
for k in range(1, 7):
    for S in combinations(range(n), k):
        sm = sum(1 << v for v in S)
        if not all((out[u] & sm) == 0 for u in S): continue
        mn = min(bin(q & sm).count('1') for q in fam)
        if 2 * mn > k:
            print(f"  IS-SUPPORTED FAIL! S={S} (k={k}): min w(Q) = {mn}/{k} > 1/2!")
            break
