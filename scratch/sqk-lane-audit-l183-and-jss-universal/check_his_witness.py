from fractions import Fraction

w = [23, 446, 6, 597, 1, 12, 211, 1, 589, 502]
out = [328, 649, 33, 288, 398, 17, 910, 4, 546, 45]
n = 10
full = (1 << n) - 1
W = sum(w)

# 1. Oriented & loopless
for i in range(n):
    assert not ((out[i] >> i) & 1), f"loop at {i}"
    for j in range(n):
        if (out[i] >> j) & 1:
            assert not ((out[j] >> i) & 1), f"digon ({i},{j})"

# 2. Strongly connected
inm = [0] * n
for i in range(n):
    for j in range(n):
        if (out[i] >> j) & 1:
            inm[j] |= (1 << i)

def reachable(adj):
    vis = 1
    fr = 1
    while fr:
        nxt = 0
        for u in range(n):
            if (fr >> u) & 1:
                nxt |= adj[u]
        fr = nxt & (~vis) & full
        vis |= fr
    return vis == full

assert reachable(out) and reachable(inm), "not SC"

# 3. alpha(D) == 2
adj = [out[i] | inm[i] | (1 << i) for i in range(n)]
is2 = [(i, j) for i in range(n) for j in range(i + 1, n) if not ((adj[i] >> j) & 1)]
is3 = [(i, j, k) for i, j in is2 for k in range(j + 1, n) if not (((adj[i] | adj[j]) >> k) & 1)]
assert len(is2) > 0 and len(is3) == 0, f"alpha != 2: |is2|={len(is2)}, |is3|={len(is3)}"

# 4. Strict Heavy-IS-free: w(S) < w(N^+(S)) for all nonempty IS S
def wmask(m):
    return sum(w[i] for i in range(n) if (m >> i) & 1)

margins = []
for i in range(n):
    margins.append(wmask(out[i]) - w[i])
for i, j in is2:
    margins.append(wmask(out[i] | out[j]) - w[i] - w[j])
assert min(margins) > 0, f"not strict HIS: min margin={min(margins)}"

# 5. Unique max-weight IS I*
all_is = [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in is2]
all_is.sort(key=lambda m: -wmask(m))
assert wmask(all_is[0]) > wmask(all_is[1]), "I* not unique"
istar = all_is[0]

# 6. B(I*), Phi_1QK, B(I*)_hit, Plain WLQK
n1 = [out[i] | (1 << i) for i in range(n)]
n2 = []
for i in range(n):
    m = n1[i]
    for j in range(n):
        if (out[i] >> j) & 1:
            m |= out[j]
    n2.append(m)

def union_over(mask, arr):
    res = 0
    for i in range(n):
        if (mask >> i) & 1:
            res |= arr[i]
    return res

B = full & ~union_over(istar, n2)
assert B != 0, "B(I*) is empty"

qks = [m for m in all_is if union_over(m, n2) == full]
qks_1 = [m for m in qks if bin(m).count("1") == 1]
qks_b = [m for m in qks if m & B]
phi_1 = max((wmask(union_over(m, n1)) for m in qks_1), default=0)
b_hit = max((wmask(union_over(m, n1)) for m in qks_b), default=0)
plain_wlqk = max(wmask(union_over(m, n1)) for m in qks)

print(f"VERIFIED n=10 SC oriented alpha=2 strict HIS witness:")
print(f"  W = {W}, min strict HIS margin = {min(margins)}/{W}")
print(f"  unique I* = {[i for i in range(n) if (istar>>i)&1]} (w={wmask(istar)}), B(I*) = {[i for i in range(n) if (B>>i)&1]}")
print(f"  |QKs| = {len(qks)}, |1-QKs| = {len(qks_1)}, |B-hitting QKs| = {len(qks_b)}")
print(f"  Phi_1QK = {Fraction(phi_1, W)}, B(I*)_hit = {Fraction(b_hit, W)}, max = {Fraction(max(phi_1, b_hit), W)}")
print(f"  Plain WLQK = {Fraction(plain_wlqk, W)} ({plain_wlqk}/{W} = {plain_wlqk/W:.4f})")
