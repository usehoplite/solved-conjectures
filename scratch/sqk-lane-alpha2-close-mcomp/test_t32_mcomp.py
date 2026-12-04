from fractions import Fraction
from scipy.optimize import linprog
import numpy as np

# Reconstruct T32 from Lane 66's T10 + blowup [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]
adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
sizes = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]

def build_T32():
    n = sum(sizes)
    assert n == 32
    offsets = []
    cur = 0
    for s in sizes:
        offsets.append(cur)
        cur += s
    adj = [0] * n
    for i in range(10):
        for j in range(10):
            if i == j:
                # Regular circulant tournament C_s
                s = sizes[i]
                for a in range(s):
                    for d in range(1, (s - 1) // 2 + 1):
                        b = (a + d) % s
                        adj[offsets[i] + a] |= (1 << (offsets[i] + b))
            elif (adj0[i] >> j) & 1:
                for a in range(sizes[i]):
                    for b in range(sizes[j]):
                        adj[offsets[i] + a] |= (1 << (offsets[j] + b))
    return n, adj, offsets

n32, adj32, off32 = build_T32()
z_idx = off32[4]
print(f"T32 built: n={n32}, z=4 -> vertex {z_idx}")

# Verify tournament & K_in(T32)
for u in range(n32):
    for v in range(u + 1, n32):
        uv = (adj32[u] >> v) & 1
        vu = (adj32[v] >> u) & 1
        assert uv + vu == 1

def in_neighbors(n, adj, u):
    return sum((1 << v) for v in range(n) if (adj[v] >> u) & 1)

def is_king_in(adj, mask, x):
    n1 = (1 << x) | (adj[x] & mask)
    n2 = n1
    m = n1
    while m:
        v = (m & -m).bit_length() - 1
        m &= m - 1
        n2 |= (adj[v] & mask)
    return n2 == mask

K_in = set()
for u in range(n32):
    inu = in_neighbors(n32, adj32, u)
    m = inu
    while m:
        x = (m & -m).bit_length() - 1
        m &= m - 1
        if is_king_in(adj32, inu, x):
            K_in.add(x)

print(f"|K_in(T32)| = {len(K_in)}, {z_idx} in K_in? {z_idx in K_in}")
assert len(K_in) == 31 and z_idx not in K_in

# Solve LP for min_w max_{x in K_in} w(N^+[x])
# Variables: w_0..w_31 >= 0, t; sum w_i = 1; for x in K_in: sum_{v in N^+[x]} w_v <= t
c = np.zeros(n32 + 1)
c[n32] = 1.0
A_ub = []
b_ub = []
for x in sorted(K_in):
    row = np.zeros(n32 + 1)
    n1 = (1 << x) | adj32[x]
    for v in range(n32):
        if (n1 >> v) & 1:
            row[v] = 1.0
    row[n32] = -1.0
    A_ub.append(row)
    b_ub.append(0.0)
A_eq = [np.append(np.ones(n32), 0.0)]
b_eq = [1.0]
bounds = [(0, None)] * n32 + [(None, None)]
res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
print(f"LP val_CL1(T32) = {res.fun:.10f} (441/884 = {441/884:.10f})")
w32 = res.x[:n32]
# Check vertex 12 coverage
cov12 = sum(w32[v] for v in range(n32) if ((adj32[z_idx] | (1 << z_idx)) >> v) & 1)
print(f"w(N^+[12]) = {cov12:.10f} (149/221 = {149/221:.10f})")
print(f"w[12] = {w32[z_idx]:.10f}, |supp(w32)| = {sum(1 for x in w32 if x > 1e-9)}")
