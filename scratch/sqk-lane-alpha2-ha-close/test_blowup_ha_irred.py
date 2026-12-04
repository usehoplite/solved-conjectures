from fractions import Fraction

# Base H9_HA:
# K0 = {0, 1, 2, 3, 5}, K1 = {4, 6, 7, 8}
# w* = [18, 0, 8, 0, 16, 25, 22, 20, 16] / 125
# B(0) = {3}, B(5) = {1}.
# Blow up 3 -> {3a, 3b, 3c} in K0, add {a0, a1, a2} in K1 (M(0) = {a0, a1, a2})
# Blow up 1 -> {1a, 1b, 1c} in K0, add {b0, b1, b2} in K1 (M(5) = {b0, b1, b2})
# Total vertices: 9 - 2 + 6 + 6 = 19 (still co-bipartite: K0 has 9 verts, K1 has 10 verts!)

verts = ['0', '2', '4', '5', '6', '7', '8',
         '3a', '3b', '3c', 'a0', 'a1', 'a2',
         '1a', '1b', '1c', 'b0', 'b1', 'b2']
idx = {v: i for i, v in enumerate(verts)}
n = len(verts)

base_adj = {
  '0': ['1', '4', '5', '6'],
  '1': ['5'],
  '2': ['0', '1', '3', '5'],
  '3': ['0', '1', '5'],
  '4': ['2', '6', '8'],
  '5': ['4', '6', '7', '8'],
  '6': ['7', '8'],
  '7': ['0', '2', '3', '4'],
  '8': ['0', '2', '3', '7'],
}
base_w = {'0': 18, '1': 0, '2': 8, '3': 0, '4': 16, '5': 25, '6': 22, '7': 20, '8': 16}

def base_name(v):
    if v.startswith('3'): return '3'
    if v.startswith('1'): return '1'
    return v

out = [set() for _ in range(n)]
def add(u, v):
    out[idx[u]].add(idx[v])

K0 = ['0', '2', '5', '3a', '3b', '3c', '1a', '1b', '1c']
K1 = ['4', '6', '7', '8', 'a0', 'a1', 'a2', 'b0', 'b1', 'b2']

orig = ['0', '2', '4', '5', '6', '7', '8', '3a', '3b', '3c', '1a', '1b', '1c']
for u in orig:
    for v in orig:
        if u == v: continue
        bu, bv = base_name(u), base_name(v)
        if bu != bv:
            if bv in base_adj[bu]:
                add(u, v)

# Orient C3s on {3a,3b,3c}, {1a,1b,1c}, {a0,a1,a2}, {b0,b1,b2}
for cyc in [['3a','3b','3c'], ['1a','1b','1c'], ['a0','a1','a2'], ['b0','b1','b2']]:
    for i in range(3):
        add(cyc[i], cyc[(i+1)%3])

# Connect a_i to 3_j as in W7^sharp:
# a_i -> 3_{i+1}, and 3_i -> a_i, 3_i -> a_{i+1}? Wait:
# In W7^sharp: a_0->a_1->a_2->a_0; a_2->3_0, a_0->3_1, a_1->3_2;
# 3_0->a_0, 3_0->a_1; 3_1->a_1, 3_1->a_2; 3_2->a_2, 3_2->a_0.
# Then a_i does NOT 2-reach 3_i (via a_i, 3_j)!
# Let's check: a_0 -> {a_1, 3_1}; N+(a_1)={a_2, 3_2}; N+(3_1)={3_2, a_1, a_2, 0, 1, 5} -> misses 3_0!
A = ['a0','a1','a2']
T3 = ['3a','3b','3c']
B_v = ['b0','b1','b2']
T1 = ['1a','1b','1c']

for i in range(3):
    add(A[i], T3[(i+1)%3])
    add(T3[i], A[i])
    add(T3[i], A[(i+1)%3])

    add(B_v[i], T1[(i+1)%3])
    add(T1[i], B_v[i])
    add(T1[i], B_v[(i+1)%3])

# Now orient arcs between A and everything else (except 0, which is non-adj to A, and T3):
# Wait: to keep 3_i in B(a_i), we MUST NOT have a_i -> x -> 3_i!
# Which vertices x have x -> 3_i? {2, 7, 8}!
# So {2, 7, 8} MUST beat A (or be non-adj if in K0, i.e., 2 could be non-adj to A)!
# What about {4, 5, 6, T1, B_v}? None of them beat 3_i!
# WAIT: 4, 6 are in K1, so must be adjacent to A. Let {4, 6} -> A (so A doesn't get w(4), w(6)!).
# Let 5 -> A (or non-adj? 5 is in K0, if 5 -> A then A gets 0 from 5!).
# Let 2 -> A, 7 -> A, 8 -> A.
# Let A -> T1 (weight 0! Wait: T1 -> 5, not T3, so safe!)
# Let A -> B_v (or B_v -> A, weight 0).
# Make A (in K1) non-adjacent to {0, 2} (both in K0).
# A -> {4, 6}, {5, 7, 8} -> A, T1 -> A, A -> B_v (so 0 -> B_v doesn't help 0 reach T3, and B_v doesn't 2-reach T3 via A!).
for a in A:
    for x in ['4', '6'] + B_v:
        add(a, x)
    for x in ['5', '7', '8'] + T1:
        add(x, a)

# Make B_v (in K1) non-adjacent to {2, 5} (both in K0).
# B_v -> {4, 6}, {0, 7, 8} -> B_v, T3 -> B_v.
for b in B_v:
    for x in ['4', '6']:
        add(b, x)
    for x in ['0', '7', '8'] + T3:
        add(x, b)

# Check properties!
in_ = [set(u for u in range(n) if v in out[u]) for v in range(n)]
M = [set(range(n)) - out[u] - in_[u] - {u} for u in range(n)]

# Check alpha <= 2
ok_a2 = True
for u in range(n):
    for v in M[u]:
        if u < v and (M[u] & M[v]):
            ok_a2 = False
print("alpha <= 2:", ok_a2)

# Compute N++, B, QKs
Npp = []
B = []
for u in range(n):
    s = {u} | out[u]
    for x in out[u]: s |= out[x]
    Npp.append(s)
    B.append(set(range(n)) - s)

qks = []
for u in range(n):
    if not B[u]: qks.append((u,))
for u in range(n):
    for v in M[u]:
        if u < v and not (B[u] & B[v]):
            qks.append((u, v))

bcov = []
for u in range(n):
    for b in B[u]:
        if not (in_[b] & M[u]):
            bcov.append((verts[u], verts[b]))
print("B-covered vertices:", sorted(set(x[0] for x in bcov)))

# Check strongly connected
def is_sc():
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in out[u]:
                if v not in vis:
                    vis.add(v); q.append(v)
        if len(vis) < n: return False
    return True
print("strongly connected:", is_sc())

w = [Fraction(base_w.get(base_name(v), 0), 125) for v in verts]
print("sum(w) =", sum(w))

max_phi_heavy = Fraction(0)
for u in range(n):
    np = {u} | out[u]
    fu = sum(w[v] for v in np) + Fraction(1, 2) * sum(w[v] for v in M[u])
    my_qks = [q for q in qks if u in q]
    phi = max((sum(w[v] for v in set().union(*({x}|out[x] for x in q))) for q in my_qks), default=Fraction(0))
    if fu >= Fraction(1, 2):
        max_phi_heavy = max(max_phi_heavy, phi)
    if fu >= Fraction(1, 2) or verts[u] in ['0', '5', 'a0', 'b0', '3a', '1a']:
        print(f"  {verts[u]:>3}: f={fu} ({float(fu):.4f}), Phi={phi} ({float(phi):.4f}), |M|={len(M[u])}, |B|={len(B[u])}, #qks={len(my_qks)}")
print("max_{f(u)>=1/2} Phi(u) =", max_phi_heavy)

w = [Fraction(base_w.get(base_name(v), 0), 125) for v in verts]
print("sum(w) =", sum(w))

for u in range(n):
    np = {u} | out[u]
    fu = sum(w[v] for v in np) + Fraction(1, 2) * sum(w[v] for v in M[u])
    my_qks = [q for q in qks if u in q]
    phi = max((sum(w[v] for v in set().union(*({x}|out[x] for x in q))) for q in my_qks), default=Fraction(0))
    if fu >= Fraction(1, 2) or verts[u] in ['0', '5', 'a0', 'b0', '3a', '1a']:
        print(f"  {verts[u]:>3}: f={fu} ({float(fu):.4f}), Phi={phi} ({float(phi):.4f}), |M|={len(M[u])}, |B|={len(B[u])}, #qks={len(my_qks)}")
