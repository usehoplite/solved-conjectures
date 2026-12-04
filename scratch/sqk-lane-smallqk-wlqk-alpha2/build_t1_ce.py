from fractions import Fraction
from test_t1_13v import analyze_digraph

n = 22
# S1 = {0=u0, 1=b2, 2..6=G1', 7,8,9=A(3-cycle)}  (10 vertices)
# S2 = {10=b1, 11..15=G0, 16=b3, 17..21=G2}      (12 vertices)
out = [set() for _ in range(n)]

def set_e(u, v):
    out[u].add(v)
    out[v].discard(u)

def clr_e(u, v):
    out[u].discard(v)
    out[v].discard(u)

u0, b2 = 0, 1
G1p = [2, 3, 4, 5, 6]
A = [7, 8, 9]
b1 = 10
G0 = [11, 12, 13, 14, 15] # x0=11, z0=12, Y0={13,14,15}
b3 = 16
G2 = [17, 18, 19, 20, 21] # x2=17, z2=18, Y2={19,20,21}

# Inside S1:
set_e(b2, u0)
for v in G1p + A: set_e(u0, v)
set_e(2, b2)
for v in [3, 4, 5, 6]: set_e(b2, v)
for v in A: set_e(b2, v)
set_e(2, 3)
for y in [4, 5, 6]: set_e(3, y); set_e(y, 2)
set_e(4, 5); set_e(5, 6); set_e(6, 4)
set_e(7, 8); set_e(8, 9); set_e(9, 7)
for a in A:
    for v in G1p: set_e(a, v)

# Inside S2:
set_e(11, b1)
for v in [12, 13, 14, 15, b3] + G2: set_e(b1, v)
set_e(11, 12)
for y in [13, 14, 15]: set_e(12, y); set_e(y, 11)
set_e(13, 14); set_e(14, 15); set_e(15, 13)
for v in G0: set_e(v, b3)
set_e(17, 18)
for y in [19, 20, 21]: set_e(18, y); set_e(y, 17)
set_e(19, 20); set_e(20, 21); set_e(21, 19)
set_e(17, b3)
for v in [18, 19, 20, 21]: set_e(b3, v)
for v in G2:
    for w in G0: set_e(v, w)

# Between S1 and S2:
set_e(b1, u0)
for v in G0 + [b3]: clr_e(u0, v)
for v in G2: set_e(u0, v)

set_e(b2, b1)
set_e(b3, b2)
for v in G2 + G0: clr_e(b2, v)

for v in G1p:
    clr_e(b1, v)
    set_e(b3, v)
    for w in G0: set_e(v, w)
    for w in G2: set_e(v, w)

for a in A:
    set_e(b1, a)
    for w in G0: set_e(a, w)
    clr_e(a, b3)
    for w in G2: set_e(a, w)

alpha_ok, b_cov, sok, not_sok, abns, val, dw, B, M = analyze_digraph(n, out)
print(f"n={n}, alpha<=2={alpha_ok}, b_cov={len(b_cov)}, not_sok={not_sok}, abns={abns}, lp_val={val:.9f}")
if b_cov:
    print("b_cov pairs (first 15):", b_cov[:15])
for u in not_sok:
    print(f"  not_sok u={u}: B={sorted(B[u])}, M={sorted(M[u])}")
w = [Fraction(0)] * n
w[u0] = Fraction(3, 5)
for a in A: w[a] = Fraction(1, 10)
w[12] = Fraction(1, 10)
assert sum(w) == 1
max_phi_sok = Fraction(0)
for u in sok:
    phi = sum(w[v] for v in ({u} | out[u])) + Fraction(1, 2) * sum(w[v] for v in M[u])
    if phi > max_phi_sok: max_phi_sok = phi
    if phi >= Fraction(1, 2):
        print(f"  HIGH Phi_w(u={u}) = {phi}")
print(f"Explicit w max Phi_w over S_ok = {max_phi_sok}")
