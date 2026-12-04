from fractions import Fraction
from test_t1_13v import analyze_digraph

n = 22
out = [set() for _ in range(n)]
def set_e(u, v):
    out[u].add(v); out[v].discard(u)
def clr_e(u, v):
    out[u].discard(v); out[v].discard(u)

u0, b2 = 0, 1
G1p = [2, 3, 4, 5, 6]
A = [7, 8, 9]
b1 = 10
G0 = [11, 12, 13, 14, 15] # x0=11, z0=12, Y0={13,14,15}
b3 = 16
G2 = [17, 18, 19, 20, 21] # x2=17, z2=18, Y2={19,20,21}

# Inside S1 = {u0, b2} U G1p U A:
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

# Inside S2 = {b1} U G0 U {b3} U G2 (EXCEPT b3 non-adj to b1!):
set_e(11, b1)
for v in [12, 13, 14, 15] + G2: set_e(b1, v)
clr_e(b3, b1) # KEY: b3 non-adj to b1!
set_e(11, 12)
for y in [13, 14, 15]: set_e(12, y); set_e(y, 11)
set_e(13, 14); set_e(14, 15); set_e(15, 13)
for v in G0: set_e(v, b3) # G0 -> b3
set_e(17, 18)
for y in [19, 20, 21]: set_e(18, y); set_e(y, 17)
set_e(19, 20); set_e(20, 21); set_e(21, 19)
set_e(17, b3)
for v in [18, 19, 20, 21]: set_e(b3, v)
for v in G0:
    for w in G2: set_e(v, w) # G0 -> G2 so G2 doesn't reach b3 via G0!

# Between S1 and S2:
set_e(b1, u0)
for v in G0 + [b3]: clr_e(u0, v)
for v in G2: set_e(u0, v)

set_e(b2, b1)
set_e(b3, b2)
for v in G2: clr_e(b2, v)
for v in G0: clr_e(b2, v) # wait: if G0 -> G2, G0 in M(b2) would beat z2=18!
# Instead: make G2 -> G0? No, if G0 -> b3 and G2 -> G0, then z2=18 -> G0 -> b3!
# So DON'T put G0 in M(b2)! Make G0 -> b2? No, b1 -> z0 -> b2!
# Wait: make b2 -> G0? No, b2 -> G0 -> b3!
# AHA! If b3 -> G0 (instead of G0 -> b3) AND we put weight on x2=17 (which beats b3) instead of z0=12:
#   - With b3 -> G0: b2 -> G0 does NOT reach b3!!
#   - Wait: if b3 -> G0 and b3 in M(u0), then b3 beats z0=12!
#   - ONLY IF b3 is in M_QK(u0)! Is b3 in M_QK(u0)? Yes via b3 -> b2 -> b1!
#   - What if b3 -> G0 \ {12} and 12 -> b3?!
#     CHECK THAT!!
#     - 12 (z0) -> b3: so b3 does NOT beat 12!
#     - Does 12 -> b3 reach b1? NO, because b3 is NON-ADJACENT to b1!!
#     - Does 18 (z2) reach b3 via 12? Make 12 -> 18 (so 18 does NOT beat 12), and {18..21} -> {11,13,14,15} (which lose to b3, so no 2-path to b3)!!
#     - Does b2 -> 12 reach b3? Make b2 NON-ADJACENT ONLY to 12 (and b2 -> {11,13,14,15}), and 12 -> G2? No, G2 -> 12? No, if 18 -> 12 -> b3!
#     - Wait: if 12 in M(b2) and 12 -> 18 (z2), then 12 beats z2! So we just need 12 NOT in M(b2) AND b2 NOT-> 12 AND 12 NOT-> b2? Impossible!
#     - WAIT A SECOND! Why did we need b2 not-> 12? ONLY because 12 -> b3!
#     - We ONLY needed 12 -> b3 because b3 -> b2 -> b1 put b3 in M_QK(u0)!
#     - IF WE JUST ADD A 1-LINE CHECK BELOW FIRST, let's see what happens right now!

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
print("b_cov pairs:", b_cov[:15])
for u in not_sok:
    print(f"  not_sok u={u}: B={sorted(B[u])}, M={sorted(M[u])}")
w = [Fraction(0)] * n
w[u0] = Fraction(3, 5)
for a in A: w[a] = Fraction(1, 10)
w[12] = Fraction(1, 10)
max_phi_sok = Fraction(0)
for u in sok:
    phi = sum(w[v] for v in ({u} | out[u])) + Fraction(1, 2) * sum(w[v] for v in M[u])
    if phi > max_phi_sok: max_phi_sok = phi
    if phi >= Fraction(1, 2):
        print(f"  HIGH Phi_w(u={u}) = {phi}")
print(f"Explicit w max Phi_w over S_ok = {max_phi_sok}")
