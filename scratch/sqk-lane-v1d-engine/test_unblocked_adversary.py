from fractions import Fraction
from probe_unblocked_v1d import get_in, is_local_in_king, verify_v1d_qk, reach1_mask, reach2_mask

# Construct D:
# t = 0
# U^+ = {1} (a), with t -> a
# U^- = {2, 3, 4} (C3: 2->3->4->2), with b_i -> t, and a -> b_i
# U^0 = {5, 6, 7} (C3: 5->6->7->5), with a -> c_i
# I = {8, 9, 10, 11, 12, 13, 14} (private out-neighbors of 1..7: u -> u+7)
# Make it UNBLOCKED!
# For each v in I (8..14), v needs N^-(v) subset N^{++}[v].
# Since N^-(u+7) = {u}, we just need u+7 -> something -> u, or u+7 -> u (digon? No, wait: if u+7 -> u, then I is still IS!).
# Wait: if u+7 -> u (digon), then u+7 is a local-in-king!
# What about u in {1..7}?
#   u=1 (a): N^-(1) = {0 (t), 8}. 1 -> 2 -> 0 (dist 2 to t!), 1 -> 8 (dist 1 to 8!). So 1 IS a local-in-king!
#   u=2,3,4 (b_i): N^-(2) = {1, 4, 9}. 2 -> 3 -> 4 (dist 2!), 2 -> 0 -> 1 (dist 2!), 2 -> 9 (dist 1!). So 2,3,4 ARE local-in-kings!
#   u=5,6,7 (c_i): N^-(5) = {1, 7, 12}. 5 -> 6 -> 7 (dist 2!), 5 -> 12 (dist 1!). Needs dist <= 2 to 1!
#     Add c_i -> t (NO, that puts c_i in U^-!). Instead add c_i -> 8 -> 1 (since 8 -> 1!).
#     Wait: if 5 -> 8, then 8 is in N^+(5), still I={8..14} is an IS! Let's add 5,6,7 -> 8!
#   u=0 (t): N^-(0) = {2, 3, 4}. 0 -> 1 -> {2,3,4} (dist 2!). So 0 IS a local-in-king!
#   u=8..14: N^-(8) = {1, 5, 6, 7}. 8 -> 1 -> {5, 6, 7} (dist 2!). So 8 IS a local-in-king!
#   u=9..14: N^-(u+7) = {u}, u+7 -> u (dist 1!). So ALL 15 vertices are local-in-kings!!

n = 15
out = [0] * n
def add(u, v):
    out[u] |= (1 << v)

# t = 0, a = 1
add(0, 1)
# U^- = {2,3,4} C3, b_i -> t, a -> b_i
for u, v in [(2,3),(3,4),(4,2)]:
    add(u, v)
for b in [2,3,4]:
    add(b, 0)
    add(1, b)
# U^0 = {5,6,7} C3, a -> c_i, c_i -> 8
for u, v in [(5,6),(6,7),(7,5)]:
    add(u, v)
for c in [5,6,7]:
    add(1, c)
    add(c, 8)
# I = {8..14}, u <-> u+7
for u in range(1, 8):
    add(u, u + 7)
    add(u + 7, u)

in_m = get_in(n, out)
unblocked = all(is_local_in_king(n, out, in_m, u) for u in range(n))
sf = all(in_m[u] != 0 for u in range(n))
print(f"n={n}, source_free={sf}, unblocked={unblocked}")

# Weights on I = {8..14}:
# w(8) = 39/100 (for a=1)
# w(9)=w(10)=w(11) = 40/300 = 2/15 (for b=2,3,4)
# w(12)=w(13)=w(14) = 21/300 = 7/100 (for c=5,6,7)
w = {
    8: Fraction(39, 100),
    9: Fraction(2, 15), 10: Fraction(2, 15), 11: Fraction(2, 15),
    12: Fraction(7, 100), 13: Fraction(7, 100), 14: Fraction(7, 100),
}
print("sum w =", sum(w.values()))

# Find ALL V1D-QKs at t=0 and their minimum weight!
adj = [out[v] | in_m[v] for v in range(n)]
full = (1 << n) - 1
in_t = in_m[0] | 1
best_w = Fraction(2)
best_q = None
count_le_half = 0
total_v1d = 0

def bt(idx, mask, forb, d1, d2):
    global best_w, best_q, count_le_half, total_v1d
    if idx == n:
        if (mask | d1 | d2) == full and (mask & in_t):
            total_v1d += 1
            wq = sum(w.get(v, Fraction(0)) for v in range(n) if mask & (1 << v))
            if wq <= Fraction(1, 2):
                count_le_half += 1
            if wq < best_w:
                best_w = wq
                best_q = mask
        return
    bt(idx + 1, mask, forb, d1, d2)
    if not (forb & (1 << idx)):
        n1 = out[idx]
        n2 = 0
        mm = n1
        while mm:
            lsb = mm & -mm
            v = lsb.bit_length() - 1
            n2 |= out[v]
            mm ^= lsb
        bt(idx + 1, mask | (1 << idx), forb | adj[idx] | (1 << idx), d1 | n1, d2 | n2)

bt(0, 0, 0, 0, 0)
verts = [v for v in range(n) if best_q & (1 << v)]
print(f"total V1D-QKs = {total_v1d}, count with w(Q)<=1/2 = {count_le_half}")
print(f"min w(Q) = {best_w} ({float(best_w):.6f}), Q = {verts}")
