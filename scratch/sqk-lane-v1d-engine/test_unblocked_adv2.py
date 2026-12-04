from fractions import Fraction
from probe_unblocked_v1d import get_in, is_local_in_king

# 16 vertices:
# 0 = t
# 1 = a (U^+)
# 2,3,4 = b1,b2,b3 (U^-, C3)
# 5,6,7 = c1,c2,c3 (U^0, C3)
# 8..14 = v_1..v_7 (I, with u <-> u+7)
# 15 = z (aux: 5,6,7 -> 15 -> 1)
n = 16
out = [0] * n
def add(u, v):
    out[u] |= (1 << v)

add(0, 1)
for u, v in [(2,3),(3,4),(4,2)]:
    add(u, v)
for b in [2,3,4]:
    add(b, 0)
    add(1, b)
for u, v in [(5,6),(6,7),(7,5)]:
    add(u, v)
for c in [5,6,7]:
    add(1, c)
    add(c, 15)
add(15, 1)
# Note: 1 has N^-(1) = {0, 8, 15}. 1 -> 5 -> 15 (dist 2!), 1 -> 2 -> 0 (dist 2!), 1 -> 8 (dist 1!).
for u in range(1, 8):
    add(u, u + 7)
    add(u + 7, u)

in_m = get_in(n, out)
unblocked = all(is_local_in_king(n, out, in_m, u) for u in range(n))
sf = all(in_m[u] != 0 for u in range(n))
print(f"n={n}, source_free={sf}, unblocked={unblocked}")

# Try adversarial weights on I = {8..14}
# Even more extreme: w(8) = 49/100, w(9..11) = 50/300 = 1/6 each, w(12..14) = 1/300 each!
# Wait: if w(8) = 49/100, then S_t = {0} avoids 8 (49/100) + Lemma1 on {5,6,7} avoids 2/3 of 1/100 -> total avoided = 49/100 + 2/300 < 1/2!
# Wait: what if w(8) = 49/100, w(9..11) = 17/100 each (sum 51/100), w(12..14) = 0 (just drop c_i)!
# OH!! DROP c_i COMPLETELY!!
# Test 9-vertex graph: t=0, a=1, b1,b2,b3 = 2,3,4 (C3), I = {5,6,7,8} (private out-neighbors of 1,2,3,4)!
n2 = 9
out2 = [0] * n2
def add2(u, v):
    out2[u] |= (1 << v)
add2(0, 1)
for u, v in [(2,3),(3,4),(4,2)]:
    add2(u, v)
for b in [2,3,4]:
    add2(b, 0)
    add2(1, b)
for u in range(1, 5):
    add2(u, u + 4)
    add2(u + 4, u)
# Wait: make it oriented? No, digons allowed! Check unblocked:
in2 = get_in(n2, out2)
print("9-vertex unblocked:", all(is_local_in_king(n2, out2, in2, u) for u in range(n2)))

w2 = {5: Fraction(49, 100), 6: Fraction(17, 100), 7: Fraction(17, 100), 8: Fraction(17, 100)}
adj2 = [out2[v] | in2[v] for v in range(n2)]
full2 = (1 << n2) - 1
in_t2 = in2[0] | 1
best_w = Fraction(2)
best_q = None

def bt2(idx, mask, forb, d1, d2):
    global best_w, best_q
    if idx == n2:
        if (mask | d1 | d2) == full2 and (mask & in_t2):
            wq = sum(w2.get(v, Fraction(0)) for v in range(n2) if mask & (1 << v))
            if wq < best_w:
                best_w = wq
                best_q = mask
        return
    bt2(idx + 1, mask, forb, d1, d2)
    if not (forb & (1 << idx)):
        n1 = out2[idx]
        n2m = 0
        mm = n1
        while mm:
            lsb = mm & -mm
            v = lsb.bit_length() - 1
            n2m |= out2[v]
            mm ^= lsb
        bt2(idx + 1, mask | (1 << idx), forb | adj2[idx] | (1 << idx), d1 | n1, d2 | n2m)

bt2(0, 0, 0, 0, 0)
print(f"9-vertex min w(Q) = {best_w} ({float(best_w):.4f}), Q = {[v for v in range(n2) if best_q & (1<<v)]}")
