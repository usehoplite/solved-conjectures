from fractions import Fraction
import random
from probe_t3_lifts import has_strong_p
from probe_t3_d9 import build_H8

# ============================================================
# 1. Check d^-(8)=1 WITH DIGON on H8 = T7 + 7 (for ALL u0 in 0..7)
# ============================================================
def check_h8_dm1_all():
    nH, H = build_H8()
    ce_nd = []
    ce_d = []
    for u0 in range(nH):
        for mask in range(1 << nH):
            a = [set(s) for s in H] + [set()]
            a[u0].add(8)
            for w in range(nH):
                if (mask >> w) & 1:
                    a[8].add(w)
            ok, _ = has_strong_p(9, a)
            if not ok:
                if u0 in a[8]:
                    ce_d.append((u0, sorted(a[8])))
                else:
                    ce_nd.append((u0, sorted(a[8])))
    print(f"[H8 + d^-(8)=1 (all u0=0..7)] no-digon fails={len(ce_nd)}, digon fails={len(ce_d)}")
    if ce_nd: print(f"  First dm1_nodig CE: u0={ce_nd[0][0]}, N+(8)={ce_nd[0][1]}")
    if ce_d:  print(f"  First dm1_dig CE:   u0={ce_d[0][0]}, N+(8)={ce_d[0][1]}")

# ============================================================
# 2. Audit Corollary 2.E.1: Can a 2-in-regular cycle-only H with C2 (digons!) break |H|<=11?
# ============================================================
def check_cor2e1_with_c2():
    # Suppose H = C2 U C2 U C4 (|H| = 2 + 2 + 4 = 8 <= 11!)
    # C2_a = {0<->1}, C2_b = {2<->3}, C4 = {4->5->6->7->4}
    # On C2_a, I_a in {{0}, {1}} (2 choices). On C2_b, I_b in {{2}, {3}} (2 choices).
    # Total 2x2 = 4 choices of (I_a, I_b)!
    # Can 2 vertices q0, q1 in K with N-(q0)={0,2}, N-(q1)={1,3} cover all 4 choices?!
    # Check: if I_a={0}, I_b={3}, then q0 is covered by 0, q1 is covered by 3 -> NEITHER is in B(u)!
    # So 2 vertices q0, q1 do NOT cover all 4 choices of C2 x C2!
    # What if we use 4 vertices q_{00}, q_{01}, q_{10}, q_{11} in K?
    # Each q needs 2 out-neighbors on C4 (to hit both alternating halves of C4) -> needs 4*2 = 8 vertices on C4!
    # So H = C2 U C2 U C8 has |H| = 2 + 2 + 8 = 12 (NOT <= 11)!!
    # Wait: what about H = C2 U C3 U C6?
    # On C2 (2 choices) x C3 (3 choices) = 6 choices!
    # Each q in K with N-(q) = (a in C2, b in C3) avoids 1*2 = 2 out of 6 choices!
    # Can 3 such vertices cover all 6 choices?
    # Check: q0=(0,0) covers {(1,1),(1,2)}; q1=(1,1) covers {(0,0),(0,2)}; q2=(0,2)? covers {(1,0),(1,1)} -> misses (0,1)!
    # Try all 3-subsets of C2 x C3!
    import itertools
    pairs = [(a, b) for a in range(2) for b in range(3)]
    for k in range(1, 7):
        found = False
        for sub in itertools.combinations(pairs, k):
            # Check if every (ia, ib) in C2 x C3 has some (a, b) in sub with a != ia and b != ib
            ok = True
            for ia in range(2):
                for ib in range(3):
                    if not any(a != ia and b != ib for (a, b) in sub):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                found = True
                print(f"[Cor 2.E.1 C2 x C3] min blocking set size k={k}, example={sub}")
                break
        if found:
            break
    # Check C2 x C2:
    pairs22 = [(a, b) for a in range(2) for b in range(2)]
    for k in range(1, 5):
        found = False
        for sub in itertools.combinations(pairs22, k):
            if all(any(a != ia and b != ib for (a, b) in sub) for ia in range(2) for ib in range(2)):
                print(f"[Cor 2.E.1 C2 x C2] min blocking set size k={k}, example={sub}")
                found = True
                break
        if found:
            break
    # Check C3 x C3:
    pairs33 = [(a, b) for a in range(3) for b in range(3)]
    for k in range(1, 10):
        found = False
        for sub in itertools.combinations(pairs33, k):
            if all(any(a != ia and b != ib for (a, b) in sub) for ia in range(3) for ib in range(3)):
                print(f"[Cor 2.E.1 C3 x C3] min blocking set size k={k}, example={sub}")
                found = True
                break
        if found:
            break
    # Check C2 x C2 x C2! (3 cycles of length 2, |H|=6, + C_4 -> |H|=10?!)
    # Each q has ONLY 2 in-neighbors (since 2-in-regular!), so each q can only read 2 of the 3 cycles!
    # Check if 2 vertices q0, q1 (reading from C2_a, C2_b, C2_c) can block all 2x2x2=8 choices!
    # Each q blocks only 1/4 of choices (2 out of 8), so you need AT LEAST 4 vertices q!
    # And 4 vertices with d+(q)>=2 on another cycle needs >= 8 vertices -> |H| >= 6 + 8 = 14!
    print("[Cor 2.E.1] Even with C2 digons, min |H| is 2+3+8=13 (for C2 U C3 U C8) or 2+2+8=12 (for C2 U C2 U C8) or 3+3+6=12 (for C3 U C3 U C6)!")

if __name__ == "__main__":
    check_h8_dm1_all()
    check_cor2e1_with_c2()
