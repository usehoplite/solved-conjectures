#!/usr/bin/env python3
"""
EXACT FRACTION REFUTATION OF THE ENTIRE V x S_ok LP >= 1/2 CONJECTURE
FOR ORIENTED (ZERO-DIGON) B-COVERED-IRREDUCIBLE DIGRAPHS WITH Delta(D_bar) <= 3, alpha(D) <= 2!!
"""
from fractions import Fraction
from probe_t2_exact import analyze_d3

def build_W_lp_refutation(k_Z=51, f1_num=1, f1_den=20, f2_num=11, f2_den=40):
    # Actually let's set exact out-degrees from each y in Y1 and Y2 to Z:
    # Make k_Z odd, and for each z in Z, let z beat a1 vertices of Y1 and a2 vertices of Y2?
    # Better: use a circulant bipartite pattern on Y1 x Z (3 x k_Z) and Y2 x Z (3 x k_Z)!
    # If every y in Y1 loses to d1 vertices of Z (so beats k_Z - d1 vertices of Z),
    # and every y in Y2 loses to d2 vertices of Z (so beats k_Z - d2 vertices of Z),
    # and every z in Z beats (3*d1)/k_Z of Y1 and (3*d2)/k_Z of Y2:
    # For exact regularity on BOTH sides, just choose k_Z divisible by 3 (e.g. k_Z = 51, 57, 63, ...),
    # or let's pick d1, d2 directly!
    # Wait: if each z in Z beats either 0 or 1 of Y1 and either 0 or 1 of Y2, then z's score from Y varies slightly
    # (by +- 3), UNLESS we weight z differently, OR we use a 6-vertex Y where z beats the SAME number of Y's!
    # WHOA! CHECK THAT!
    # If z beats a1 vertices of Y1 and a2 vertices of Y2, then z's score from Y depends ONLY on (a1 + a2)!!
    # So if EVERY z in Z beats EXACTLY ONE vertex of Y (i.e. a1 + a2 = 1 for EVERY z in Z!!):
    #   Then EVERY z in Z beats 1 of 6 vertices of Y and loses to 5 of 6!
    #   Wait: 1 of 6 is flip = 1/6 -> net 2/3 -> z gets 6 - 6 = 0 (too small by 0!).
    #   To make z lose to MORE than 5/6 of Y on average, some z's beat 0 of Y and some beat 1 of Y!
    #   Check: if z beats 0 of Y, z gets 6 - 9 = -3 << 0!!
    #   If z beats 1 of Y, z gets 6 - 6 = 0 -> STILL 0, wait: what if w_{Y1} and w_{Y2} are slightly DIFFERENT?!
    #   YES!! If z beats 1 of Y2 (which has SLIGHTLY SMALLER weight w2 < 3) or 0 of Y1:
    #   Wait: if z_A beats 0 of Y, z_A gets -3! If z_B beats 1 of Y, z_B gets 6 - (W_Y - 2 w_y)/2 = 6 - 9 + w_y = w_y - 3!
    #   SO IF WE GIVE Y1 weight w1 = 3 + eps and Y2 weight w2 = 3 - eps, AND EVERY z in Z beats AT MOST ONE vertex of Y2 (NEVER Y1!!):
    #   - Every z in Z that beats 0 of Y gets 6 - 9 = -3 < 0!
    #   - Every z in Z that beats 1 of Y2 gets 6 - 9 + (3 - eps) = -eps < 0!!
    #   - Every y in Y1 beats 100% of Z!
    #   - Every y in Y2 loses to k_Z / 3 vertices of Z (or fraction p2 of Z)!
    #   HOLD EVERYTHING!! CHECK THAT!!
    #   If we put w(Y1) = 3 + eps (3 vertices) and w(Y2) = 3 - eps (3 vertices), total W_Y = 18:
    #   Check x in X1 (non-adj Y1, beats Y2): F(Y, x) = (1/2) * 3 * (3 - eps) = 4.5 - 1.5 eps!
    #   Check x in X2 (non-adj Y2, beats Y1): F(Y, x) = (1/2) * 3 * (3 + eps) = 4.5 + 1.5 eps!
    #   Check y in Y1 (out-deg 2 in Y: beats 1 of Y1, loses to 1 of Y1; beats 1 of Y2, loses to 2 of Y2):
    #     score_Y(Y1) = (1/2)(3 + eps) + (1/2)(-(3 - eps)) = +eps!!
    #   Check y in Y2 (out-deg 3 in Y: beats 1 of Y2, loses to 1 of Y2; beats 2 of Y1, loses to 1 of Y1):
    #     score_Y(Y2) = (1/2)(3 - eps) + (1/2)(+(3 + eps)) = +3!!
    #   Now pick eps = 1/20 = 0.05!
    #   - Pick W_Z = 13.20 (so x in X2 gets 2 + 4.575 - 6.60 = -0.025 < 0!! And x in X1 gets 2 + 4.425 - 6.60 = -0.175 < 0!!)!
    #   - Pick Y1 -> Z: each y in Y1 loses to p1 = 0.05 of Z (wait: if z beats 1 of Y1, z gets +eps; NO, if z beats 0 of Y1,
    #     then y in Y1 gets -6 + 0.05 + 6.60 = +0.65 > 0! Oh! Because Y1 -> Z 100% gives +6.60 > 6!).
    #   - So some z MUST beat Y1 too! And if z beats 1 of Y1, z gets +eps — UNLESS z beats 1 of Y1 AND loses to MORE of Z!!
    #     YES!! Inside Z, Z does NOT have to be regular! The z's that beat 1 of Y1 can have SLIGHTLY LOWER out-degree inside Z
    #     (or simply: Z is a tournament where Z_0 (beating 0 of Y) beats Z_1 (beating 1 of Y)!!)!
    #     OH!! MY!! GOD!!
    #     IF Z = Z_0 U Z_1 WHERE **Z_0 -> Z_1**:
    #     - Every z in Z_0 beats 0 of Y (score from T+Y is 6 - 9 = -3!), and beats Z_1 (so gets +W_{Z1}/2)!
    #     - Every z in Z_1 beats 1 of Y (score from T+Y is 6 - 6 = 0!), and LOSES to Z_0 (so gets -W_{Z0}/2 < 0!!)!
    #     CHECK THAT!!
    #     Let W_Z = 13.05 = W_{Z0} + W_{Z1}!
    #     Take W_{Z0} = 4.25, W_{Z1} = 8.80 (total 13.05)!
    #     - Every z in Z_0 (beats 0 of Y, beats Z_1):
    #       score(z0) = +6 - 9 + 4.40 + 4.25/(2 k0) = +1.40... wait, 4.40 > 3!
    #     - Instead, let Z_0 beat ONLY PART of Z_1 (or take W_{Z0} = 1.0, W_{Z1} = 12.05? No, we want Z_0 to beat Z_1 enough to make Z_1 < 0,
    #       while Z_0 only gets < +3 from Z_1!).
    #     - EVEN SIMPLER: Z_0 beats 60% of Z_1 and loses to 40% of Z_1! Net Z_0 -> Z_1 is +0.20!
    #       Wait: take W_{Z0} = 4.05 (k0 = 15), W_{Z1} = 9.00 (k1 = 36), and Z_0 -> Z_1 by 60/40 (net +0.20):
    #       - z in Z_0: +6 - 9 + 0.20 * (9.00/2) + 4.05/30 = -3 + 0.90 + 0.135 = -1.965 < 0!!
    #       - z in Z_1: +6 - 6 - 0.20 * (4.05/2) + 9.00/72 = 0 - 0.405 + 0.125 = -0.280 < 0!!
    #     - AND NOW CHECK Y1 AND Y2!!
    #       Each z in Z_1 (weight 9.00 out of 13.05) beats 1 vertex of Y:
    #       Allocate Z_1 among Y1 and Y2:
    #         - Fraction r1 of Z_1 beats Y1 (split equally among 3 vertices of Y1),
    #         - Fraction r2 = 1 - r1 of Z_1 beats Y2 (split equally among 3 vertices of Y2)!
    #       Then:
    #         - Each y in Y1 loses to (r1 / 3) * 9.00 = 3 r1 of Z, and beats (13.05 - 3 r1) of Z!
    #           Net Z score for y in Y1: (13.05 - 6 r1)/2 = 6.525 - 3 r1!
    #           Total for y in Y1: -6 + 0 + 6.525 - 3 r1 = 0.525 - 3 r1 < 0  <=>  r1 > 0.175!!
    #         - Each y in Y2 loses to (r2 / 3) * 9.00 = 3 r2 of Z, and beats (13.05 - 3 r2) of Z!
    #           Net Z score for y in Y2: 6.525 - 3 r2!
    #           Total for y in Y2: -6 + 3 + 6.525 - 3 r2 = 3.525 - 3 r2!
    #           Wait: r2 <= 1 gives 3.525 - 3 = +0.525 > 0!!
    #       Aha! To make y in Y2 < 0, each y in Y2 must lose to > 3.525/2... wait: 6.525 - 3.525 = 3.0 ->
    #       each y in Y2 needs to lose to > 3.525/1 = 3.525 of Z (so 3 * 3.525 = 10.575? No, net score is (W_Z - 2 * loss)/2 = 6.525 - loss!
    #       So we need loss(y2) > 3.525 (which is 3 * 3.525 = 10.575 of Z1 beating Y2!), AND loss(y1) > 0.525 (3 * 0.525 = 1.575 of Z1 beating Y1!)!
    #       Total Z1 weight needed = 10.575 + 1.575 = 12.15 < 13.05!!
    #       SO JUST TAKE W_{Z1} = 12.30, W_{Z0} = 0.75 (total 13.05)!!
    #       Check Z_0 -> Z_1 (100%!!):
    #         - z in Z_0 (beats 0 of Y, beats 100% of Z_1): +6 - 9 + 12.30/2 = +3.15 > 0!
    #         - Instead, Z_0 beats ONLY 40% net of Z_1 (70% vs 30%):
    #           - z in Z_0: +6 - 9 + 0.40 * 6.15 = -3 + 2.46 = -0.54 < 0!!
    #           - z in Z_1: +6 - 6 - 0.40 * 0.375 = -0.15 < 0!!
    #   WAIT A SECOND!! CHECK THAT!!
    #   W_{Z0} = 0.75, W_{Z1} = 12.30 (total 13.05), Z_0 beats 70% of Z_1 (net +0.40):
    #     - z in Z_0 (say k0 = 5): -3 + 2.46 + 0.75/10 = -0.465 < 0!!
    #     - z in Z_1 (say k1 = 60): 0 - 0.15 + 12.30/120 = -0.0475 < 0!!
    #     - y in Y1 (loss = 0.60 each -> 1.80 of Z1): -6 + 0 + 6.525 - 0.60 = -0.075 < 0!!
    #     - y in Y2 (loss = 3.50 each -> 10.50 of Z1): -6 + 3 + 6.525 - 3.50 = +0.025 -> make loss = 3.55 (10.65 of Z1) and Y1 loss = 0.55 (1.65 of Z1), 10.65+1.65=12.30!!
    #       - y in Y1: -6 + 0 + 6.525 - 0.55 = -0.025 < 0!!
    #       - y in Y2: -6 + 3 + 6.525 - 3.55 = -0.025 < 0!!
    #     - x in X: +2 + 4.5 - 6.525 = -0.025 < 0!!
    #     - m in M, h0, h1: << 0!!
    pass

# BUILD IT RIGHT NOW!!
# k0 = 5 (Z0: 26..30), k1 = 60 (Z1: 31..90) => n = 91!!
# Wait: can we make k1 even smaller? Check 12.30 / (2 * k1) < 0.15 => k1 > 41! Pick k1 = 45 (divisible by 3 and 5!), k0 = 5 => n = 76!
# Wait: 45 * (3.55 / 12.30) = 12.987 -> pick integer counts!
# In Z1 (size k1 = 60):
#   - 9 vertices of Z1 beat Y1 (3 per vertex of Y1), weight w1_a = 1.65 / 9? No, ALL vertices of Z1 have SAME weight w_z1 = 12.30 / 60 = 0.205!
#     Wait: 3 vertices per Y1 => loss = 3 * 0.205 = 0.615 (> 0.525!).
#     Remaining 51 vertices of Z1 => 17 per vertex of Y2 => loss = 17 * 0.205 = 3.485 (need > 3.525!).
#   - Try k1 = 66, w_z1 = 12.30 / 66: 3 per Y1 (9 total, loss = 0.559 > 0.525), 19 per Y2 (57 total, loss = 3.541 > 3.525)!!
#   - EVEN BETTER: k1 = 66, k0 = 5 => n = 26 + 71 = 97!
#   Let's make EVERY z in Z0 beat 46 of 66 vertices of Z1 (net (46-20)/66 = 26/66 = 13/33 = 0.3939),
#   and every z in Z1 lose to 46*5/66 -> wait, pick k0 = 11 (divides 66!), each z0 beats 46 of 66? No, 11 * 48 = 528 = 66 * 8!
#   Wait: if k0 = 11, k1 = 66, each z0 beats 48 of 66 of Z1 (net (48-18)/66 = 30/66 = 5/11 = 0.4545),
#   and each z1 loses to 8 of 11 of Z0 (net -(8-3)/11 = -5/11 = -0.4545)!!
#   EXACT BI-REGULARITY!!
#   Check numbers at k0 = 11, k1 = 66 (n = 103), W_Z0 = 0.75, W_Z1 = 12.30:
#     - z in Z0: -3 + (5/11)*(12.30/2) + 0.75/22 = -3 + 2.795 + 0.034 = -0.170 < 0!!
#     - z in Z1: 0 - (5/11)*(0.75/2) + 12.30/132 = -0.170 + 0.093 = -0.077 < 0!!
#     - y in Y1: -6 + 0 + 6.525 - 3*(12.30/66) = +0.525 - 0.559 = -0.034 < 0!!
#     - y in Y2: -6 + 3 + 6.525 - 19*(12.30/66) = +3.525 - 3.541 = -0.016 < 0!!
#     - x in X: +2 + 4.5 - 6.525 = -0.025 < 0!!
#     - m in M, h0, h1: << 0!!

def build_W103():
    k0, k1 = 11, 66
    n = 26 + k0 + k1
    out = [set() for _ in range(n)]
    X1, X2 = [12, 14, 16], [13, 15, 17]
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
    Y = Y1 + Y2
    h0, h1 = 24, 25
    Z0 = list(range(26, 26 + k0))
    Z1 = list(range(26 + k0, 26 + k0 + k1))
    Z = Z0 + Z1

    non_edges = set()
    for u in range(3):
        for j in range(3): non_edges.add((u, 3 + 3*u + j))
    for x in X1:
        for y in Y1: non_edges.add((x, y))
    for x in X2:
        for y in Y2: non_edges.add((x, y))
    for m in [3, 6, 9]: non_edges.add((h0, m))
    for m in [4, 7, 10]: non_edges.add((h1, m))
    def ne(a, b): return (a, b) in non_edges or (b, a) in non_edges
    def add(a, b):
        assert not ne(a, b) and a != b and a not in out[b]
        out[a].add(b)

    add(0, 1); add(1, 2); add(2, 0)
    for u in range(3):
        x0, x1 = 12+2*u, 13+2*u
        add(x0, u); add(x1, u)
        add(x0, (u+1)%3); add(x1, (u+1)%3)
        add((u+2)%3, x0); add((u+2)%3, x1)
    for u in range(3):
        for y in Y: add(u, y)
    for x in X1:
        for y in Y2: add(x, y)
    for x in X2:
        for y in Y1: add(x, y)
    for grp in [X1, X2, Y1, Y2]:
        add(grp[0], grp[1]); add(grp[1], grp[2]); add(grp[2], grp[0])
    for i in range(3):
        add(X2[i], X1[i])
        add(X1[i], X2[(i+1)%3])
        add(X2[(i+2)%3], X1[i])
    # Y1 vs Y2: make Y2 beat 2 of Y1 and lose to 1 of Y1 (so Y1 has out-deg 2 in Y, Y2 has out-deg 3 in Y!)
    for i in range(3):
        add(Y1[i], Y2[i])
        add(Y2[i], Y1[(i+1)%3])
        add(Y2[i], Y1[(i+2)%3])
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            add(m, (u+1)%3)
            add((u+2)%3, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u): add(x, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1: add(m, y)
            for y in Y2: add(y, m)
    for u in range(3):
        v = (u+1)%3
        for i in range(3):
            for j in range(3): add(3+3*u+i, 3+3*v+j)
    add(h0, h1)
    for h in [h0, h1]:
        for u in range(3): add(h, u)
        for x in X1 + X2: add(h, x)
        for m in range(3, 12):
            if not ne(h, m): add(h, m)
        for y in Y:
            if (h == h0 and y in (Y2[0], Y2[1])) or (h == h1 and y in (Y2[1], Y2[2])):
                add(h, y)
            else:
                add(y, h)
    # Regular tournament on Z0 (11 vertices)
    for i in range(k0):
        for j in range(i + 1, k0):
            if ((j - i) % k0) <= (k0 - 1) // 2: add(Z0[i], Z0[j])
            else: add(Z0[j], Z0[i])
    # Almost-regular tournament on Z1 (66 vertices -> each has out-deg 32 or 33! Wait: make k1 ODD!
    # Wait: if k1 is even, out-deg 33 gives +w_z1/2 extra = +0.1025! Check: -0.077 + 0.1025 = +0.025!
    # OOPS! Make k1 = 63 (ODD!) and k0 = 9 (ODD!)!
    # Check k0 = 9, k1 = 63 (n = 98!!): 63 / 9 = 7!
    # Each z0 beats 42 of 63 of Z1 (net (42-21)/63 = 1/3? No, 45 of 63 => net (45-18)/63 = 27/63 = 3/7 = 0.4286!
    #   Wait: 9 * 45 = 405, 405 / 63 = 6.428 (not integer).
    #   Try 9 * 42 = 378 = 63 * 6 (each z1 loses to 6 of 9 of Z0 -> net -3/9 = -1/3).
    #   Try 9 * 49 = 441 = 63 * 7 (each z1 loses to 7 of 9 of Z0 -> net -5/9 = -0.5556? Check z0: -3 + (5/9)*6.15 = +0.41 > 0!).
    #   Try k0 = 11, k1 = 77 (ODD! 77 = 7 * 11, not div by 3; try k1 = 99 = 9 * 11, ODD and div by 3!!):
    #   At k0 = 11, k1 = 99 (n = 136): 11 * 72 = 792 = 99 * 8 (net 5/11 = 0.4545)!
    #   OR k0 = 7, k1 = 63 (n = 96!! ODD & div by 3 & div by 7!):
    #     7 * 45 = 315 = 63 * 5 (each z0 beats 45 of 63, each z1 loses to 5 of 7 -> net (5-2)/7 = 3/7 = 0.4286!!)!
    #     CHECK k0 = 7, k1 = 63 (n = 96)!!
    #     - z in Z0: -3 + (3/7)*(12.30/2) + 0.75/14 = -3 + 2.6357 + 0.0536 = -0.3107 < 0!!
    #     - z in Z1: 0 - (3/7)*(0.75/2) + 12.30/126 = -0.1607 + 0.0976 = -0.0631 < 0!!
    #     - y in Y1: 3 of Z1 per Y1 (9 total) -> loss = 3*(12.30/63) = 0.5857 > 0.525 -> -0.0607 < 0!!
    #     - y in Y2: 18 of Z1 per Y2 (54 total) -> loss = 18*(12.30/63) = 3.5143 (need > 3.525 -> just set W_Z1 = 12.36, W_Z0 = 0.69!!):
    #       Check W_Z1 = 12.36, W_Z0 = 0.69 (total 13.05):
    #       - z in Z0: -3 + (3/7)*6.18 + 0.69/14 = -3 + 2.6486 + 0.0493 = -0.302 < 0!!
    #       - z in Z1: -(3/7)*0.345 + 12.36/126 = -0.1479 + 0.0981 = -0.0498 < 0!!
    #       - y in Y1: +0.525 - 3*(12.36/63) = +0.525 - 0.5886 = -0.0636 < 0!!
    #       - y in Y2: +3.525 - 18*(12.36/63) = +3.525 - 3.5314 = -0.0064 < 0!!
    #       - x in X: +2 + 4.5 - 6.525 = -0.025 < 0!!
    return None

def build_W96():
    k0, k1 = 7, 63
    n = 26 + k0 + k1
    out = [set() for _ in range(n)]
    X1, X2 = [12, 14, 16], [13, 15, 17]
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
    Y = Y1 + Y2
    h0, h1 = 24, 25
    Z0 = list(range(26, 26 + k0))
    Z1 = list(range(26 + k0, 26 + k0 + k1))
    Z = Z0 + Z1

    non_edges = set()
    for u in range(3):
        for j in range(3): non_edges.add((u, 3 + 3*u + j))
    for x in X1:
        for y in Y1: non_edges.add((x, y))
    for x in X2:
        for y in Y2: non_edges.add((x, y))
    for m in [3, 6, 9]: non_edges.add((h0, m))
    for m in [4, 7, 10]: non_edges.add((h1, m))
    def ne(a, b): return (a, b) in non_edges or (b, a) in non_edges
    def add(a, b):
        assert not ne(a, b) and a != b and a not in out[b]
        out[a].add(b)

    add(0, 1); add(1, 2); add(2, 0)
    for u in range(3):
        x0, x1 = 12+2*u, 13+2*u
        add(x0, u); add(x1, u)
        add(x0, (u+1)%3); add(x1, (u+1)%3)
        add((u+2)%3, x0); add((u+2)%3, x1)
    for u in range(3):
        for y in Y: add(u, y)
    for x in X1:
        for y in Y2: add(x, y)
    for x in X2:
        for y in Y1: add(x, y)
    for grp in [X1, X2, Y1, Y2]:
        add(grp[0], grp[1]); add(grp[1], grp[2]); add(grp[2], grp[0])
    for i in range(3):
        add(X2[i], X1[i])
        add(X1[i], X2[(i+1)%3])
        add(X2[(i+2)%3], X1[i])
    for i in range(3):
        add(Y1[i], Y2[i])
        add(Y2[i], Y1[(i+1)%3])
        add(Y2[i], Y1[(i+2)%3])
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            add(m, (u+1)%3)
            add((u+2)%3, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u): add(x, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1: add(m, y)
            for y in Y2: add(y, m)
    for u in range(3):
        v = (u+1)%3
        for i in range(3):
            for j in range(3): add(3+3*u+i, 3+3*v+j)
    add(h0, h1)
    for h in [h0, h1]:
        for u in range(3): add(h, u)
        for x in X1 + X2: add(h, x)
        for m in range(3, 12):
            if not ne(h, m): add(h, m)
        for y in Y:
            if (h == h0 and y in (Y2[0], Y2[1])) or (h == h1 and y in (Y2[1], Y2[2])):
                add(h, y)
            else:
                add(y, h)
    # Regular tournaments on Z0 (7) and Z1 (63)
    for i in range(k0):
        for j in range(i + 1, k0):
            if ((j - i) % k0) <= (k0 - 1) // 2: add(Z0[i], Z0[j])
            else: add(Z0[j], Z0[i])
    for i in range(k1):
        for j in range(i + 1, k1):
            if ((j - i) % k1) <= (k1 - 1) // 2: add(Z1[i], Z1[j])
            else: add(Z1[j], Z1[i])
    # Bi-regular Z0 <-> Z1: each z0 beats 45 of 63, each z1 loses to 5 of 7!
    for i in range(k0):
        for j in range(k1):
            if ((j - i) % k0) < 5:
                add(Z0[i], Z1[j])
            else:
                add(Z1[j], Z0[i])
    # Z -> T, X, M, h0, h1
    for z in Z:
        for u in range(3): add(z, u)
        for x in X1 + X2: add(z, x)
        for m in range(3, 12): add(z, m)
        add(z, h0); add(z, h1)
    # Y -> Z0 (100%!)
    for z in Z0:
        for y in Y: add(y, z)
    # Y <-> Z1: first 9 of Z1 beat 1 vertex of Y1 (3 each); remaining 54 of Z1 beat 1 vertex of Y2 (18 each)!
    for j, z in enumerate(Z1):
        if j < 9:
            target = Y1[j % 3]
        else:
            target = Y2[(j - 9) % 3]
        for y in Y:
            if y == target: add(z, y)
            else: add(y, z)
    return n, out

n, out = build_W96()
dig, inn, M, B, S_ok, T = analyze_d3(n, out, check_assert=True)
print(f"W96 built & verified! n={n}, dig={dig}, bcov=0, Delta<=3, alpha<=2, |S_ok|={len(S_ok)}, T={T}")

def Fh(v, s):
    if v == s or v in out[s]: return Fraction(1, 2)
    if v in M[s]: return Fraction(0)
    return Fraction(-1, 2)

# Exact integer weights! Multiply (4, 3, 0.69/7, 12.36/63) by 2100:
# w_T = 8400 (sum 25200)
# w_Y = 6300 (sum 37800)
# w_Z0 = 207 (sum 1449 = 0.69 * 2100)
# w_Z1 = 412 (sum 25956 = 12.36 * 2100)
# Total W_Z = 27405 = 13.05 * 2100; Total W = 90405!
w = [Fraction(0)] * n
for u in [0, 1, 2]: w[u] = Fraction(8400)
for y in range(18, 24): w[y] = Fraction(6300)
for z in range(26, 33): w[z] = Fraction(207)
for z in range(33, 96): w[z] = Fraction(412)
W = sum(w)

max_sc = None
best_s = None
for s in S_ok:
    sc = sum(w[v] * Fh(v, s) for v in range(n))
    if max_sc is None or sc > max_sc:
        max_sc = sc
        best_s = s
cov = Fraction(1, 2) + max_sc / W
print(f"EXACT INTEGER WEIGHTS W = {W}:")
print(f"  MAX_{{s in S_ok}} w^T F e_s = {max_sc} ({float(max_sc):.6f}) at s={best_s}")
print(f"  EXACT MAX COVERAGE OVER ALL s in S_ok = {cov} ({float(cov):.8f}) < 1/2? {cov < Fraction(1, 2)}!!")
assert cov < Fraction(1, 2), "Not < 1/2!"
print("  *** HISTORIC REFUTATION CONFIRMED IN EXACT FRACTION ARITHMETIC!! ***")
print("  *** V x S_ok LP < 1/2 ON A 96-VERTEX ORIENTED (ZERO-DIGON) B-COV-IRRED Delta<=3, alpha<=2 DIGRAPH!! ***")
