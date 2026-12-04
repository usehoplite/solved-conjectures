from fractions import Fraction

for mode in ["d<=min(3,m/t)", "d<=min(3,3m/t) (1 blocker per u)", "d=3 (unconstrained)"]:
    best = (Fraction(1,1), None)
    for t in [1, 2, 3, 5, 7, 9, 11, 15, 21, 51, 101]:
        for m in [1, 2, 3, 4, 5, 6, 7, 9, 11, 15, 21, 51]:
            if mode == "d=3 (unconstrained)":
                d = Fraction(3, 1)
            elif mode == "d<=min(3,3m/t) (1 blocker per u)":
                d = min(Fraction(3, 1), Fraction(3 * m, t))
            else:
                d = min(Fraction(3, 1), Fraction(m, t))
            if d > m:
                d = Fraction(m, 1)
            for s in [3, 5, 9, 21, 101]:
                a = Fraction(m + 1, 2 * m)
                b = Fraction(s + 1, 2 * s)
                c = Fraction(t + 1, 2 * t)
                e = 1 - d / (2 * m)
                denom = c * a * b + e
                wx_r = (1 - c * (1 - b)) / denom
                wy_r = 1 - a * wx_r
                wt_r = 1 - b * wy_r
                if wx_r >= 0 and wy_r >= 0 and wt_r >= 0:
                    lam = Fraction(1, 1) / (wx_r + wy_r + wt_r)
                    if lam < best[0]:
                        best = (lam, (t, m, float(d), s, round(float(wt_r*lam),4), round(float(wx_r*lam),4), round(float(wy_r*lam),4)))
    print(mode, "best lam =", round(float(best[0]), 6), best[0], "params =", best[1])
