def C_max(e):
    return min(5, 2 + e // 2)

def L_lower(c, C):
    if C <= 1:
        return c - 1
    return (c - 3) * C

survivors_pair = []
for e in range(2, 10):
    cm = C_max(e)
    for c1 in range(cm, -1, -1):
        for c2 in range(c1, -1, -1):
            for c3 in range(c2, -1, -1):
                if c1 + c2 + c3 < e + 6:
                    continue
                sigma = c1 + c2 + c3 - (e + 6)
                for t3 in range(min(c1, c2, c3, sigma // 2) + 1):
                    rem = sigma - 2 * t3
                    for t12 in range(rem + 1):
                        for t13 in range(rem - t12 + 1):
                            for t23 in range(rem - t12 - t13 + 1):
                                if t12 + t13 + t3 > c1: continue
                                if t12 + t23 + t3 > c2: continue
                                if t13 + t23 + t3 > c3: continue
                                q = {(0,1): t12 + t3, (0,2): t13 + t3, (1,2): t23 + t3}
                                cs = (c1, c2, c3)
                                for C1 in range(6):
                                    for C2 in range(6):
                                        for C3 in range(6):
                                            Cs = (C1, C2, C3)
                                            ok = True
                                            for (i, j) in [(0,1), (0,2), (1,2)]:
                                                if cs[i] >= 3 and cs[j] >= 3:
                                                    lhs = 2 + L_lower(cs[i], Cs[i]) + L_lower(cs[j], Cs[j]) - q[(i,j)] * min(Cs[i], Cs[j])
                                                    if lhs > e - 2:
                                                        ok = False
                                                        break
                                            for i in range(3):
                                                if cs[i] >= 3 and L_lower(cs[i], Cs[i]) > e - 2:
                                                    ok = False
                                            if ok:
                                                survivors_pair.append((e, cs, Cs, (t12, t13, t23, t3)))

print(f"Total pairwise survivors (e in 2..9): {len(survivors_pair)}")
for s in survivors_pair[:30]:
    print(" ", s)
