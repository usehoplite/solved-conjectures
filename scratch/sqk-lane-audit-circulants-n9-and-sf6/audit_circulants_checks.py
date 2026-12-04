import math

def has_hc_2reg(m, a, b):
    half = (m - 1) // 2
    res = []
    for u in range(1, m):
        ua = (u * a) % m
        ub = (u * b) % m
        if 1 <= ua <= half and 1 <= ub <= half:
            res.append(u)
    return res

fails_2reg = []
fails_d2_r0 = []
for m in range(5, 60):
    for a in range(1, m):
        if (2 * a) % m == 0:
            continue
        for b in range(a + 1, m):
            if (2 * b) % m == 0 or (a + b) % m == 0:
                continue
            us = has_hc_2reg(m, a, b)
            if not us:
                fails_2reg.append((m, a, b))
                continue
            g_all = m
            for u in us:
                g_all = math.gcd(g_all, u)
            if g_all > 1:
                step = m // g_all
                for c in range(step, 2 * m, step):
                    if c == m or c % 2 == 0:
                        continue
                    if math.gcd(math.gcd(2 * a, 2 * b), math.gcd(c, 2 * m)) == 1:
                        fails_d2_r0.append((2 * m, 2 * a, 2 * b, c, us))
                        break

print("2-reg HC fails (m<60):", len(fails_2reg), fails_2reg[:5])
print("d=2 r0=0 trap cases (m<60):", len(fails_d2_r0))
for ex in fails_d2_r0[:10]:
    n, A, B, C, us = ex
    half = (n - 1) // 2
    hcs = [
        u for u in range(1, n)
        if 1 <= (u * A) % n <= half and 1 <= (u * B) % n <= half and 1 <= (u * C) % n <= half
    ]
    print("  example:", ex[:4], "2-reg us=", us[:5], "full n HCs count=", len(hcs), "sample=", hcs[:5])
